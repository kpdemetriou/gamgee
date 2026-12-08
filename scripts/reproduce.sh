#!/usr/bin/env bash
# Check the Rust crate, its known-answer values and the Lean proofs, and say what was checked. The
# Python binding tests run separately, from python/ (see python/README.md).
#
#   scripts/reproduce.sh [STEP ...]
#
# Steps, run in this order (default: all of them except `comparator`):
#   rust   every Rust test, with the `hazmat` feature (API, round trips, the first known-answer counts)
#   kat    all 100 known-answer counts of each parameter set
#   lean   build the Lean proofs in lean/ from scratch, stage 1 (`GamgeeProof`) then stage 2
#          (`GamgeeRustProof`), and check the axioms of every public theorem
#   comparator  optional, after `lean`, as the same user. Lean's `lake comparator` checks, for each
#          stage, that each public theorem proved in `Front.lean` has the same statement as in
#          `Claims.lean` (which imports only the specification) and uses only the three standard
#          axioms, and it runs Lean's kernel again on the exported terms in a sandbox. The step
#          builds `Claims.lean` and exports the two modules from the `lean` build, which isn't
#          sandboxed, so the step assumes that the files being built didn't tamper with that build.
#
# Requirements: Rust 1.85 or later (cargo), Python 3 (standard library only, used to read the Lean
# configuration and the results), and elan (Lean's version manager). The `comparator` step also
# requires a non-root user and bubblewrap (`bwrap`, Linux only), which sandboxes the second kernel
# run. Nothing is installed by this script. The only downloads are the ones the pinned toolchains
# make: cargo fetches the crate's dependencies from crates.io, elan fetches the Lean version named in
# `lean-toolchain`, and `lake exe cache get` fetches the dependencies pinned in `lake-manifest.json`
# and Mathlib's prebuilt files.
#
# Environment:
#   GAMGEE_SETS     parameter sets for the `kat` step (default: all three)
#   REPRO_LOG_DIR   where logs go (default: a new temporary directory, printed at the start)
#   LEAN_NUM_THREADS  parallel Lean jobs in the `lean` step (default here: 3; set it to override)
#
# Relative times, with the full Lean build of both stages as 1 (three Lean jobs, the default): `kat`
# about a quarter, `rust` about a thirtieth. The `lean` step takes about 1 and is the longest of the
# default steps. Memory use peaks at about 20 GB, and the largest Lean process uses 11 GB.
# `comparator`: about a tenth for stage 2 and about two and a half on one core for stage 1, which
# checks all 108 certificates again.
# The exit status is non-zero if any step failed.
set -u

ROOT=$(cd "$(dirname "$0")/.." && pwd)
SETS=${GAMGEE_SETS:-gamgee128 gamgee192 gamgee256}
STEPS=${*:-rust kat lean}
LOG=${REPRO_LOG_DIR:-$(mktemp -d)}
mkdir -p "$LOG" || exit 2
LOG=$(cd "$LOG" && pwd)
export PYTHONDONTWRITEBYTECODE=1
# Three Lean jobs by default, not Lake's one per core: with three jobs the Lean build peaks at
# about 20 GB. Override it: LEAN_NUM_THREADS=1 on a smaller machine (the largest Lean process uses
# 11 GB), or more jobs, which are faster, with more memory.
: "${LEAN_NUM_THREADS:=3}"
export LEAN_NUM_THREADS
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"

echo "Repository: $ROOT"
echo "Logs:       $LOG"
echo "Steps:      $STEPS"
echo "Lean jobs:  $LEAN_NUM_THREADS (LEAN_NUM_THREADS)"

declare -A RESULT
declare -A CHECKED

need() {   # need TOOL...: fail the step with a clear message when a tool is missing
  local t
  for t in "$@"; do
    command -v "$t" >/dev/null 2>&1 || { echo "missing tool: $t (see the requirements at the top of this script)"; return 1; }
  done
}

step_rust() {
  need cargo || return 1
  cd "$ROOT/rust" || return 1
  cargo test --locked --release --features hazmat || return 1
  CHECKED[rust]="cargo test --locked --release --features hazmat in rust/: all tests passed"
}

step_kat() {
  need cargo || return 1
  cd "$ROOT/rust" || return 1
  local s filter=""
  for s in $SETS; do filter="$filter $s"; done
  # The KAT tests are named after their sets; GAMGEE_KAT_ALL=1 makes each check all 100 counts.
  GAMGEE_KAT_ALL=1 cargo test --locked --release --features hazmat --test gamgee_kat -- $filter || return 1
  CHECKED[kat]="all 100 known-answer counts reproduced for: $SETS"
}

bundle_libs() {   # bundle_libs: "LIBRARY SOLUTION_MODULE CHALLENGE_MODULE" per line, stage 1 first
  python3 - "$ROOT/lean" <<'PY'
import json, os, re, sys
d = sys.argv[1]
m = re.search(r'^defaultTargets\s*=\s*\[([^\]]*)\]', open(os.path.join(d, "lakefile.toml"), encoding="utf-8").read(), re.M)
libs = re.findall(r'"([^"]+)"', m.group(1)) if m else []
if not libs:
    sys.exit("lean/lakefile.toml names no libraries")
for lib in libs:
    c = json.load(open(os.path.join(d, f"comparator-{lib}.json"), encoding="utf-8"))
    print(lib, c["solution_module"], c["challenge_module"])
PY
}

step_lean() {
  need elan lake python3 || return 1
  cd "$ROOT/lean" || return 1
  local libs lib sol chal n
  libs=$(bundle_libs) || return 1
  echo "lean: this is the longest of the default steps (see the top of this script for relative times)."
  echo "-- lean: lake exe cache get"
  lake exe cache get </dev/null || return 1
  # Stage 1, then stage 2: each builds its front end and everything it imports (specification,
  # proof files and, in stage 1, the certificate files, which Lake builds in parallel).
  while read -r lib sol chal; do
    echo "-- lean: lake build $sol"
    lake build "$sol" </dev/null 2>&1 | tee "$LOG/lean-$lib.log"
    [ "${PIPESTATUS[0]}" -eq 0 ] || return 1
    if grep -q "declaration uses 'sorry'" "$LOG/lean-$lib.log"; then echo "$lib: a declaration uses sorry"; return 1; fi
  done <<<"$libs"
  # The axioms of every public theorem, named in each library's comparator-LIBRARY.json.
  python3 - "$ROOT/lean" "$LOG/Axioms.lean" <<'PY' || return 1
import json, os, re, sys
d, out = sys.argv[1], sys.argv[2]
m = re.search(r'^defaultTargets\s*=\s*\[([^\]]*)\]', open(os.path.join(d, "lakefile.toml"), encoding="utf-8").read(), re.M)
lines, names = [], []
for lib in re.findall(r'"([^"]+)"', m.group(1)):
    c = json.load(open(os.path.join(d, f"comparator-{lib}.json"), encoding="utf-8"))
    lines.append(f"import {c['solution_module']}")
    names += c["theorem_names"]
lines += [f"#print axioms {n}" for n in names]
open(out, "w", encoding="utf-8").write("\n".join(lines) + "\n")
open(out + ".names", "w", encoding="utf-8").write("\n".join(names) + "\n")
PY
  echo "-- lean: lake env lean $LOG/Axioms.lean"
  lake env lean "$LOG/Axioms.lean" </dev/null 2>&1 | tee "$LOG/lean-axioms.log"
  [ "${PIPESTATUS[0]}" -eq 0 ] || return 1
  n=$(python3 - "$LOG/lean-axioms.log" "$LOG/Axioms.lean.names" <<'PY'
import re, sys
log = open(sys.argv[1], encoding="utf-8", errors="replace").read()
want = [l for l in open(sys.argv[2], encoding="utf-8").read().split() if l]
std = {"propext", "Classical.choice", "Quot.sound"}
names, bad = set(), []
for m in re.finditer(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]", log):
    names.add(m.group(1))
    extra = {a.strip() for a in m.group(2).split(",") if a.strip()} - std
    if extra:
        bad.append(f"{m.group(1)}: {', '.join(sorted(extra))}")
for m in re.finditer(r"'([^'\n]+)' does not depend on any axioms", log):
    names.add(m.group(1))
for w in want:
    if w not in names:
        bad.append(f"{w}: no axioms line printed")
for b in bad:
    print(b, file=sys.stderr)
print(len(names))
sys.exit(1 if bad else 0)
PY
) || return 1
  echo "lean: both stages built; $n public theorems use only propext, Classical.choice and Quot.sound"
  CHECKED[lean]="Lean proofs built from scratch (stage 1, then stage 2), no sorry, $n public theorems with only the three standard axioms"
}

step_comparator() {
  need elan lake python3 bwrap || return 1
  [ "$(id -u)" -ne 0 ] || { echo "lake comparator refuses to run as root; run this step as another user"; return 1; }
  cd "$ROOT/lean" || return 1
  local libs lib sol chal th rc=0 t0 out
  libs=$(bundle_libs) || return 1
  # This step reuses the build of the `lean` step; it never builds the proofs itself.
  while read -r lib sol chal; do
    if [ ! -f ".lake/build/lib/lean/${sol//.//}.olean" ]; then
      echo "comparator: $sol has not been built. Run \`scripts/reproduce.sh lean\` first; this step reuses its build."
      return 1
    fi
  done <<<"$libs"
  # The kernel's primitive constants, which each export must contain besides the public theorems.
  local prim="Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod
    Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam propext
    Quot.sound Classical.choice"
  # Stage 2 runs first, as it's much shorter. Stage 1 takes about two and a half times as long as the
  # Lean build (see the line printed below).
  while read -r lib sol chal; do
    [ "$lib" = GamgeeProof ] && echo "comparator: GamgeeProof checks all 108 certificates again in Lean's kernel on one core. This takes about two and a half times as long as the lean step."
    t0=$SECONDS
    echo "-- comparator: lake build $chal"
    lake build "$chal" </dev/null >"$LOG/comparator-$lib-build.log" 2>&1 || { echo "$lib: lake build $chal failed (see $LOG/comparator-$lib-build.log)"; rc=1; continue; }
    th=$(python3 -c 'import json, sys; print(" ".join(json.load(open(sys.argv[1]))["theorem_names"]))' "comparator-$lib.json") || { rc=1; continue; }
    echo "-- comparator: lake env leanexport $chal and $sol"
    # shellcheck disable=SC2086
    lake env leanexport "$chal" -- $th $prim >"$LOG/challenge-$lib.ndjson" </dev/null || { echo "$lib: export of $chal failed"; rc=1; continue; }
    # shellcheck disable=SC2086
    lake env leanexport "$sol" -- $th $prim >"$LOG/solution-$lib.ndjson" </dev/null || { echo "$lib: export of $sol failed"; rc=1; continue; }
    echo "-- comparator: lake comparator --config=comparator-$lib.json ($chal against $sol, from the exports)"
    out="$LOG/comparator-$lib.json"
    lake comparator --config="comparator-$lib.json" --challenge-from-export "$LOG/challenge-$lib.ndjson" \
      --solution-from-export "$LOG/solution-$lib.ndjson" --json </dev/null >"$out" 2>"$LOG/comparator-$lib.err"
    python3 - "$out" "$lib" "$((SECONDS - t0))" <<'PY' || rc=1
import json, sys
path, lib, secs = sys.argv[1], sys.argv[2], int(sys.argv[3])
try:
    d = json.load(open(path, encoding="utf-8"))
except ValueError:
    sys.exit(f"{lib}: no verdict from lake comparator (see {path[:-5]}.err)")
r = d.get("report", {})
ok = lambda k: r.get(k, {}).get("judgement") == "success"
kernels = r.get("kernel_reports", {})
kernel = bool(kernels) and all(v.get("judgement") == "success" for v in kernels.values())
print(f"{lib}: statements equal to Claims.lean: {'yes' if ok('compare_statements') else 'NO'}")
print(f"{lib}: axioms within propext, Classical.choice, Quot.sound: {'yes' if ok('check_axioms') else 'NO'}")
print(f"{lib}: kernel re-check ({', '.join(kernels) or 'none'}): {'accepted' if kernel else 'NOT accepted'}")
print(f"{lib}: {d.get('judgement')} after {secs // 60} min {secs % 60} s")
sys.exit(0 if d.get("judgement") == "accepted" and ok("compare_statements") and ok("check_axioms") and kernel else 1)
PY
  done < <(tac <<<"$libs")
  [ $rc -eq 0 ] || return 1
  CHECKED[comparator]="lake comparator accepted every library: same statements as Claims.lean, only the three standard axioms, kernel re-check passed"
}

for s in $STEPS; do
  case $s in
    rust|kat|lean|comparator)
      echo
      echo "== $s"
      t0=$SECONDS
      # Each step runs in a subshell; its CHECKED line is passed back through a file.
      ( "step_$s" && echo "${CHECKED[$s]}" >"$LOG/$s.checked" ) 2>&1 | tee "$LOG/$s.log"
      if [ "${PIPESTATUS[0]}" -eq 0 ]; then RESULT[$s]="PASS"; else RESULT[$s]="FAIL"; fi
      echo "== $s: ${RESULT[$s]} after $((SECONDS - t0)) s"
      ;;
    *) echo "unknown step: $s (steps: rust kat lean comparator)" >&2; RESULT[$s]="FAIL" ;;
  esac
done

echo
echo "== Summary"
fail=0
for s in $STEPS; do
  if [ "${RESULT[$s]}" = PASS ]; then
    echo "PASS  $s: $(cat "$LOG/$s.checked")"
  else
    echo "FAIL  $s: see $LOG/$s.log"
    fail=1
  fi
done
exit $fail
