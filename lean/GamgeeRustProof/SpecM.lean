module
public import Aeneas
public import GamgeeProof.SpecM
import all GamgeeProof.SpecM
section
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace gamgee
/-- Trait declaration: [gamgee::hash::Hasher]
    Source: 'src/hash.rs', lines 7:0-18:1
    Visibility: public -/
structure hash.Hasher (Self : Type _) (Self_Xof : Type _) where
  shake256 : Slice (Slice Std.U8) → Result Self_Xof
  read : Self_Xof → Slice Std.U8 → Result (Self_Xof × (Slice Std.U8))
  sha3_256 : Slice (Slice Std.U8) → Result (Array Std.U8 32#usize)
  sha3_512 : Slice (Slice Std.U8) → Result (Array Std.U8 64#usize)
/-- [gamgee::gamgee128::gamgee::KeySecrets]
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 52:0-55:1
    Visibility: public -/
structure gamgee128.gamgee.KeySecrets where
  y : Array (Array Std.U32 66#usize) 86#usize
  x : Array (Array Std.U32 66#usize) 86#usize
/-- [gamgee::gamgee128::gamgee::Encryption]
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 144:0-147:1
    Visibility: public -/
structure gamgee128.gamgee.Encryption where
  u : Array (Array Std.U64 386#usize) 90#usize
  v : Array Std.U64 120#usize
/-- [gamgee::gamgee192::gamgee::KeySecrets]
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 52:0-55:1
    Visibility: public -/
structure gamgee192.gamgee.KeySecrets where
  y : Array (Array Std.U32 98#usize) 128#usize
  x : Array (Array Std.U32 98#usize) 128#usize
/-- [gamgee::gamgee192::gamgee::Encryption]
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 144:0-147:1
    Visibility: public -/
structure gamgee192.gamgee.Encryption where
  u : Array (Array Std.U64 768#usize) 120#usize
  v : Array Std.U64 240#usize
/-- [gamgee::gamgee256::gamgee::KeySecrets]
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 52:0-55:1
    Visibility: public -/
structure gamgee256.gamgee.KeySecrets where
  y : Array (Array Std.U32 130#usize) 128#usize
  x : Array (Array Std.U32 130#usize) 128#usize
/-- [gamgee::gamgee256::gamgee::Encryption]
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 144:0-147:1
    Visibility: public -/
structure gamgee256.gamgee.Encryption where
  u : Array (Array Std.U64 1296#usize) 168#usize
  v : Array Std.U64 336#usize
end gamgee
end
end
section
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open gamgee
/-- [gamgee::ct::barrier]:
    Source: 'src/ct.rs', lines 12:0-14:1
    Visibility: public -/
def ct.barrier {T : Type _} (_coremarkerCopyInst : core.marker.Copy T) (x : T) : Result T := ok x
/-- [gamgee::ct::zeroize_u8]:
    Source: 'src/ct.rs', lines 17:0-19:1
    Visibility: public -/
def ct.zeroize_u8 {L : Std.Usize} (_ : Array Std.U8 L) : Result (Array Std.U8 L) :=
  ok (Array.repeat L 0#u8)
/-- [gamgee::ct::zeroize_u16]:
    Source: 'src/ct.rs', lines 22:0-24:1
    Visibility: public -/
def ct.zeroize_u16 {L : Std.Usize} (_ : Array Std.U16 L) : Result (Array Std.U16 L) :=
  ok (Array.repeat L 0#u16)
/-- [gamgee::ct::zeroize_u32]:
    Source: 'src/ct.rs', lines 27:0-29:1
    Visibility: public -/
def ct.zeroize_u32 {L : Std.Usize} (_ : Array Std.U32 L) : Result (Array Std.U32 L) :=
  ok (Array.repeat L 0#u32)
/-- [gamgee::ct::zeroize_u64]:
    Source: 'src/ct.rs', lines 32:0-34:1
    Visibility: public -/
def ct.zeroize_u64 {L : Std.Usize} (_ : Array Std.U64 L) : Result (Array Std.U64 L) :=
  ok (Array.repeat L 0#u64)
/-- [gamgee::ct::zeroize_i16]:
    Source: 'src/ct.rs', lines 37:0-39:1
    Visibility: public -/
def ct.zeroize_i16 {L : Std.Usize} (_ : Array Std.I16 L) : Result (Array Std.I16 L) :=
  ok (Array.repeat L 0#i16)
/-- [gamgee::ct::zeroize_rows_u32]:
    Source: 'src/ct.rs', lines 42:0-44:1
    Visibility: public -/
def ct.zeroize_rows_u32 {L : Std.Usize} {R : Std.Usize} (_ : Array (Array Std.U32 L) R) :
    Result (Array (Array Std.U32 L) R) := ok (Array.repeat R (Array.repeat L 0#u32))
/-- [gamgee::ct::zeroize_rows_u64]:
    Source: 'src/ct.rs', lines 47:0-49:1
    Visibility: public -/
def ct.zeroize_rows_u64 {L : Std.Usize} {R : Std.Usize} (_ : Array (Array Std.U64 L) R) :
    Result (Array (Array Std.U64 L) R) := ok (Array.repeat R (Array.repeat L 0#u64))
/-- [gamgee::heap::filled]:
    Source: 'src/heap.rs', lines 10:0-15:1
    Visibility: public -/
def heap.filled {T : Type _} (L : Std.Usize) (_corecloneCloneInst : core.clone.Clone T) (x : T) :
    Result (Array T L) := ok (Array.repeat L x)
/-- [gamgee::heap::zeroed]:
    Source: 'src/heap.rs', lines 5:0-7:1
    Visibility: public -/
def heap.zeroed (L : Std.Usize) : Result (Array Std.U8 L) := ok (Array.repeat L 0#u8)
end
end
section
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
noncomputable section
namespace gamgee
/-- [gamgee::gamgee128::params::RS_POLY_COEFS]
    Source: 'src/gamgee128/params.rs', lines 39:0-39:100
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.RS_POLY_COEFS : Array Std.U8 15#usize :=
  Array.make 15#usize [
    29#u8, 228#u8, 215#u8, 62#u8, 196#u8, 54#u8, 94#u8, 54#u8, 58#u8, 99#u8,
    20#u8, 218#u8, 180#u8, 27#u8, 1#u8
    ]
/-- [gamgee::gamgee128::params::K]
    Source: 'src/gamgee128/params.rs', lines 20:0-20:24
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.K : Std.Usize := 16#usize
/-- [gamgee::gamgee128::params::N1]
    Source: 'src/gamgee128/params.rs', lines 6:0-6:25
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.N1 : Std.Usize := 30#usize
/-- [gamgee::gamgee128::params::DELTA]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 13:0-13:38
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.DELTA : Result Std.Usize := do
  let i ← gamgee128.params.N1 - gamgee128.params.K
  i / 2#usize
/-- [gamgee::gamgee128::params::G]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 15:0-15:35
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.G : Result Std.Usize := do
  let i ← gamgee128.params.DELTA
  let i1 ← 2#usize * i
  i1 + 1#usize
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop body 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop_body]
def gamgee128.gf.gf_carryless_mul_loop0.body
  (u : Array Std.U16 4#usize) (tmp1 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp1 i1)
    let i2 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i3 ← lift (tmp2 ||| i2)
    let i4 ← i3 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i4)
    let i5 ← Array.index_usize u i
    let i6 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i7 ← lift (UScalar.cast .U16 i6)
    let i8 ← ct.barrier core.marker.CopyU16 i7
    let i9 ← lift (i5 &&& i8)
    let g1 ← lift (g ^^^ i9)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop]
def gamgee128.gf.gf_carryless_mul_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp1 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee128.gf.gf_carryless_mul_loop0.body u tmp1 iter1
      g1)
    (iter, g)
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop body 2:
    Source: 'src/gamgee128/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop_body]
def gamgee128.gf.gf_carryless_mul_loop1_loop0.body
  (u : Array Std.U16 4#usize) (tmp3 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp3 i)
    let i1 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i2 ← lift (tmp2 ||| i1)
    let i3 ← i2 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i3)
    let i4 ← Array.index_usize u j
    let i5 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← ct.barrier core.marker.CopyU16 i6
    let i8 ← lift (i4 &&& i7)
    let g1 ← lift (g ^^^ i8)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop 2:
    Source: 'src/gamgee128/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop]
def gamgee128.gf.gf_carryless_mul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp3 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee128.gf.gf_carryless_mul_loop1_loop0.body u tmp3
      iter1 g1)
    (iter, g)
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop body 1:
    Source: 'src/gamgee128/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop_body]
def gamgee128.gf.gf_carryless_mul_loop1.body
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (ControlFlow (Std.U16 × Std.U16 × Std.U16 × Std.U32) (Std.U16 ×
    Std.U16))
  := do
  if i < 8#u32
  then
    let i1 ← lift (UScalar.cast .U32 a)
    let i2 ← i1 >>> i
    let tmp3 ← lift (i2 &&& 3#u32)
    let g1 ←
      gamgee128.gf.gf_carryless_mul_loop1_loop0
        { start := 0#usize, «end» := 4#usize } u 0#u16 tmp3
    let i3 ← g1 <<< i
    let l1 ← lift (l ^^^ i3)
    let i4 ← 8#u32 - i
    let i5 ← g1 >>> i4
    let h1 ← lift (h ^^^ i5)
    let i6 ← i + 2#u32
    ok (cont (g1, l1, h1, i6))
  else ok (done (l, h))
/-- [gamgee::gamgee128::gf::gf_carryless_mul]: loop 1:
    Source: 'src/gamgee128/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop]
def gamgee128.gf.gf_carryless_mul_loop1
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (Std.U16 × Std.U16)
  := do
  loop
    (fun (g1, l1, h1, i1) => gamgee128.gf.gf_carryless_mul_loop1.body a u g1 l1
      h1 i1)
    (g, l, h, i)
/-- [gamgee::gamgee128::gf::gf_carryless_mul]:
    Source: 'src/gamgee128/../generic/gf.rs', lines 34:0-70:1 -/
def gamgee128.gf.gf_carryless_mul
  (a : Std.U8) (b : Std.U8) : Result (Array Std.U8 2#usize) := do
  let i ← lift (b &&& 127#u8)
  let u1 ← lift (UScalar.cast .U16 i)
  let u2 ← u1 <<< 1#i32
  let u3 ← lift (u2 ^^^ u1)
  let i1 ← lift (a &&& 3#u8)
  let tmp1 ← lift (UScalar.cast .U32 i1)
  let g ←
    gamgee128.gf.gf_carryless_mul_loop0
      { start := 0#usize, «end» := 4#usize }
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) 0#u16 tmp1
  let (l, h) ←
    gamgee128.gf.gf_carryless_mul_loop1 a
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) g g 0#u16 2#u32
  let i2 ← b >>> 7#i32
  let i3 ← lift (i2 &&& 1#u8)
  let i4 ← lift (UScalar.cast .U16 i3)
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i4)
  let i5 ← lift (UScalar.cast .U16 a)
  let i6 ← i5 <<< 7#i32
  let i7 ← lift (i6 &&& mask)
  let l1 ← lift (l ^^^ i7)
  let i8 ← lift (UScalar.cast .U16 a)
  let i9 ← i8 >>> 1#i32
  let i10 ← lift (i9 &&& mask)
  let h1 ← lift (h ^^^ i10)
  let i11 ← lift (UScalar.cast .U8 l1)
  let i12 ← lift (UScalar.cast .U8 h1)
  ok (Array.make 2#usize [ i11, i12 ])
/-- [gamgee::gamgee128::gf::GF_REDUCTION_TAPS]
    Source: 'src/gamgee128/../generic/gf.rs', lines 8:0-8:45 -/
@[global_simps, irreducible]
def gamgee128.gf.GF_REDUCTION_TAPS : Array Std.U8 3#usize :=
  Array.make 3#usize [ 4#u8, 3#u8, 1#u8 ]
/-- [gamgee::gamgee128::gf::GF_M]
    Source: 'src/gamgee128/../generic/gf.rs', lines 6:0-6:20 -/
@[global_simps, irreducible] def gamgee128.gf.GF_M : Std.U32 := 8#u32
/-- [gamgee::gamgee128::gf::gf_reduce]: loop body 1:
    Source: 'src/gamgee128/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop_body]
def gamgee128.gf.gf_reduce_loop0_loop0.body
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.U64 × Std.U8 × Std.Usize) Std.U16)
  := do
  if j >= 1#usize
  then
    let i ← j - 1#usize
    let z2 ← Array.index_usize gamgee128.gf.GF_REDUCTION_TAPS i
    let i1 ← z2 - z1
    let dist ← lift (UScalar.cast .U32 i1)
    let m1 ← m <<< dist
    let i2 ← lift (UScalar.cast .U64 x)
    let i3 ← lift (i2 ^^^ m1)
    let x1 ← lift (UScalar.cast .U16 i3)
    ok (cont (x1, m1, z2, i))
  else ok (done x)
/-- [gamgee::gamgee128::gf::gf_reduce]: loop 1:
    Source: 'src/gamgee128/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop]
def gamgee128.gf.gf_reduce_loop0_loop0
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (x1, m1, z11, j1) => gamgee128.gf.gf_reduce_loop0_loop0.body x1 m1 z11
      j1)
    (x, m, z1, j)
/-- [gamgee::gamgee128::gf::gf_reduce]: loop body 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop_body]
def gamgee128.gf.gf_reduce_loop0.body
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done x)
  | some _ =>
    let i ← x >>> gamgee128.gf.GF_M
    let m ← lift (UScalar.cast .U64 i)
    let i1 ← 1#u16 <<< gamgee128.gf.GF_M
    let i2 ← i1 - 1#u16
    let x1 ← lift (x &&& i2)
    let i3 ← lift (UScalar.cast .U16 m)
    let x2 ← lift (x1 ^^^ i3)
    let s ← lift (Array.to_slice gamgee128.gf.GF_REDUCTION_TAPS)
    let j := Slice.len s
    let x3 ← gamgee128.gf.gf_reduce_loop0_loop0 x2 m 0#u8 j
    ok (cont (iter1, x3))
/-- [gamgee::gamgee128::gf::gf_reduce]: loop 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop]
def gamgee128.gf.gf_reduce_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) : Result Std.U16 := do
  loop
    (fun (iter1, x1) => gamgee128.gf.gf_reduce_loop0.body iter1 x1)
    (iter, x)
/-- [gamgee::gamgee128::gf::gf_reduce]:
    Source: 'src/gamgee128/../generic/gf.rs', lines 13:0-31:1 -/
@[reducible]
def gamgee128.gf.gf_reduce (x : Std.U16) : Result Std.U16 := do
  gamgee128.gf.gf_reduce_loop0 { start := 0#i32, «end» := 2#i32 } x
/-- [gamgee::gamgee128::gf::gf_mul]:
    Source: 'src/gamgee128/../generic/gf.rs', lines 73:0-76:1 -/
def gamgee128.gf.gf_mul (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U8 a)
  let i1 ← lift (UScalar.cast .U8 b)
  let c ← gamgee128.gf.gf_carryless_mul i i1
  let i2 ← Array.index_usize c 0#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Array.index_usize c 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← i5 <<< 8#i32
  let i7 ← lift (i3 ^^^ i6)
  gamgee128.gf.gf_reduce i7
/-- [gamgee::gamgee128::reed_solomon::encode_shift]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.encode_shift_loop.body
  (gate_value : Std.U8) (generator : Array Std.U16 15#usize)
  (cdw_bytes : Array Std.U8 30#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 30#usize) × Std.Usize) (Array Std.U8
    30#usize))
  := do
  if k >= 1#usize
  then
    let i ← k - 1#usize
    let i1 ← Array.index_usize cdw_bytes i
    let i2 ← lift (UScalar.cast .U16 gate_value)
    let i3 ← Array.index_usize generator k
    let i4 ← gamgee128.gf.gf_mul i2 i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← lift (i1 ^^^ i5)
    let a ← Array.update cdw_bytes k i6
    ok (cont (a, i))
  else ok (done cdw_bytes)
/-- [gamgee::gamgee128::reed_solomon::encode_shift]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop]
def gamgee128.reed_solomon.encode_shift_loop
  (cdw_bytes : Array Std.U8 30#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 15#usize) (k : Std.Usize) :
  Result (Array Std.U8 30#usize)
  := do
  loop
    (fun (cdw_bytes1, k1) => gamgee128.reed_solomon.encode_shift_loop.body
      gate_value generator cdw_bytes1 k1)
    (cdw_bytes, k)
/-- [gamgee::gamgee128::reed_solomon::encode_shift]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 30:0-36:1 -/
def gamgee128.reed_solomon.encode_shift
  (cdw_bytes : Array Std.U8 30#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 15#usize) :
  Result (Array Std.U8 30#usize)
  := do
  let i ← gamgee128.params.N1 - gamgee128.params.K
  let k ← i - 1#usize
  gamgee128.reed_solomon.encode_shift_loop cdw_bytes gate_value generator k
/-- [gamgee::gamgee128::reed_solomon::encode]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_solomon.encode_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    15#usize)) (Array Std.U16 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rs_generator_polynomial)
  | some c =>
    let i ← Array.index_usize gamgee128.params.RS_POLY_COEFS c
    let i1 ← lift (UScalar.cast .U16 i)
    let a ← Array.update rs_generator_polynomial c i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::encode]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_solomon.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 15#usize) :
  Result (Array Std.U16 15#usize)
  := do
  loop
    (fun (iter1, rs_generator_polynomial1) =>
      gamgee128.reed_solomon.encode_loop0.body iter1 rs_generator_polynomial1)
    (iter, rs_generator_polynomial)
/-- [gamgee::gamgee128::reed_solomon::encode]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_solomon.encode_loop1.body
  (msg : Array Std.U8 16#usize)
  (rs_generator_polynomial : Array Std.U16 15#usize)
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    30#usize)) (Array Std.U8 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← gamgee128.params.K - 1#usize
    let i2 ← i1 - i
    let i3 ← Array.index_usize msg i2
    let i4 ← gamgee128.params.N1 - gamgee128.params.K
    let i5 ← i4 - 1#usize
    let i6 ← Array.index_usize cdw_bytes i5
    let gate_value ← lift (i3 ^^^ i6)
    let cdw_bytes1 ←
      gamgee128.reed_solomon.encode_shift cdw_bytes gate_value
        rs_generator_polynomial
    let i7 ← lift (UScalar.cast .U16 gate_value)
    let i8 ← Array.index_usize rs_generator_polynomial 0#usize
    let i9 ← gamgee128.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a ← Array.update cdw_bytes1 0#usize i10
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::encode]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_solomon.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 16#usize)
  (rs_generator_polynomial : Array Std.U16 15#usize)
  (cdw_bytes : Array Std.U8 30#usize) :
  Result (Array Std.U8 30#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee128.reed_solomon.encode_loop1.body msg
      rs_generator_polynomial iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee128::reed_solomon::encode]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_solomon.encode_loop2.body
  (msg : Array Std.U8 16#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw_bytes : Array Std.U8 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    30#usize)) (Array Std.U8 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← gamgee128.params.N1 - gamgee128.params.K
    let i3 ← i2 + i
    let a ← Array.update cdw_bytes i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::encode]: loop 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_solomon.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 16#usize)
  (cdw_bytes : Array Std.U8 30#usize) :
  Result (Array Std.U8 30#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee128.reed_solomon.encode_loop2.body msg
      iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee128::reed_solomon::encode]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 48:0-66:1
    Visibility: public -/
def gamgee128.reed_solomon.encode
  (msg : Array Std.U8 16#usize) : Result (Array Std.U8 30#usize) := do
  let rs_generator_polynomial := Array.repeat 15#usize 0#u16
  let i ← gamgee128.params.G
  let rs_generator_polynomial1 ←
    gamgee128.reed_solomon.encode_loop0 { start := 0#usize, «end» := i }
      rs_generator_polynomial
  let cdw_bytes := Array.repeat 30#usize 0#u8
  let cdw_bytes1 ←
    gamgee128.reed_solomon.encode_loop1
      { start := 0#usize, «end» := gamgee128.params.K } msg
      rs_generator_polynomial1 cdw_bytes
  gamgee128.reed_solomon.encode_loop2
    { start := 0#usize, «end» := gamgee128.params.K } msg cdw_bytes1
/-- [gamgee::gamgee128::reed_muller::bit0mask]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 18:0-20:1 -/
def gamgee128.reed_muller.bit0mask (x : Std.U32) : Result Std.U32 := do
  let i ← lift (x &&& 1#u32)
  ok (core.num.U32.wrapping_sub 0#u32 i)
/-- [gamgee::gamgee128::reed_muller::encode_byte]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 32:0-51:1 -/
def gamgee128.reed_muller.encode_byte
  (message : Std.U32) : Result (Array Std.U32 4#usize) := do
  let word := Array.repeat 4#usize 0#u32
  let i ← message >>> 7#i32
  let first_word ← gamgee128.reed_muller.bit0mask i
  let i1 ← gamgee128.reed_muller.bit0mask message
  let i2 ← lift (i1 &&& 1431655765#u32)
  let first_word1 ← lift (first_word ^^^ i2)
  let i3 ← message >>> 1#i32
  let i4 ← gamgee128.reed_muller.bit0mask i3
  let i5 ← lift (i4 &&& 858993459#u32)
  let first_word2 ← lift (first_word1 ^^^ i5)
  let i6 ← message >>> 2#i32
  let i7 ← gamgee128.reed_muller.bit0mask i6
  let i8 ← lift (i7 &&& 252645135#u32)
  let first_word3 ← lift (first_word2 ^^^ i8)
  let i9 ← message >>> 3#i32
  let i10 ← gamgee128.reed_muller.bit0mask i9
  let i11 ← lift (i10 &&& 4278255360#u32)
  let first_word4 ← lift (first_word3 ^^^ i11)
  let i12 ← message >>> 4#i32
  let i13 ← gamgee128.reed_muller.bit0mask i12
  let i14 ← lift (i13 &&& 4294901760#u32)
  let first_word5 ← lift (first_word4 ^^^ i14)
  let word1 ← Array.update word 0#usize first_word5
  let i15 ← message >>> 5#i32
  let i16 ← gamgee128.reed_muller.bit0mask i15
  let first_word6 ← lift (first_word5 ^^^ i16)
  let word2 ← Array.update word1 1#usize first_word6
  let i17 ← message >>> 6#i32
  let i18 ← gamgee128.reed_muller.bit0mask i17
  let first_word7 ← lift (first_word6 ^^^ i18)
  let word3 ← Array.update word2 3#usize first_word7
  let i19 ← gamgee128.reed_muller.bit0mask i15
  let first_word8 ← lift (first_word7 ^^^ i19)
  Array.update word3 2#usize first_word8
/-- [gamgee::gamgee128::reed_muller::set_u32]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 26:0-29:1 -/
def gamgee128.reed_muller.set_u32
  (cdw : Array Std.U64 120#usize) (idx : Std.Usize) (v : Std.U32) :
  Result (Array Std.U64 120#usize)
  := do
  let i ← idx % 2#usize
  let shift ← 32#usize * i
  let i1 ← idx / 2#usize
  let i2 ← Array.index_usize cdw i1
  let i3 ← 4294967295#u64 <<< shift
  let i4 ← lift (~~~ i3)
  let i5 ← lift (i2 &&& i4)
  let i6 ← lift (UScalar.cast .U64 v)
  let i7 ← i6 <<< shift
  let i8 ← lift (i5 ||| i7)
  Array.update cdw i1 i8
/-- [gamgee::gamgee128::params::N2]
    Source: 'src/gamgee128/params.rs', lines 8:0-8:26
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.N2 : Std.Usize := 256#usize
/-- [gamgee::gamgee128::reed_muller::MULTIPLICITY]
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 12:0-12:45 -/
@[global_simps, irreducible]
def gamgee128.reed_muller.MULTIPLICITY : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee128.params.N2 128#usize
/-- [gamgee::gamgee128::reed_muller::encode]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.encode_loop0_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    120#usize)) (Array Std.U64 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some part =>
    let i ← pos + copy
    let i1 ← i * 4#usize
    let i2 ← i1 + part
    let i3 ← Array.index_usize word part
    let cdw1 ← gamgee128.reed_muller.set_u32 cdw i2 i3
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee128::reed_muller::encode]: loop 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.encode_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 120#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize) :
  Result (Array Std.U64 120#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee128.reed_muller.encode_loop0_loop0_loop0.body
      word pos copy iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee128::reed_muller::encode]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.encode_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    120#usize)) (Array Std.U64 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some copy =>
    let cdw1 ←
      gamgee128.reed_muller.encode_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } cdw word pos copy
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee128::reed_muller::encode]: loop 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.encode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 120#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) :
  Result (Array Std.U64 120#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee128.reed_muller.encode_loop0_loop0.body word
      pos iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee128::reed_muller::encode]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.encode_loop0.body
  (msg : Array Std.U8 30#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    120#usize)) (Array Std.U64 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← lift (UScalar.cast .U32 i1)
    let word ← gamgee128.reed_muller.encode_byte i2
    let i3 ← gamgee128.reed_muller.MULTIPLICITY
    let pos ← i * i3
    let cdw1 ←
      gamgee128.reed_muller.encode_loop0_loop0
        { start := 0#usize, «end» := i3 } cdw word pos
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee128::reed_muller::encode]: loop 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 30#usize)
  (cdw : Array Std.U64 120#usize) :
  Result (Array Std.U64 120#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee128.reed_muller.encode_loop0.body msg iter1
      cdw1)
    (iter, cdw)
/-- [gamgee::gamgee128::reed_muller::encode]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 109:0-121:1
    Visibility: public -/
def gamgee128.reed_muller.encode
  (msg : Array Std.U8 30#usize) : Result (Array Std.U64 120#usize) := do
  let cdw := Array.repeat 120#usize 0#u64
  gamgee128.reed_muller.encode_loop0
    { start := 0#usize, «end» := gamgee128.params.N1 } msg cdw
/-- [gamgee::gamgee128::code::encode]:
    Source: 'src/gamgee128/../generic/code.rs', lines 8:0-13:1
    Visibility: public -/
def gamgee128.code.encode
  (m : Array Std.U8 16#usize) : Result (Array Std.U64 120#usize) := do
  let rs ← gamgee128.reed_solomon.encode m
  let em ← gamgee128.reed_muller.encode rs
  let _ ← ct.zeroize_u8 rs
  ok em
/-- [gamgee::gamgee128::params::EVAL_ALPHA_POW]
    Source: 'src/gamgee128/params.rs', lines 61:0-78:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.EVAL_ALPHA_POW : Array (Array Std.U8 7#usize) 16#usize :=
  Array.make 16#usize [
    Array.make 7#usize [ 75#u8, 238#u8, 139#u8, 9#u8, 37#u8, 223#u8, 191#u8 ],
    Array.make 7#usize [ 57#u8, 54#u8, 74#u8, 99#u8, 232#u8, 239#u8, 64#u8 ],
    Array.make 7#usize [ 23#u8, 14#u8, 202#u8, 84#u8, 128#u8, 117#u8, 65#u8 ],
    Array.make 7#usize [ 13#u8, 81#u8, 176#u8, 177#u8, 188#u8, 237#u8, 93#u8 ],
    Array.make 7#usize [ 242#u8, 66#u8, 45#u8, 175#u8, 239#u8, 61#u8, 22#u8 ],
    Array.make 7#usize [ 167#u8, 227#u8, 7#u8, 88#u8, 159#u8, 21#u8, 147#u8 ],
    Array.make 7#usize [
      148#u8, 145#u8, 99#u8, 128#u8, 116#u8, 194#u8, 125#u8
      ],
    Array.make 7#usize [ 133#u8, 139#u8, 252#u8, 223#u8, 64#u8, 22#u8, 187#u8 ],
    Array.make 7#usize [ 138#u8, 222#u8, 67#u8, 126#u8, 94#u8, 174#u8, 48#u8 ],
    Array.make 7#usize [
      143#u8, 207#u8, 111#u8, 100#u8, 250#u8, 146#u8, 118#u8
      ],
    Array.make 7#usize [
      140#u8, 202#u8, 175#u8, 117#u8, 194#u8, 163#u8, 127#u8
      ],
    Array.make 7#usize [ 141#u8, 203#u8, 232#u8, 116#u8, 58#u8, 29#u8, 131#u8 ],
    Array.make 7#usize [
      123#u8, 153#u8, 182#u8, 192#u8, 32#u8, 249#u8, 166#u8
      ],
    Array.make 7#usize [ 41#u8, 45#u8, 137#u8, 61#u8, 47#u8, 219#u8, 103#u8 ],
    Array.make 7#usize [ 238#u8, 9#u8, 223#u8, 65#u8, 125#u8, 127#u8, 184#u8 ],
    Array.make 7#usize [ 90#u8, 244#u8, 130#u8, 86#u8, 97#u8, 158#u8, 20#u8 ]
    ]
/-- [gamgee::gamgee128::reed_solomon::T]
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 7:0-7:23 -/
@[global_simps, irreducible]
def gamgee128.reed_solomon.T : Result Std.Usize := gamgee128.params.DELTA
/-- [gamgee::gamgee128::reed_solomon::compute_z_polynomial]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_z_polynomial_loop0_loop0.body
  (syndromes : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.U16 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    8#usize)) (Array Std.U16 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i1 ← j + 1#usize
    let sj1 ← Array.index_usize sigma i1
    let i2 ← i - 1#usize
    let i3 ← i2 - j
    let sj2 ← Array.index_usize syndromes i3
    let i4 ← gamgee128.gf.gf_mul sj1 sj2
    let i5 ← i + 1#usize
    let i6 ← Array.index_usize z i5
    let i7 ← lift (i6 ^^^ i4)
    let a ← Array.update z i5 i7
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::compute_z_polynomial]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_z_polynomial_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 14#usize)
  (sigma : Array Std.U16 8#usize) (z : Array Std.U16 8#usize) (i : Std.Usize) :
  Result (Array Std.U16 8#usize)
  := do
  loop
    (fun (iter1, z1) =>
      gamgee128.reed_solomon.compute_z_polynomial_loop0_loop0.body syndromes
      sigma i iter1 z1)
    (iter, z)
/-- [gamgee::gamgee128::reed_solomon::compute_z_polynomial]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_z_polynomial_loop0.body
  (syndromes : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize)
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    8#usize)) (Array Std.U16 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize syndromes i
    let i2 ← i + 1#usize
    let a ← Array.update z i2 i1
    let z1 ←
      gamgee128.reed_solomon.compute_z_polynomial_loop0_loop0
        { start := 0#usize, «end» := i } syndromes sigma a i
    let i3 ← i + 1#usize
    let i4 ← Array.index_usize sigma i3
    let i5 ← Array.index_usize z1 i3
    let i6 ← lift (i5 ^^^ i4)
    let a1 ← Array.update z1 i3 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee128::reed_solomon::compute_z_polynomial]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_z_polynomial_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 14#usize)
  (sigma : Array Std.U16 8#usize) (z : Array Std.U16 8#usize) :
  Result (Array Std.U16 8#usize)
  := do
  loop
    (fun (iter1, z1) => gamgee128.reed_solomon.compute_z_polynomial_loop0.body
      syndromes sigma iter1 z1)
    (iter, z)
/-- [gamgee::gamgee128::reed_solomon::compute_z_polynomial]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 187:0-200:1 -/
def gamgee128.reed_solomon.compute_z_polynomial
  (syndromes : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize) :
  Result (Array Std.U16 8#usize)
  := do
  let z := Array.repeat 8#usize 0#u16
  let a ← Array.update z 0#usize 1#u16
  let i ← gamgee128.reed_solomon.T
  gamgee128.reed_solomon.compute_z_polynomial_loop0
    { start := 0#usize, «end» := i } syndromes sigma a
/-- [gamgee::gamgee128::reed_solomon::is_zero]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 22:0-27:1 -/
def gamgee128.reed_solomon.is_zero (x : Std.U8) : Result Std.U8 := do
  let t ← lift (UScalar.cast .U16 x)
  let i ← lift (core.num.U16.wrapping_sub 0#u16 t)
  let t1 ← lift (t ||| i)
  let i1 ← t1 >>> 8#i32
  let i2 ← lift (i1 ^^^ 1#u16)
  let t2 ← lift (i2 &&& 1#u16)
  let i3 ← ct.barrier core.marker.CopyU16 t2
  ok (UScalar.cast .U8 i3)
/-- [gamgee::gamgee128::gf::gf_square]: loop body 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop_body]
def gamgee128.gf.gf_square_loop.body
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done s)
  | some i =>
    let b1 ← b <<< 1#i32
    let i1 ← 2#u32 * i
    let i2 ← 1#u32 <<< i1
    let i3 ← lift (b1 &&& i2)
    let s1 ← lift (s ^^^ i3)
    ok (cont (iter1, b1, s1))
/-- [gamgee::gamgee128::gf::gf_square]: loop 0:
    Source: 'src/gamgee128/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop]
def gamgee128.gf.gf_square_loop
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, b1, s1) => gamgee128.gf.gf_square_loop.body iter1 b1 s1)
    (iter, b, s)
/-- [gamgee::gamgee128::gf::gf_square]:
    Source: 'src/gamgee128/../generic/gf.rs', lines 79:0-87:1 -/
def gamgee128.gf.gf_square (a : Std.U16) : Result Std.U16 := do
  let b ← lift (UScalar.cast .U32 a)
  let s ← lift (b &&& 1#u32)
  let s1 ←
    gamgee128.gf.gf_square_loop
      { start := 1#u32, «end» := gamgee128.gf.GF_M } b s
  let i ← lift (UScalar.cast .U16 s1)
  gamgee128.gf.gf_reduce i
/-- [gamgee::gamgee128::gf::gf_inverse]:
    Source: 'src/gamgee128/../generic/gf.rs', lines 90:0-102:1 -/
def gamgee128.gf.gf_inverse (a : Std.U16) : Result Std.U16 := do
  let inv ← gamgee128.gf.gf_square a
  let tmp1 ← gamgee128.gf.gf_mul inv a
  let inv1 ← gamgee128.gf.gf_square inv
  let tmp2 ← gamgee128.gf.gf_mul inv1 tmp1
  let tmp11 ← gamgee128.gf.gf_mul inv1 tmp2
  let inv2 ← gamgee128.gf.gf_mul tmp11 inv1
  let inv3 ← gamgee128.gf.gf_square inv2
  let inv4 ← gamgee128.gf.gf_square inv3
  let inv5 ← gamgee128.gf.gf_square inv4
  let inv6 ← gamgee128.gf.gf_mul inv5 tmp2
  gamgee128.gf.gf_square inv6
/-- [gamgee::gamgee128::reed_solomon::batch_inverse]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.batch_inverse_loop0.body
  (a : Array Std.U8 16#usize) (iter : core.ops.range.Range Std.Usize)
  («prefix» : Array Std.U8 16#usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize) × Std.U8) ((Array Std.U8 16#usize) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («prefix», acc))
  | some i =>
    let i1 ← Array.index_usize a i
    let a_is_zero ← gamgee128.reed_solomon.is_zero i1
    let safe_a ← lift (i1 ||| a_is_zero)
    let a1 ← Array.update «prefix» i acc
    let i2 ← lift (UScalar.cast .U16 acc)
    let i3 ← lift (UScalar.cast .U16 safe_a)
    let i4 ← gamgee128.gf.gf_mul i2 i3
    let acc1 ← lift (UScalar.cast .U8 i4)
    ok (cont (iter1, a1, acc1))
/-- [gamgee::gamgee128::reed_solomon::batch_inverse]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop]
def gamgee128.reed_solomon.batch_inverse_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 16#usize)
  («prefix» : Array Std.U8 16#usize) (acc : Std.U8) :
  Result ((Array Std.U8 16#usize) × Std.U8)
  := do
  loop
    (fun (iter1, prefix1, acc1) =>
      gamgee128.reed_solomon.batch_inverse_loop0.body a iter1 prefix1 acc1)
    (iter, «prefix», acc)
/-- [gamgee::gamgee128::reed_solomon::batch_inverse]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.batch_inverse_loop1.body
  (a : Array Std.U8 16#usize) («prefix» : Array Std.U8 16#usize)
  (inv_all : Std.U8) (inv : Array Std.U8 16#usize) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 16#usize) × Std.U8 × Std.Usize) (Array
    Std.U8 16#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize a i1
    let a_is_zero ← gamgee128.reed_solomon.is_zero i2
    let safe_a ← lift (i2 ||| a_is_zero)
    let i3 ← Array.index_usize «prefix» i1
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← lift (UScalar.cast .U16 suffix)
    let i6 ← gamgee128.gf.gf_mul i4 i5
    let prod_except_i ← lift (UScalar.cast .U8 i6)
    let i7 ← lift (UScalar.cast .U16 prod_except_i)
    let i8 ← lift (UScalar.cast .U16 inv_all)
    let i9 ← gamgee128.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a1 ← Array.update inv i1 i10
    let i11 ← lift (UScalar.cast .U16 suffix)
    let i12 ← lift (UScalar.cast .U16 safe_a)
    let i13 ← gamgee128.gf.gf_mul i11 i12
    let suffix1 ← lift (UScalar.cast .U8 i13)
    ok (cont (a1, suffix1, i1))
  else ok (done inv)
/-- [gamgee::gamgee128::reed_solomon::batch_inverse]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop]
def gamgee128.reed_solomon.batch_inverse_loop1
  (a : Array Std.U8 16#usize) (inv : Array Std.U8 16#usize)
  («prefix» : Array Std.U8 16#usize) (inv_all : Std.U8) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (inv1, suffix1, i1) => gamgee128.reed_solomon.batch_inverse_loop1.body
      a «prefix» inv_all inv1 suffix1 i1)
    (inv, suffix, i)
/-- [gamgee::gamgee128::reed_solomon::batch_inverse]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 158:0-184:1 -/
def gamgee128.reed_solomon.batch_inverse
  (a : Array Std.U8 16#usize) : Result (Array Std.U8 16#usize) := do
  let inv := Array.repeat 16#usize 0#u8
  let «prefix» := Array.repeat 16#usize 0#u8
  let (prefix1, acc) ←
    gamgee128.reed_solomon.batch_inverse_loop0
      { start := 0#usize, «end» := gamgee128.params.K } a «prefix» 1#u8
  let i ← lift (UScalar.cast .U16 acc)
  let i1 ← gamgee128.gf.gf_inverse i
  let inv_all ← lift (UScalar.cast .U8 i1)
  let inv1 ←
    gamgee128.reed_solomon.batch_inverse_loop1 a inv prefix1 inv_all 1#u8
      gamgee128.params.K
  let _ ← ct.zeroize_u8 prefix1
  ok inv1
/-- [gamgee::gamgee128::reed_solomon::evaluate_poly_at_powers]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.evaluate_poly_at_powers_loop.body
  (poly : Array Std.U16 8#usize) (beta_inv_pows : Array Std.U8 7#usize)
  (iter : core.ops.range.RangeInclusive Std.Usize) (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) × Std.U16)
    Std.U16)
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j - 1#usize
    let i1 ← Array.index_usize beta_inv_pows i
    let beta_j ← lift (UScalar.cast .U16 i1)
    let i2 ← Array.index_usize poly j
    let i3 ← gamgee128.gf.gf_mul i2 beta_j
    let out1 ← lift (out ^^^ i3)
    ok (cont (iter1, out1))
/-- [gamgee::gamgee128::reed_solomon::evaluate_poly_at_powers]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop]
def gamgee128.reed_solomon.evaluate_poly_at_powers_loop
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (poly : Array Std.U16 8#usize) (beta_inv_pows : Array Std.U8 7#usize)
  (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) =>
      gamgee128.reed_solomon.evaluate_poly_at_powers_loop.body poly
      beta_inv_pows iter1 out1)
    (iter, out)
/-- [gamgee::gamgee128::reed_solomon::evaluate_poly_at_powers]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 138:0-145:1 -/
def gamgee128.reed_solomon.evaluate_poly_at_powers
  (poly : Array Std.U16 8#usize) (beta_inv_pows : Array Std.U8 7#usize) :
  Result Std.U16
  := do
  let out ← Array.index_usize poly 0#usize
  let i ← gamgee128.reed_solomon.T
  let iter ← core.ops.range.RangeInclusive.new 1#usize i
  gamgee128.reed_solomon.evaluate_poly_at_powers_loop iter poly beta_inv_pows
    out
/-- [gamgee::gamgee128::reed_solomon::make_nonzero_mask]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 15:0-18:1 -/
def gamgee128.reed_solomon.make_nonzero_mask
  (x : Std.U16) : Result Std.U16 := do
  let i ← lift (core.num.U16.wrapping_sub 0#u16 x)
  let i1 ← lift (x ^^^ i)
  let i2 ← i1 >>> 15#i32
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
  ct.barrier core.marker.CopyU16 mask
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.correct_errors_loop0.body
  (sigma : Array Std.U16 8#usize) (sigma_odd : Array Std.U16 8#usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 8#usize) × Std.Usize) (Array Std.U16
    8#usize))
  := do
  let i1 ← gamgee128.reed_solomon.T
  if i <= i1
  then
    let i2 ← Array.index_usize sigma i
    let a ← Array.update sigma_odd i i2
    let i3 ← i + 2#usize
    ok (cont (a, i3))
  else ok (done sigma_odd)
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop]
def gamgee128.reed_solomon.correct_errors_loop0
  (sigma : Array Std.U16 8#usize) (sigma_odd : Array Std.U16 8#usize)
  (i : Std.Usize) :
  Result (Array Std.U16 8#usize)
  := do
  loop
    (fun (sigma_odd1, i1) => gamgee128.reed_solomon.correct_errors_loop0.body
      sigma sigma_odd1 i1)
    (sigma_odd, i)
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.correct_errors_loop1.body
  (z : Array Std.U16 8#usize) (sigma_odd : Array Std.U16 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (numerator_array : Array Std.U8 16#usize)
  (denominator_array : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize) × (Array Std.U8 16#usize)) ((Array Std.U8 16#usize) × (Array
    Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numerator_array, denominator_array))
  | some i =>
    let a ← Array.index_usize gamgee128.params.EVAL_ALPHA_POW i
    let i1 ← gamgee128.reed_solomon.evaluate_poly_at_powers z a
    let i2 ← lift (UScalar.cast .U8 i1)
    let a1 ← Array.update numerator_array i i2
    let i3 ← gamgee128.reed_solomon.evaluate_poly_at_powers sigma_odd a
    let i4 ← lift (UScalar.cast .U8 i3)
    let a2 ← Array.update denominator_array i i4
    ok (cont (iter1, a1, a2))
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop]
def gamgee128.reed_solomon.correct_errors_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 8#usize)
  (sigma_odd : Array Std.U16 8#usize) (numerator_array : Array Std.U8 16#usize)
  (denominator_array : Array Std.U8 16#usize) :
  Result ((Array Std.U8 16#usize) × (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, numerator_array1, denominator_array1) =>
      gamgee128.reed_solomon.correct_errors_loop1.body z sigma_odd iter1
      numerator_array1 denominator_array1)
    (iter, numerator_array, denominator_array)
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.correct_errors_loop2.body
  (cdw_bytes : Array Std.U8 30#usize) (error_positions : Array Std.U8 16#usize)
  (numerator_array : Array Std.U8 16#usize)
  (denominator_array : Array Std.U8 16#usize)
  (inverse_denominator_array : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (message : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize)) (Array Std.U8 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let i1 ← Array.index_usize error_positions i
    let i2 ← lift (UScalar.cast .U16 i1)
    let has_error ← gamgee128.reed_solomon.make_nonzero_mask i2
    let i3 ← Array.index_usize denominator_array i
    let i4 ← lift (UScalar.cast .U16 i3)
    let den_nonzero ← gamgee128.reed_solomon.make_nonzero_mask i4
    let valid ← lift (has_error &&& den_nonzero)
    let i5 ← Array.index_usize numerator_array i
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← Array.index_usize inverse_denominator_array i
    let i8 ← lift (UScalar.cast .U16 i7)
    let i9 ← gamgee128.gf.gf_mul i6 i8
    let mag ← lift (UScalar.cast .U8 i9)
    let i10 ← lift (UScalar.cast .U8 valid)
    let corr ← lift (i10 &&& mag)
    let i11 ← gamgee128.params.N1 - gamgee128.params.K
    let i12 ← i + i11
    let i13 ← Array.index_usize cdw_bytes i12
    let i14 ← lift (i13 ^^^ corr)
    let a ← Array.update message i i14
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::correct_errors]: loop 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop]
def gamgee128.reed_solomon.correct_errors_loop2
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 30#usize)
  (error_positions : Array Std.U8 16#usize) (message : Array Std.U8 16#usize)
  (numerator_array : Array Std.U8 16#usize)
  (denominator_array : Array Std.U8 16#usize)
  (inverse_denominator_array : Array Std.U8 16#usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (iter1, message1) => gamgee128.reed_solomon.correct_errors_loop2.body
      cdw_bytes error_positions numerator_array denominator_array
      inverse_denominator_array iter1 message1)
    (iter, message)
/-- [gamgee::gamgee128::reed_solomon::correct_errors]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 203:0-244:1 -/
def gamgee128.reed_solomon.correct_errors
  (cdw_bytes : Array Std.U8 30#usize) (syndromes : Array Std.U16 14#usize)
  (sigma : Array Std.U16 8#usize) (error_positions : Array Std.U8 16#usize) :
  Result (Array Std.U8 16#usize)
  := do
  let message := Array.repeat 16#usize 0#u8
  let z ← gamgee128.reed_solomon.compute_z_polynomial syndromes sigma
  let sigma_odd := Array.repeat 8#usize 0#u16
  let sigma_odd1 ←
    gamgee128.reed_solomon.correct_errors_loop0 sigma sigma_odd 1#usize
  let numerator_array := Array.repeat 16#usize 0#u8
  let denominator_array := Array.repeat 16#usize 0#u8
  let (numerator_array1, denominator_array1) ←
    gamgee128.reed_solomon.correct_errors_loop1
      { start := 0#usize, «end» := gamgee128.params.K } z sigma_odd1
      numerator_array denominator_array
  let inverse_denominator_array ←
    gamgee128.reed_solomon.batch_inverse denominator_array1
  let message1 ←
    gamgee128.reed_solomon.correct_errors_loop2
      { start := 0#usize, «end» := gamgee128.params.K } cdw_bytes
      error_positions message numerator_array1 denominator_array1
      inverse_denominator_array
  let _ ← ct.zeroize_u16 z
  let _ ← ct.zeroize_u16 sigma_odd1
  let _ ← ct.zeroize_u8 numerator_array1
  let _ ← ct.zeroize_u8 denominator_array1
  let _ ← ct.zeroize_u8 inverse_denominator_array
  ok message1
/-- [gamgee::gamgee128::reed_solomon::compute_error_positions]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_error_positions_loop.body
  (sigma : Array Std.U16 8#usize) (iter : core.ops.range.Range Std.Usize)
  (error_positions : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize)) (Array Std.U8 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done error_positions)
  | some i =>
    let a ← Array.index_usize gamgee128.params.EVAL_ALPHA_POW i
    let val ← gamgee128.reed_solomon.evaluate_poly_at_powers sigma a
    let i1 ← lift (val &&& 255#u16)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← gamgee128.reed_solomon.is_zero i2
    let a1 ← Array.update error_positions i i3
    ok (cont (iter1, a1))
/-- [gamgee::gamgee128::reed_solomon::compute_error_positions]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_error_positions_loop
  (iter : core.ops.range.Range Std.Usize) (sigma : Array Std.U16 8#usize)
  (error_positions : Array Std.U8 16#usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (iter1, error_positions1) =>
      gamgee128.reed_solomon.compute_error_positions_loop.body sigma iter1
      error_positions1)
    (iter, error_positions)
/-- [gamgee::gamgee128::reed_solomon::compute_error_positions]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 148:0-155:1 -/
def gamgee128.reed_solomon.compute_error_positions
  (sigma : Array Std.U16 8#usize) : Result (Array Std.U8 16#usize) := do
  let error_positions := Array.repeat 16#usize 0#u8
  gamgee128.reed_solomon.compute_error_positions_loop
    { start := 0#usize, «end» := gamgee128.params.K } sigma error_positions
/-- [gamgee::gamgee128::reed_solomon::sigma_update]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.sigma_update_loop.body
  (x_sigma_rho : Array Std.U16 8#usize) (d : Std.U16) (lim : Std.Usize)
  (sigma : Array Std.U16 8#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 8#usize) × Std.Usize) (Array Std.U16
    8#usize))
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize x_sigma_rho i
    let i2 ← gamgee128.gf.gf_mul d i1
    let i3 ← Array.index_usize sigma i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update sigma i i4
    let i5 ← i + 1#usize
    ok (cont (a, i5))
  else ok (done sigma)
/-- [gamgee::gamgee128::reed_solomon::sigma_update]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop]
def gamgee128.reed_solomon.sigma_update_loop
  (sigma : Array Std.U16 8#usize) (x_sigma_rho : Array Std.U16 8#usize)
  (d : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result (Array Std.U16 8#usize)
  := do
  loop
    (fun (sigma1, i1) => gamgee128.reed_solomon.sigma_update_loop.body
      x_sigma_rho d lim sigma1 i1)
    (sigma, i)
/-- [gamgee::gamgee128::reed_solomon::sigma_update]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 39:0-45:1 -/
@[reducible]
def gamgee128.reed_solomon.sigma_update
  (sigma : Array Std.U16 8#usize) (x_sigma_rho : Array Std.U16 8#usize)
  (d : Std.U16) (lim : Std.Usize) :
  Result (Array Std.U16 8#usize)
  := do
  gamgee128.reed_solomon.sigma_update_loop sigma x_sigma_rho d lim 1#usize
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
  (sigma_mu : Array Std.U16 8#usize) (promote_mask : Std.U16)
  (x_sigma_rho : Array Std.U16 8#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 8#usize) × Std.Usize) (Array Std.U16
    8#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize sigma_mu i1
    let i3 ← lift (promote_mask &&& i2)
    let i4 ← lift (~~~ promote_mask)
    let i5 ← Array.index_usize x_sigma_rho i1
    let i6 ← lift (i4 &&& i5)
    let i7 ← lift (i3 ^^^ i6)
    let a ← Array.update x_sigma_rho i i7
    ok (cont (a, i1))
  else ok (done x_sigma_rho)
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop0
  (x_sigma_rho : Array Std.U16 8#usize) (sigma_mu : Array Std.U16 8#usize)
  (promote_mask : Std.U16) (i : Std.Usize) :
  Result (Array Std.U16 8#usize)
  := do
  loop
    (fun (x_sigma_rho1, i1) =>
      gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
      sigma_mu promote_mask x_sigma_rho1 i1)
    (x_sigma_rho, i)
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
  (syndrome : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize)
  (mu : Std.U16) (lim : Std.Usize) (d_mu : Std.U16) (i : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.Usize) Std.U16)
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize sigma i
    let i2 ← lift (UScalar.cast .Usize mu)
    let i3 ← i2 + 1#usize
    let i4 ← i3 - i
    let i5 ← Array.index_usize syndrome i4
    let i6 ← gamgee128.gf.gf_mul i1 i5
    let d_mu1 ← lift (d_mu ^^^ i6)
    let i7 ← i + 1#usize
    ok (cont (d_mu1, i7))
  else ok (done d_mu)
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop 2:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop1
  (syndrome : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize)
  (d_mu : Std.U16) (mu : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (d_mu1, i1) =>
      gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
      syndrome sigma mu lim d_mu1 i1)
    (d_mu, i)
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0.body
  (i : Std.Usize) (syndrome : Array Std.U16 14#usize)
  (iter : core.ops.range.Range Std.U16) (sigma : Array Std.U16 8#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 8#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Array Std.U16
    8#usize) × Std.U16 × (Array Std.U16 8#usize) × Std.U16 × Std.U16 ×
    Std.U16 × Std.U16) ((Array Std.U16 8#usize) × (Array Std.U16 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (sigma, x_sigma_rho))
  | some mu =>
    let i1 ← lift (core.num.U16.wrapping_sub 0#u16 d_mu)
    let i2 ← i1 >>> 15#i32
    let d_nonzero_mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
    let i3 ← gamgee128.gf.gf_inverse d_rho
    let d_mu_over_d_rho ← gamgee128.gf.gf_mul d_mu i3
    let i4 ← lift (UScalar.cast .Usize mu)
    let i5 ← i4 + 1#usize
    let lim ←
      if i5 < i
      then do
           let i6 ← lift (UScalar.cast .Usize mu)
           i6 + 1#usize
      else ok i
    let sigma1 ←
      gamgee128.reed_solomon.sigma_update sigma x_sigma_rho d_mu_over_d_rho lim
    let i6 ← lift (core.num.U16.wrapping_sub mu rho)
    let deg_x_sigma_rho ← lift (core.num.U16.wrapping_add i6 deg_sigma_rho)
    let i7 ← lift (core.num.U16.wrapping_sub deg_sigma deg_x_sigma_rho)
    let i8 ← i7 >>> 15#i32
    let deg_would_grow_mask ← lift (core.num.U16.wrapping_sub 0#u16 i8)
    let i9 ← lift (d_nonzero_mask &&& deg_would_grow_mask)
    let promote_mask ← ct.barrier core.marker.CopyU16 i9
    let i10 ← lift (deg_x_sigma_rho ^^^ deg_sigma)
    let i11 ← lift (promote_mask &&& i10)
    let deg_sigma1 ← lift (deg_sigma ^^^ i11)
    let x_sigma_rho1 ←
      gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop0
        x_sigma_rho sigma promote_mask i
    let _ ← ct.zeroize_u16 sigma
    let i12 ← lift (deg_sigma ^^^ deg_sigma_rho)
    let i13 ← lift (promote_mask &&& i12)
    let deg_sigma_rho1 ← lift (deg_sigma_rho ^^^ i13)
    let i14 ← lift (mu ^^^ rho)
    let i15 ← lift (promote_mask &&& i14)
    let rho1 ← lift (rho ^^^ i15)
    let i16 ← lift (d_mu ^^^ d_rho)
    let i17 ← lift (promote_mask &&& i16)
    let d_rho1 ← lift (d_rho ^^^ i17)
    let i18 ← lift (UScalar.cast .Usize mu)
    let i19 ← i18 + 1#usize
    let i20 ← 2#usize * i
    if i19 < i20
    then
      let i21 ← lift (UScalar.cast .Usize mu)
      let i22 ← i21 + 1#usize
      let d_mu1 ← Array.index_usize syndrome i22
      let i23 ← lift (UScalar.cast .Usize mu)
      let i24 ← i23 + 1#usize
      let lim1 ←
        if i24 < i
        then do
             let i25 ← lift (UScalar.cast .Usize mu)
             i25 + 1#usize
        else ok i
      let d_mu2 ←
        gamgee128.reed_solomon.compute_error_locator_polynomial_loop0_loop1
          syndrome sigma1 d_mu1 mu lim1 1#usize
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu2))
    else
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu))
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_error_locator_polynomial_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.U16)
  (syndrome : Array Std.U16 14#usize) (sigma : Array Std.U16 8#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 8#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result ((Array Std.U16 8#usize) × (Array Std.U16 8#usize))
  := do
  loop
    (fun (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
      d_rho1, d_mu1) =>
      gamgee128.reed_solomon.compute_error_locator_polynomial_loop0.body i
      syndrome iter1 sigma1 deg_sigma1 x_sigma_rho1 deg_sigma_rho1 rho1 d_rho1
      d_mu1)
    (iter, sigma, deg_sigma, x_sigma_rho, deg_sigma_rho, rho, d_rho, d_mu)
/-- [gamgee::gamgee128::reed_solomon::compute_error_locator_polynomial]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 82:0-135:1 -/
def gamgee128.reed_solomon.compute_error_locator_polynomial
  (syndrome : Array Std.U16 14#usize) : Result (Array Std.U16 8#usize) := do
  let sigma := Array.repeat 8#usize 0#u16
  let x_sigma_rho := Array.repeat 8#usize 0#u16
  let a ← Array.update x_sigma_rho 1#usize 1#u16
  let d_mu ← Array.index_usize syndrome 0#usize
  let a1 ← Array.update sigma 0#usize 1#u16
  let i ← gamgee128.reed_solomon.T
  let i1 ← 2#usize * i
  let i2 ← lift (UScalar.cast .U16 i1)
  let (sigma1, x_sigma_rho1) ←
    gamgee128.reed_solomon.compute_error_locator_polynomial_loop0 i
      { start := 0#u16, «end» := i2 } syndrome a1 0#u16 a 0#u16 65535#u16
      1#u16 d_mu
  let _ ← ct.zeroize_u16 x_sigma_rho1
  ok sigma1
/-- [gamgee::gamgee128::params::ALPHA_IJ_POW]
    Source: 'src/gamgee128/params.rs', lines 42:0-57:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.ALPHA_IJ_POW : Array (Array Std.U8 29#usize) 14#usize :=
  Array.make 14#usize [
    Array.make 29#usize [
      3#u8, 5#u8, 15#u8, 17#u8, 51#u8, 85#u8, 255#u8, 26#u8, 46#u8, 114#u8,
      150#u8, 161#u8, 248#u8, 19#u8, 53#u8, 95#u8, 225#u8, 56#u8, 72#u8,
      216#u8, 115#u8, 149#u8, 164#u8, 247#u8, 2#u8, 6#u8, 10#u8, 30#u8, 34#u8
      ],
    Array.make 29#usize [
      5#u8, 17#u8, 85#u8, 26#u8, 114#u8, 161#u8, 19#u8, 95#u8, 56#u8, 216#u8,
      149#u8, 247#u8, 6#u8, 30#u8, 102#u8, 229#u8, 92#u8, 55#u8, 235#u8,
      106#u8, 217#u8, 144#u8, 230#u8, 83#u8, 4#u8, 20#u8, 68#u8, 79#u8, 104#u8
      ],
    Array.make 29#usize [
      15#u8, 85#u8, 46#u8, 161#u8, 53#u8, 56#u8, 115#u8, 247#u8, 10#u8, 102#u8,
      52#u8, 55#u8, 38#u8, 217#u8, 171#u8, 83#u8, 12#u8, 68#u8, 209#u8, 211#u8,
      205#u8, 103#u8, 59#u8, 98#u8, 8#u8, 120#u8, 158#u8, 107#u8, 127#u8
      ],
    Array.make 29#usize [
      17#u8, 26#u8, 161#u8, 95#u8, 216#u8, 247#u8, 30#u8, 229#u8, 55#u8,
      106#u8, 144#u8, 83#u8, 20#u8, 79#u8, 211#u8, 76#u8, 224#u8, 98#u8, 24#u8,
      131#u8, 107#u8, 129#u8, 73#u8, 181#u8, 16#u8, 11#u8, 187#u8, 254#u8,
      135#u8
      ],
    Array.make 29#usize [
      51#u8, 114#u8, 53#u8, 216#u8, 2#u8, 102#u8, 228#u8, 106#u8, 171#u8, 4#u8,
      204#u8, 211#u8, 212#u8, 77#u8, 8#u8, 131#u8, 189#u8, 179#u8, 154#u8,
      16#u8, 29#u8, 97#u8, 125#u8, 47#u8, 32#u8, 58#u8, 194#u8, 250#u8, 94#u8
      ],
    Array.make 29#usize [
      85#u8, 161#u8, 56#u8, 247#u8, 102#u8, 55#u8, 217#u8, 83#u8, 68#u8,
      211#u8, 103#u8, 98#u8, 120#u8, 107#u8, 179#u8, 181#u8, 80#u8, 187#u8,
      43#u8, 47#u8, 96#u8, 210#u8, 50#u8, 195#u8, 64#u8, 156#u8, 213#u8,
      130#u8, 137#u8
      ],
    Array.make 29#usize [
      255#u8, 19#u8, 115#u8, 30#u8, 228#u8, 217#u8, 245#u8, 79#u8, 205#u8,
      77#u8, 40#u8, 107#u8, 206#u8, 87#u8, 29#u8, 254#u8, 236#u8, 96#u8,
      109#u8, 250#u8, 61#u8, 44#u8, 186#u8, 130#u8, 128#u8, 101#u8, 67#u8,
      165#u8, 153#u8
      ],
    Array.make 29#usize [
      26#u8, 95#u8, 247#u8, 229#u8, 106#u8, 83#u8, 79#u8, 76#u8, 98#u8, 131#u8,
      129#u8, 181#u8, 11#u8, 254#u8, 47#u8, 251#u8, 93#u8, 195#u8, 91#u8,
      159#u8, 130#u8, 155#u8, 234#u8, 252#u8, 27#u8, 69#u8, 168#u8, 18#u8,
      143#u8
      ],
    Array.make 29#usize [
      46#u8, 56#u8, 10#u8, 55#u8, 171#u8, 68#u8, 205#u8, 98#u8, 158#u8, 179#u8,
      249#u8, 187#u8, 146#u8, 96#u8, 194#u8, 195#u8, 237#u8, 213#u8, 223#u8,
      232#u8, 67#u8, 7#u8, 202#u8, 168#u8, 54#u8, 133#u8, 124#u8, 199#u8, 85#u8
      ],
    Array.make 29#usize [
      114#u8, 216#u8, 102#u8, 106#u8, 4#u8, 211#u8, 77#u8, 131#u8, 179#u8,
      16#u8, 97#u8, 47#u8, 58#u8, 250#u8, 64#u8, 159#u8, 188#u8, 232#u8,
      197#u8, 27#u8, 74#u8, 198#u8, 141#u8, 57#u8, 108#u8, 51#u8, 53#u8, 2#u8,
      228#u8
      ],
    Array.make 29#usize [
      150#u8, 149#u8, 52#u8, 144#u8, 204#u8, 103#u8, 40#u8, 129#u8, 249#u8,
      97#u8, 113#u8, 210#u8, 65#u8, 44#u8, 239#u8, 155#u8, 177#u8, 7#u8,
      207#u8, 198#u8, 140#u8, 221#u8, 82#u8, 46#u8, 216#u8, 170#u8, 217#u8,
      60#u8, 76#u8
      ],
    Array.make 29#usize [
      161#u8, 247#u8, 55#u8, 83#u8, 211#u8, 98#u8, 107#u8, 181#u8, 187#u8,
      47#u8, 210#u8, 195#u8, 156#u8, 130#u8, 232#u8, 252#u8, 176#u8, 168#u8,
      41#u8, 57#u8, 199#u8, 46#u8, 115#u8, 52#u8, 171#u8, 209#u8, 59#u8,
      158#u8, 219#u8
      ],
    Array.make 29#usize [
      248#u8, 6#u8, 38#u8, 20#u8, 212#u8, 120#u8, 206#u8, 11#u8, 146#u8, 58#u8,
      65#u8, 156#u8, 157#u8, 101#u8, 99#u8, 69#u8, 81#u8, 133#u8, 253#u8,
      51#u8, 56#u8, 170#u8, 144#u8, 209#u8, 77#u8, 208#u8, 181#u8, 214#u8,
      147#u8
      ],
    Array.make 29#usize [
      19#u8, 30#u8, 217#u8, 79#u8, 77#u8, 107#u8, 87#u8, 254#u8, 96#u8, 250#u8,
      44#u8, 130#u8, 101#u8, 165#u8, 74#u8, 18#u8, 13#u8, 199#u8, 150#u8, 2#u8,
      38#u8, 60#u8, 169#u8, 158#u8, 154#u8, 214#u8, 174#u8, 231#u8, 192#u8
      ]
    ]
/-- [gamgee::gamgee128::reed_solomon::compute_syndromes]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_syndromes_loop0_loop0.body
  (cdw : Array Std.U8 30#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 14#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    14#usize)) (Array Std.U16 14#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some j =>
    let i1 ← Array.index_usize cdw j
    let i2 ← lift (UScalar.cast .U16 i1)
    massert (i < 14#usize)
    let i3 ← j - 1#usize
    let a ← Array.index_usize gamgee128.params.ALPHA_IJ_POW i
    let i4 ← Array.index_usize a i3
    let i5 ← lift (UScalar.cast .U16 i4)
    let i6 ← gamgee128.gf.gf_mul i2 i5
    let i7 ← Array.index_usize syndromes i
    let i8 ← lift (i7 ^^^ i6)
    let a1 ← Array.update syndromes i i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee128::reed_solomon::compute_syndromes]: loop 1:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_syndromes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 30#usize)
  (syndromes : Array Std.U16 14#usize) (i : Std.Usize) :
  Result (Array Std.U16 14#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee128.reed_solomon.compute_syndromes_loop0_loop0.body cdw i iter1
      syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee128::reed_solomon::compute_syndromes]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop_body]
def gamgee128.reed_solomon.compute_syndromes_loop0.body
  (cdw : Array Std.U8 30#usize) (iter : core.ops.range.Range Std.Usize)
  (syndromes : Array Std.U16 14#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    14#usize)) (Array Std.U16 14#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some i =>
    let syndromes1 ←
      gamgee128.reed_solomon.compute_syndromes_loop0_loop0
        { start := 1#usize, «end» := gamgee128.params.N1 } cdw syndromes i
    let i1 ← Array.index_usize cdw 0#usize
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← Array.index_usize syndromes1 i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update syndromes1 i i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_solomon::compute_syndromes]: loop 0:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop]
def gamgee128.reed_solomon.compute_syndromes_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 30#usize)
  (syndromes : Array Std.U16 14#usize) :
  Result (Array Std.U16 14#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee128.reed_solomon.compute_syndromes_loop0.body cdw iter1 syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee128::reed_solomon::compute_syndromes]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 69:0-78:1 -/
def gamgee128.reed_solomon.compute_syndromes
  (cdw : Array Std.U8 30#usize) : Result (Array Std.U16 14#usize) := do
  let syndromes := Array.repeat 14#usize 0#u16
  let i ← gamgee128.reed_solomon.T
  let i1 ← 2#usize * i
  gamgee128.reed_solomon.compute_syndromes_loop0
    { start := 0#usize, «end» := i1 } cdw syndromes
/-- [gamgee::gamgee128::reed_solomon::decode]:
    Source: 'src/gamgee128/../generic/reed_solomon.rs', lines 247:0-257:1
    Visibility: public -/
def gamgee128.reed_solomon.decode
  (cdw : Array Std.U8 30#usize) : Result (Array Std.U8 16#usize) := do
  let syndromes ← gamgee128.reed_solomon.compute_syndromes cdw
  let sigma ←
    gamgee128.reed_solomon.compute_error_locator_polynomial syndromes
  let error_positions ← gamgee128.reed_solomon.compute_error_positions sigma
  let message ←
    gamgee128.reed_solomon.correct_errors cdw syndromes sigma error_positions
  let _ ← ct.zeroize_u16 syndromes
  let _ ← ct.zeroize_u16 sigma
  let _ ← ct.zeroize_u8 error_positions
  ok message
/-- [gamgee::gamgee128::reed_muller::find_peaks]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop_body]
def gamgee128.reed_muller.find_peaks_loop.body
  (transform : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.I32
    × Std.I32) (Std.I32 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (peak_value, peak_pos))
  | some i =>
    let i1 ← Array.index_usize transform i
    let t ← lift (IScalar.cast .I32 i1)
    let i2 ← lift (IScalar.cast_fromBool .I32 (t > 0#i32))
    let pos_mask ← -. i2
    let i3 ← lift (pos_mask &&& t)
    let i4 ← lift (~~~ pos_mask)
    let i5 ← lift (core.num.I32.wrapping_sub 0#i32 t)
    let i6 ← lift (i4 &&& i5)
    let absolute ← lift (i3 ||| i6)
    let i7 ← lift (core.num.I32.wrapping_sub peak_abs_value absolute)
    let gt ← i7 >>> 31#i32
    let i8 ← lift (gt &&& t)
    let i9 ← lift (~~~ gt)
    let i10 ← lift (i9 &&& peak_value)
    let peak_value1 ← lift (i8 ||| i10)
    let i11 ← lift (UScalar.hcast .I32 i)
    let i12 ← lift (gt &&& i11)
    let i13 ← lift (~~~ gt)
    let i14 ← lift (i13 &&& peak_pos)
    let peak_pos1 ← lift (i12 ||| i14)
    let i15 ← lift (gt &&& absolute)
    let i16 ← lift (~~~ gt)
    let i17 ← lift (i16 &&& peak_abs_value)
    let peak_abs_value1 ← lift (i15 ||| i17)
    ok (cont (iter1, peak_abs_value1, peak_value1, peak_pos1))
/-- [gamgee::gamgee128::reed_muller::find_peaks]: loop 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop]
def gamgee128.reed_muller.find_peaks_loop
  (iter : core.ops.range.Range Std.Usize) (transform : Array Std.I16 128#usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (Std.I32 × Std.I32)
  := do
  loop
    (fun (iter1, peak_abs_value1, peak_value1, peak_pos1) =>
      gamgee128.reed_muller.find_peaks_loop.body transform iter1
      peak_abs_value1 peak_value1 peak_pos1)
    (iter, peak_abs_value, peak_value, peak_pos)
/-- [gamgee::gamgee128::reed_muller::find_peaks]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 91:0-106:1 -/
def gamgee128.reed_muller.find_peaks
  (transform : Array Std.I16 128#usize) : Result Std.I32 := do
  let (peak_value, peak_pos) ←
    gamgee128.reed_muller.find_peaks_loop
      { start := 0#usize, «end» := 128#usize } transform 0#i32 0#i32 0#i32
  let i ← lift (IScalar.cast_fromBool .I32 (peak_value > 0#i32))
  let i1 ← 128#i32 * i
  ok (peak_pos ||| i1)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop_body]
def gamgee128.reed_muller.expand_and_sum_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 2#usize) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies 0#usize
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← part * 32#usize
    let i5 ← i4 + bit
    let i6 ← lift (UScalar.hcast .I16 i3)
    let a1 ← Array.update dest i5 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop]
def gamgee128.reed_muller.expand_and_sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee128.reed_muller.expand_and_sum_loop0_loop0.body copies part iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop_body]
def gamgee128.reed_muller.expand_and_sum_loop0.body
  (copies : Array (Array Std.U32 4#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee128.reed_muller.expand_and_sum_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop]
def gamgee128.reed_muller.expand_and_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee128.reed_muller.expand_and_sum_loop0.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop body 4:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop_body]
def gamgee128.reed_muller.expand_and_sum_loop1_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 2#usize) (c : Std.Usize)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies c
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.hcast .I16 i3)
    let i5 ← part * 32#usize
    let i6 ← i5 + bit
    let i7 ← Array.index_usize dest i6
    let i8 ← i7 + i4
    let a1 ← Array.update dest i6 i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop 4:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop]
def gamgee128.reed_muller.expand_and_sum_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) (c : Std.Usize)
  (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee128.reed_muller.expand_and_sum_loop1_loop0_loop0.body copies c part
      iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop body 3:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop_body]
def gamgee128.reed_muller.expand_and_sum_loop1_loop0.body
  (copies : Array (Array Std.U32 4#usize) 2#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee128.reed_muller.expand_and_sum_loop1_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies c part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop 3:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop]
def gamgee128.reed_muller.expand_and_sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) (c : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee128.reed_muller.expand_and_sum_loop1_loop0.body copies c iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop_body]
def gamgee128.reed_muller.expand_and_sum_loop1.body
  (copies : Array (Array Std.U32 4#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some c =>
    let dest1 ←
      gamgee128.reed_muller.expand_and_sum_loop1_loop0
        { start := 0#usize, «end» := 4#usize } dest copies c
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]: loop 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop]
def gamgee128.reed_muller.expand_and_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee128.reed_muller.expand_and_sum_loop1.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee128::reed_muller::expand_and_sum]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 75:0-88:1 -/
def gamgee128.reed_muller.expand_and_sum
  (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (Array Std.I16 128#usize)
  := do
  let dest1 ←
    gamgee128.reed_muller.expand_and_sum_loop0
      { start := 0#usize, «end» := 4#usize } dest copies
  let i ← gamgee128.reed_muller.MULTIPLICITY
  gamgee128.reed_muller.expand_and_sum_loop1 { start := 1#usize, «end» := i }
    dest1 copies
/-- [gamgee::gamgee128::reed_muller::butterfly]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop_body]
def gamgee128.reed_muller.butterfly_loop.body
  (p1 : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (p2 : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p2)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize p1 i1
    let i3 ← i1 + 1#usize
    let i4 ← Array.index_usize p1 i3
    let i5 ← i2 + i4
    let p21 ← Array.update p2 i i5
    let i6 ← Array.index_usize p1 i1
    let i7 ← i1 + 1#usize
    let i8 ← Array.index_usize p1 i7
    let i9 ← i6 - i8
    let i10 ← i + 64#usize
    let a ← Array.update p21 i10 i9
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::reed_muller::butterfly]: loop 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop]
def gamgee128.reed_muller.butterfly_loop
  (iter : core.ops.range.Range Std.Usize) (p1 : Array Std.I16 128#usize)
  (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, p21) => gamgee128.reed_muller.butterfly_loop.body p1 iter1
      p21)
    (iter, p2)
/-- [gamgee::gamgee128::reed_muller::butterfly]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 66:0-71:1 -/
@[reducible]
def gamgee128.reed_muller.butterfly
  (p1 : Array Std.I16 128#usize) (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  gamgee128.reed_muller.butterfly_loop
    { start := 0#usize, «end» := 64#usize } p1 p2
/-- [gamgee::gamgee128::reed_muller::hadamard]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 54:0-63:1 -/
def gamgee128.reed_muller.hadamard
  (src : Array Std.I16 128#usize) (dst : Array Std.I16 128#usize) :
  Result ((Array Std.I16 128#usize) × (Array Std.I16 128#usize))
  := do
  let dst1 ← gamgee128.reed_muller.butterfly src dst
  let src1 ← gamgee128.reed_muller.butterfly dst1 src
  let dst2 ← gamgee128.reed_muller.butterfly src1 dst1
  let src2 ← gamgee128.reed_muller.butterfly dst2 src1
  let dst3 ← gamgee128.reed_muller.butterfly src2 dst2
  let src3 ← gamgee128.reed_muller.butterfly dst3 src2
  let dst4 ← gamgee128.reed_muller.butterfly src3 dst3
  ok (src3, dst4)
/-- [gamgee::gamgee128::reed_muller::get_u32]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 22:0-24:1 -/
def gamgee128.reed_muller.get_u32
  (cdw : Array Std.U64 120#usize) (idx : Std.Usize) : Result Std.U32 := do
  let i ← idx / 2#usize
  let i1 ← Array.index_usize cdw i
  let i2 ← idx % 2#usize
  let i3 ← 32#usize * i2
  let i4 ← i1 >>> i3
  ok (UScalar.cast .U32 i4)
/-- [gamgee::gamgee128::reed_muller::decode]: loop body 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.decode_loop0_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 120#usize) (i1 : Std.Usize)
  (copy : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 2#usize)) (Array (Array Std.U32 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some part =>
    let i2 ← i1 * i
    let i3 ← i2 + copy
    let i4 ← i3 * 4#usize
    let i5 ← i4 + part
    let i6 ← gamgee128.reed_muller.get_u32 cdw i5
    let (a, index_mut_back) ← Array.index_mut_usize copies copy
    let a1 ← Array.update a part i6
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::reed_muller::decode]: loop 2:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.decode_loop0_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 120#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) (copy : Std.Usize) :
  Result (Array (Array Std.U32 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, copies1) =>
      gamgee128.reed_muller.decode_loop0_loop0_loop0.body i cdw i1 copy iter1
      copies1)
    (iter, copies)
/-- [gamgee::gamgee128::reed_muller::decode]: loop body 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.decode_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 120#usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 2#usize)) (Array (Array Std.U32 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some copy =>
    let copies1 ←
      gamgee128.reed_muller.decode_loop0_loop0_loop0 i
        { start := 0#usize, «end» := 4#usize } cdw i1 copies copy
    ok (cont (iter1, copies1))
/-- [gamgee::gamgee128::reed_muller::decode]: loop 1:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.decode_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 120#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 2#usize) :
  Result (Array (Array Std.U32 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, copies1) => gamgee128.reed_muller.decode_loop0_loop0.body i
      cdw i1 iter1 copies1)
    (iter, copies)
/-- [gamgee::gamgee128::reed_muller::decode]: loop body 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.reed_muller.decode_loop0.body
  (cdw : Array Std.U64 120#usize) (iter : core.ops.range.Range Std.Usize)
  (msg : Array Std.U8 30#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    30#usize) × (Array Std.I16 128#usize) × (Array Std.I16 128#usize))
    ((Array Std.U8 30#usize) × (Array Std.I16 128#usize) × (Array Std.I16
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (msg, expanded, transform))
  | some i =>
    let a := Array.repeat 4#usize 0#u32
    let copies := Array.repeat 2#usize a
    let i1 ← gamgee128.reed_muller.MULTIPLICITY
    let copies1 ←
      gamgee128.reed_muller.decode_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } cdw i copies
    let expanded1 ← gamgee128.reed_muller.expand_and_sum expanded copies1
    let (expanded2, transform1) ←
      gamgee128.reed_muller.hadamard expanded1 transform
    let i2 ← lift (UScalar.hcast .I16 i1)
    let i3 ← 64#i16 * i2
    let i4 ← Array.index_usize transform1 0#usize
    let i5 ← i4 - i3
    let transform2 ← Array.update transform1 0#usize i5
    let i6 ← gamgee128.reed_muller.find_peaks transform2
    let i7 ← lift (IScalar.hcast .U8 i6)
    let a1 ← Array.update msg i i7
    let _ ← ct.zeroize_rows_u32 copies1
    ok (cont (iter1, a1, expanded2, transform2))
/-- [gamgee::gamgee128::reed_muller::decode]: loop 0:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop]
def gamgee128.reed_muller.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 120#usize)
  (msg : Array Std.U8 30#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result ((Array Std.U8 30#usize) × (Array Std.I16 128#usize) × (Array
    Std.I16 128#usize))
  := do
  loop
    (fun (iter1, msg1, expanded1, transform1) =>
      gamgee128.reed_muller.decode_loop0.body cdw iter1 msg1 expanded1
      transform1)
    (iter, msg, expanded, transform)
/-- [gamgee::gamgee128::reed_muller::decode]:
    Source: 'src/gamgee128/../generic/reed_muller.rs', lines 124:0-144:1
    Visibility: public -/
def gamgee128.reed_muller.decode
  (cdw : Array Std.U64 120#usize) : Result (Array Std.U8 30#usize) := do
  let msg := Array.repeat 30#usize 0#u8
  let expanded := Array.repeat 128#usize 0#i16
  let transform := Array.repeat 128#usize 0#i16
  let (msg1, expanded1, transform1) ←
    gamgee128.reed_muller.decode_loop0
      { start := 0#usize, «end» := gamgee128.params.N1 } cdw msg expanded
      transform
  let _ ← ct.zeroize_i16 expanded1
  let _ ← ct.zeroize_i16 transform1
  ok msg1
/-- [gamgee::gamgee128::code::decode]:
    Source: 'src/gamgee128/../generic/code.rs', lines 15:0-20:1
    Visibility: public -/
def gamgee128.code.decode
  (em : Array Std.U64 120#usize) : Result (Array Std.U8 16#usize) := do
  let rs ← gamgee128.reed_muller.decode em
  let m ← gamgee128.reed_solomon.decode rs
  let _ ← ct.zeroize_u8 rs
  ok m
/-- [gamgee::gamgee128::symmetric::G_DOMAIN]
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 8:0-8:23 -/
@[global_simps, irreducible] def gamgee128.symmetric.G_DOMAIN : Std.U8 := 0#u8
/-- [gamgee::gamgee128::symmetric::H_DOMAIN]
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 9:0-9:23 -/
@[global_simps, irreducible] def gamgee128.symmetric.H_DOMAIN : Std.U8 := 1#u8
/-- [gamgee::gamgee128::symmetric::I_DOMAIN]
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 10:0-10:23 -/
@[global_simps, irreducible] def gamgee128.symmetric.I_DOMAIN : Std.U8 := 2#u8
/-- [gamgee::gamgee128::symmetric::J_DOMAIN]
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 11:0-11:23 -/
@[global_simps, irreducible] def gamgee128.symmetric.J_DOMAIN : Std.U8 := 3#u8
/-- [gamgee::gamgee128::symmetric::G2_DOMAIN]
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 13:0-13:24 -/
@[global_simps, irreducible] def gamgee128.symmetric.G2_DOMAIN : Std.U8 := 5#u8
/-- [gamgee::gamgee128::symmetric::xof_init]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 16:0-19:1
    Visibility: public -/
def gamgee128.symmetric.xof_init
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ seed ]))
  hashHasherInst.shake256 s
/-- [gamgee::gamgee128::symmetric::xof_init_dom_sep]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 22:0-26:1
    Visibility: public -/
def gamgee128.symmetric.xof_init_dom_sep
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) (domain_separator : Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ domain_separator ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ seed, s ]))
  hashHasherInst.shake256 s1
/-- [gamgee::gamgee128::params::THETA_BYTES]
    Source: 'src/gamgee128/params.rs', lines 24:0-24:34
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.THETA_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee128::params::SHARED_SECRET_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 42:0-42:42
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.SHARED_SECRET_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee128::params::G_OUTPUT_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 44:0-44:68
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.G_OUTPUT_BYTES : Result Std.Usize :=
  gamgee128.params.SHARED_SECRET_BYTES + gamgee128.params.THETA_BYTES
/-- [gamgee::gamgee128::symmetric::hash_g]: loop body 0:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.symmetric.hash_g_loop0.body
  (first : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize first i
    let a ← Array.update out i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::symmetric::hash_g]: loop 0:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop]
def gamgee128.symmetric.hash_g_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 64#usize)
  (first : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee128.symmetric.hash_g_loop0.body first iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee128::symmetric::hash_g]: loop body 1:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop_body]
def gamgee128.symmetric.hash_g_loop1.body
  (second : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize second i
    let i2 ← 64#usize + i
    let a ← Array.update out i2 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::symmetric::hash_g]: loop 1:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop]
def gamgee128.symmetric.hash_g_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 64#usize)
  (second : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee128.symmetric.hash_g_loop1.body second iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee128::symmetric::hash_g]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 30:0-47:1
    Visibility: public -/
def gamgee128.symmetric.hash_g
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (m : Array Std.U8 16#usize)
  (salt : Array Std.U8 16#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice m)
  let s2 ← lift (Array.to_slice salt)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee128.symmetric.G_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let first ← hashHasherInst.sha3_512 s4
  let out1 ←
    gamgee128.symmetric.hash_g_loop0 { start := 0#usize, «end» := 64#usize }
      out first
  let _ ← ct.zeroize_u8 first
  let i ← gamgee128.params.G_OUTPUT_BYTES
  if i > 64#usize
  then
    let s5 ← lift (Array.to_slice h_ek)
    let s6 ← lift (Array.to_slice m)
    let s7 ← lift (Array.to_slice salt)
    let s8 ←
      lift (Array.to_slice
        (Array.make 1#usize [ gamgee128.symmetric.G2_DOMAIN ]))
    let s9 ← lift (Array.to_slice (Array.make 4#usize [ s5, s6, s7, s8 ]))
    let second ← hashHasherInst.sha3_512 s9
    let i1 ← i - 64#usize
    let out2 ←
      gamgee128.symmetric.hash_g_loop1 { start := 0#usize, «end» := i1 } out1
        second
    let _ ← ct.zeroize_u8 second
    ok out2
  else ok out1
/-- [gamgee::gamgee128::symmetric::hash_h]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 52:0-55:1
    Visibility: public -/
def gamgee128.symmetric.hash_h
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 265600#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice ek)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee128.symmetric.H_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_256 s2
/-- [gamgee::gamgee128::symmetric::hash_i]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 58:0-61:1
    Visibility: public -/
def gamgee128.symmetric.hash_i
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee128.symmetric.I_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_512 s2
/-- [gamgee::gamgee128::symmetric::hash_j]:
    Source: 'src/gamgee128/../generic/symmetric.rs', lines 65:0-68:1
    Visibility: public -/
def gamgee128.symmetric.hash_j
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (sigma : Array Std.U8 16#usize)
  (c_kem : Array Std.U8 278896#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice sigma)
  let s2 ← lift (Array.to_slice c_kem)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee128.symmetric.J_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  hashHasherInst.sha3_256 s4
/-- [gamgee::gamgee128::params::OMEGA_R]
    Source: 'src/gamgee128/params.rs', lines 12:0-12:30
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.OMEGA_R : Std.Usize := 66#usize
/-- [gamgee::gamgee128::params::OMEGA]
    Source: 'src/gamgee128/params.rs', lines 10:0-10:28
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.OMEGA : Std.Usize := 66#usize
/-- [gamgee::gamgee128::params::SAMPLE2_DRAW_BITS]
    Source: 'src/gamgee128/params.rs', lines 17:0-17:41
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.SAMPLE2_DRAW_BITS : Std.Usize := 128#usize
/-- [gamgee::gamgee128::vector::DRAW_BYTES]
    Source: 'src/gamgee128/../generic/vector.rs', lines 13:0-13:48 -/
@[global_simps, irreducible]
def gamgee128.vector.DRAW_BYTES : Result Std.Usize :=
  gamgee128.params.SAMPLE2_DRAW_BITS / 8#usize
/-- [gamgee::gamgee128::vector::FULL_LIMBS]
    Source: 'src/gamgee128/../generic/vector.rs', lines 18:0-18:41 -/
@[global_simps, irreducible]
def gamgee128.vector.FULL_LIMBS : Result Std.Usize := do
  let i ← gamgee128.vector.DRAW_BYTES
  i / 8#usize
/-- [gamgee::gamgee128::vector::HALF_LIMB]
    Source: 'src/gamgee128/../generic/vector.rs', lines 19:0-19:44 -/
@[global_simps, irreducible]
def gamgee128.vector.HALF_LIMB : Result Bool := do
  let i ← gamgee128.vector.DRAW_BYTES
  let i1 ← i % 8#usize
  ok (i1 = 4#usize)
/-- [gamgee::gamgee128::vector::is_equal]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 23:0-25:1 -/
def gamgee128.vector.is_equal
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  let i1 ← lift (core.num.U32.wrapping_sub v2 v1)
  let i2 ← lift (i ||| i1)
  let i3 ← i2 >>> 31#i32
  ok (1#u32 ^^^ i3)
/-- [gamgee::gamgee128::vector::is_less]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 29:0-31:1 -/
def gamgee128.vector.is_less
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  i >>> 31#i32
/-- [gamgee::gamgee128::params::N]
    Source: 'src/gamgee128/params.rs', lines 4:0-4:27
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.N : Std.Usize := 24704#usize
/-- [gamgee::gamgee128::params::N_MU]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 33:0-33:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.N_MU : Result Std.U64 := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← lift (UScalar.cast .U64 gamgee128.params.N)
  i / i1
/-- [gamgee::gamgee128::vector::barrett_reduce]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 35:0-43:1 -/
def gamgee128.vector.barrett_reduce (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← gamgee128.params.N_MU
  let i2 ← i * i1
  let q ← i2 >>> 32#i32
  let i3 ← lift (UScalar.cast .U32 q)
  let i4 ← lift (UScalar.cast .U32 gamgee128.params.N)
  let i5 ← lift (core.num.U32.wrapping_mul i3 i4)
  let r ← lift (core.num.U32.wrapping_sub x i5)
  let i6 ← lift (UScalar.cast .U32 gamgee128.params.N)
  let i7 ← lift (core.num.U32.wrapping_sub r i6)
  let i8 ← i7 >>> 31#i32
  let reduce_flag ← lift (i8 ^^^ 1#u32)
  let mask ← lift (core.num.U32.wrapping_sub 0#u32 reduce_flag)
  let i9 ← lift (UScalar.cast .U32 gamgee128.params.N)
  let i10 ← lift (mask &&& i9)
  ok (core.num.U32.wrapping_sub r i10)
/-- [gamgee::gamgee128::params::REJECTION_THRESHOLD]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 35:0-35:74
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.REJECTION_THRESHOLD : Result Std.U32 := do
  let i ← 1#u32 <<< 24#i32
  let i1 ← lift (UScalar.cast .U32 gamgee128.params.N)
  let i2 ← i / i1
  let i3 ← lift (UScalar.cast .U32 gamgee128.params.N)
  i2 * i3
/-- [gamgee::gamgee128::vector::generate_random_support1]: loop body 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop_body]
def gamgee128.vector.generate_random_support1_loop0_loop0.body
  (support : Array Std.U32 66#usize) (candidate : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i ← Array.index_usize support k
    let i1 ← gamgee128.vector.is_equal i candidate
    let found1 ← lift (found ||| i1)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee128::vector::generate_random_support1]: loop 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop]
def gamgee128.vector.generate_random_support1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 66#usize)
  (candidate : Std.U32) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee128.vector.generate_random_support1_loop0_loop0.body support
      candidate iter1 found1)
    (iter, found)
/-- [gamgee::gamgee128::vector::generate_random_support1]: loop body 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop_body]
def gamgee128.vector.generate_random_support1_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (weight : Std.Usize) (xof : Clause0_Xof)
  (support : Array Std.U32 66#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (ControlFlow (Clause0_Xof × (Array Std.U32 66#usize) × (Array Std.U8
    3#usize) × Std.Usize) (Clause0_Xof × (Array Std.U32 66#usize) × (Array
    Std.U8 3#usize)))
  := do
  if i < weight
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rand_bytes)
    let (xof1, s1) ← hashHasherInst.read xof s
    let rand_bytes1 := to_slice_mut_back s1
    let i1 ← Array.index_usize rand_bytes1 0#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Array.index_usize rand_bytes1 1#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let i6 ← lift (i2 ||| i5)
    let i7 ← Array.index_usize rand_bytes1 2#usize
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< 16#i32
    let candidate ← lift (i6 ||| i9)
    let i10 ← gamgee128.params.REJECTION_THRESHOLD
    let accept ← gamgee128.vector.is_less candidate i10
    let candidate1 ← gamgee128.vector.barrett_reduce candidate
    let found ←
      gamgee128.vector.generate_random_support1_loop0_loop0
        { start := 0#usize, «end» := i } support candidate1 0#u32
    let i11 ← lift (found ^^^ 1#u32)
    let accept1 ← lift (accept &&& i11)
    let a ← Array.update support i candidate1
    let i12 ← lift (UScalar.cast .Usize accept1)
    let i13 ← i + i12
    ok (cont (xof1, a, rand_bytes1, i13))
  else ok (done (xof, support, rand_bytes))
/-- [gamgee::gamgee128::vector::generate_random_support1]: loop 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop]
def gamgee128.vector.generate_random_support1_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize)
  (support : Array Std.U32 66#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (Clause0_Xof × (Array Std.U32 66#usize) × (Array Std.U8 3#usize))
  := do
  loop
    (fun (xof1, support1, rand_bytes1, i1) =>
      gamgee128.vector.generate_random_support1_loop0.body hashHasherInst
      weight xof1 support1 rand_bytes1 i1)
    (xof, support, rand_bytes, i)
/-- [gamgee::gamgee128::vector::generate_random_support1]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 47:0-71:1 -/
def gamgee128.vector.generate_random_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 66#usize) × Clause0_Xof)
  := do
  let support := Array.repeat 66#usize 0#u32
  let rand_bytes := Array.repeat 3#usize 0#u8
  let (xof1, support1, rand_bytes1) ←
    gamgee128.vector.generate_random_support1_loop0 hashHasherInst xof weight
      support rand_bytes 0#usize
  let _ ← ct.zeroize_u8 rand_bytes1
  ok (support1, xof1)
/-- [gamgee::gamgee128::vector::scale_wide]: loop body 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop_body]
def gamgee128.vector.scale_wide_loop0_loop0.body
  (b : Array Std.U8 16#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    8#usize)) (Array Std.U8 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limb)
  | some l =>
    let i ← 8#usize * t
    let i1 ← i + l
    let i2 ← Array.index_usize b i1
    let a ← Array.update limb l i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::vector::scale_wide]: loop 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop]
def gamgee128.vector.scale_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 16#usize)
  (limb : Array Std.U8 8#usize) (t : Std.Usize) :
  Result (Array Std.U8 8#usize)
  := do
  loop
    (fun (iter1, limb1) => gamgee128.vector.scale_wide_loop0_loop0.body b t
      iter1 limb1)
    (iter, limb)
/-- [gamgee::gamgee128::vector::scale_wide]: loop body 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop_body]
def gamgee128.vector.scale_wide_loop0.body
  (b : Array Std.U8 16#usize) (r : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (carry : Std.U128)
  (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × (Array
    Std.U8 8#usize)) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some t =>
    let limb1 ←
      gamgee128.vector.scale_wide_loop0_loop0
        { start := 0#usize, «end» := 8#usize } b limb t
    let i ← lift (core.num.U64.from_le_bytes limb1)
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 * r
    let i3 ← i2 + carry
    let carry1 ← i3 >>> 64#i32
    ok (cont (iter1, carry1, limb1))
/-- [gamgee::gamgee128::vector::scale_wide]: loop 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop]
def gamgee128.vector.scale_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 16#usize)
  (r : Std.U128) (carry : Std.U128) (limb : Array Std.U8 8#usize) :
  Result Std.U128
  := do
  loop
    (fun (iter1, carry1, limb1) => gamgee128.vector.scale_wide_loop0.body b r
      iter1 carry1 limb1)
    (iter, carry, limb)
/-- [gamgee::gamgee128::vector::scale_wide]: loop body 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop_body]
def gamgee128.vector.scale_wide_loop1.body
  (i : Std.Usize) (b : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (top : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    4#usize)) (Array Std.U8 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some l =>
    let i1 ← 8#usize * i
    let i2 ← i1 + l
    let i3 ← Array.index_usize b i2
    let a ← Array.update top l i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::vector::scale_wide]: loop 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop]
def gamgee128.vector.scale_wide_loop1
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.U8 16#usize) (top : Array Std.U8 4#usize) :
  Result (Array Std.U8 4#usize)
  := do
  loop
    (fun (iter1, top1) => gamgee128.vector.scale_wide_loop1.body i b iter1
      top1)
    (iter, top)
/-- [gamgee::gamgee128::vector::scale_wide]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 80:0-98:1 -/
def gamgee128.vector.scale_wide
  (b : Array Std.U8 16#usize) (range : Std.U32) : Result Std.U64 := do
  let r ← lift (UScalar.cast .U128 range)
  let limb := Array.repeat 8#usize 0#u8
  let i ← gamgee128.vector.FULL_LIMBS
  let carry ←
    gamgee128.vector.scale_wide_loop0 { start := 0#usize, «end» := i } b r
      0#u128 limb
  let b1 ← gamgee128.vector.HALF_LIMB
  if b1
  then
    let top := Array.repeat 4#usize 0#u8
    let top1 ←
      gamgee128.vector.scale_wide_loop1 i
        { start := 0#usize, «end» := 4#usize } b top
    let i1 ← lift (core.num.U32.from_le_bytes top1)
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i2 * r
    let i4 ← i3 + carry
    let carry1 ← i4 >>> 32#i32
    ok (UScalar.cast .U64 carry1)
  else ok (UScalar.cast .U64 carry)
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop body 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop_body]
def gamgee128.vector.support2_from_bytes_loop0_loop0.body
  (i : Std.Usize) (bytes : Slice Std.U8) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize)) (Array Std.U8 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some l =>
    let i2 ← i * i1
    let i3 ← i2 + l
    let i4 ← Slice.index_usize bytes i3
    let a ← Array.update word l i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop]
def gamgee128.vector.support2_from_bytes_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (word : Array Std.U8 16#usize) (i1 : Std.Usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (iter1, word1) =>
      gamgee128.vector.support2_from_bytes_loop0_loop0.body i bytes i1 iter1
      word1)
    (iter, word)
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop body 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop_body]
def gamgee128.vector.support2_from_bytes_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (support : Array Std.U32 66#usize) (word : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    66#usize) × (Array Std.U8 16#usize)) ((Array Std.U32 66#usize) × (Array
    Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (support, word))
  | some i =>
    let i1 ← gamgee128.vector.DRAW_BYTES
    let word1 ←
      gamgee128.vector.support2_from_bytes_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } bytes word i
    let scaled ←
      if gamgee128.params.SAMPLE2_DRAW_BITS = 32#usize
      then
        do
        let i2 ← Array.index_usize word1 0#usize
        let i3 ← Array.index_usize word1 1#usize
        let i4 ← Array.index_usize word1 2#usize
        let i5 ← Array.index_usize word1 3#usize
        let i6 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i2, i3, i4, i5 ]))
        let buff ← lift (UScalar.cast .U64 i6)
        let i7 ← gamgee128.params.N - i
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← buff * i8
        i9 >>> 32#i32
      else
        do
        let i2 ← gamgee128.params.N - i
        let i3 ← lift (UScalar.cast .U32 i2)
        gamgee128.vector.scale_wide word1 i3
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i2 + scaled
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← Array.update support i i4
    ok (cont (iter1, a, word1))
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop]
def gamgee128.vector.support2_from_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (support : Array Std.U32 66#usize) (word : Array Std.U8 16#usize) :
  Result ((Array Std.U32 66#usize) × (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, support1, word1) =>
      gamgee128.vector.support2_from_bytes_loop0.body bytes iter1 support1
      word1)
    (iter, support, word)
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop body 3:
    Source: 'src/gamgee128/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop_body]
def gamgee128.vector.support2_from_bytes_loop1_loop0.body
  (support : Array Std.U32 66#usize) (iu : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i ← Array.index_usize support j
    let i1 ← Array.index_usize support iu
    let i2 ← gamgee128.vector.is_equal i i1
    let found1 ← lift (found ||| i2)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop 3:
    Source: 'src/gamgee128/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop]
def gamgee128.vector.support2_from_bytes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 66#usize)
  (iu : Std.Usize) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee128.vector.support2_from_bytes_loop1_loop0.body support iu iter1
      found1)
    (iter, found)
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop body 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop_body]
def gamgee128.vector.support2_from_bytes_loop1.body
  (weight : Std.Usize) (support : Array Std.U32 66#usize) (i : Std.I32) :
  Result (ControlFlow ((Array Std.U32 66#usize) × Std.I32) (Array Std.U32
    66#usize))
  := do
  let i1 ← i - 1#i32
  if i > 0#i32
  then
    let iu ← lift (IScalar.hcast .Usize i1)
    let i2 ← iu + 1#usize
    let found ←
      gamgee128.vector.support2_from_bytes_loop1_loop0
        { start := i2, «end» := weight } support iu 0#u32
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 found)
    let mask ← ct.barrier core.marker.CopyU32 i3
    let i4 ← lift (UScalar.cast .U32 iu)
    let i5 ← lift (mask &&& i4)
    let i6 ← lift (~~~ mask)
    let i7 ← Array.index_usize support iu
    let i8 ← lift (i6 &&& i7)
    let i9 ← lift (i5 ^^^ i8)
    let a ← Array.update support iu i9
    ok (cont (a, i1))
  else ok (done support)
/-- [gamgee::gamgee128::vector::support2_from_bytes]: loop 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop]
def gamgee128.vector.support2_from_bytes_loop1
  (weight : Std.Usize) (support : Array Std.U32 66#usize) (i : Std.I32) :
  Result (Array Std.U32 66#usize)
  := do
  loop
    (fun (support1, i1) => gamgee128.vector.support2_from_bytes_loop1.body
      weight support1 i1)
    (support, i)
/-- [gamgee::gamgee128::vector::support2_from_bytes]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 103:0-137:1 -/
def gamgee128.vector.support2_from_bytes
  (bytes : Slice Std.U8) (weight : Std.Usize) :
  Result (Array Std.U32 66#usize)
  := do
  let support := Array.repeat 66#usize 0#u32
  let word := Array.repeat 16#usize 0#u8
  let (support1, word1) ←
    gamgee128.vector.support2_from_bytes_loop0
      { start := 0#usize, «end» := weight } bytes support word
  let _ ← ct.zeroize_u8 word1
  let i ← lift (UScalar.hcast .I32 weight)
  let i1 ← i - 1#i32
  gamgee128.vector.support2_from_bytes_loop1 weight support1 i1
/-- [gamgee::gamgee128::params::VEC_N_WORDS]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 28:0-28:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.VEC_N_WORDS : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee128.params.N 64#usize
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop body 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.vector.write_support_to_vector_loop0.body
  (support : Array Std.U32 66#usize) (iter : core.ops.range.Range Std.Usize)
  (index_tab : Array Std.U32 66#usize) (bit_tab : Array Std.U64 66#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    66#usize) × (Array Std.U64 66#usize)) ((Array Std.U32 66#usize) × (Array
    Std.U64 66#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index_tab, bit_tab))
  | some i =>
    let i1 ← Array.index_usize support i
    let i2 ← i1 >>> 6#i32
    let a ← Array.update index_tab i i2
    let pos ← lift (i1 &&& 63#u32)
    let i3 ← 1#u64 <<< pos
    let a1 ← Array.update bit_tab i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop]
def gamgee128.vector.write_support_to_vector_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 66#usize)
  (index_tab : Array Std.U32 66#usize) (bit_tab : Array Std.U64 66#usize) :
  Result ((Array Std.U32 66#usize) × (Array Std.U64 66#usize))
  := do
  loop
    (fun (iter1, index_tab1, bit_tab1) =>
      gamgee128.vector.write_support_to_vector_loop0.body support iter1
      index_tab1 bit_tab1)
    (iter, index_tab, bit_tab)
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop body 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop_body]
def gamgee128.vector.write_support_to_vector_loop1_loop0.body
  (index_tab : Array Std.U32 66#usize) (bit_tab : Array Std.U64 66#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (val : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some j =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize index_tab j
    let tmp ← lift (core.num.U32.wrapping_sub i1 i2)
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 tmp)
    let i4 ← lift (tmp ||| i3)
    let i5 ← i4 >>> 31#i32
    let val1 ← lift (1#u32 ^^^ i5)
    let i6 ← lift (UScalar.cast .U64 val1)
    let i7 ← lift (core.num.U64.wrapping_sub 0#u64 i6)
    let mask ← ct.barrier core.marker.CopyU64 i7
    let i8 ← Array.index_usize bit_tab j
    let i9 ← lift (i8 &&& mask)
    let val2 ← lift (val ||| i9)
    ok (cont (iter1, val2))
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop 2:
    Source: 'src/gamgee128/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop]
def gamgee128.vector.write_support_to_vector_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (index_tab : Array Std.U32 66#usize)
  (bit_tab : Array Std.U64 66#usize) (i : Std.Usize) (val : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, val1) =>
      gamgee128.vector.write_support_to_vector_loop1_loop0.body index_tab
      bit_tab i iter1 val1)
    (iter, val)
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop body 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.vector.write_support_to_vector_loop1.body
  (weight : Std.Usize) (index_tab : Array Std.U32 66#usize)
  (bit_tab : Array Std.U64 66#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U64 386#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    386#usize)) (Array Std.U64 386#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let val ←
      gamgee128.vector.write_support_to_vector_loop1_loop0
        { start := 0#usize, «end» := weight } index_tab bit_tab i 0#u64
    let i1 ← Array.index_usize v i
    let i2 ← lift (i1 ||| val)
    let a ← Array.update v i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::vector::write_support_to_vector]: loop 1:
    Source: 'src/gamgee128/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop]
def gamgee128.vector.write_support_to_vector_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.Usize)
  (v : Array Std.U64 386#usize) (index_tab : Array Std.U32 66#usize)
  (bit_tab : Array Std.U64 66#usize) :
  Result (Array Std.U64 386#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee128.vector.write_support_to_vector_loop1.body
      weight index_tab bit_tab iter1 v1)
    (iter, v)
/-- [gamgee::gamgee128::vector::write_support_to_vector]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 141:0-165:1
    Visibility: public -/
def gamgee128.vector.write_support_to_vector
  (support : Array Std.U32 66#usize) (weight : Std.Usize) :
  Result (Array Std.U64 386#usize)
  := do
  let v := Array.repeat 386#usize 0#u64
  let index_tab := Array.repeat 66#usize 0#u32
  let bit_tab := Array.repeat 66#usize 0#u64
  let (index_tab1, bit_tab1) ←
    gamgee128.vector.write_support_to_vector_loop0
      { start := 0#usize, «end» := weight } support index_tab bit_tab
  let i ← gamgee128.params.VEC_N_WORDS
  let v1 ←
    gamgee128.vector.write_support_to_vector_loop1
      { start := 0#usize, «end» := i } weight v index_tab1 bit_tab1
  let _ ← ct.zeroize_u32 index_tab1
  let _ ← ct.zeroize_u64 bit_tab1
  ok v1
/-- [gamgee::gamgee128::vector::sample_support1]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 168:0-170:1
    Visibility: public -/
def gamgee128.vector.sample_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 66#usize) × Clause0_Xof)
  := do
  gamgee128.vector.generate_random_support1 hashHasherInst xof weight
/-- [gamgee::gamgee128::vector::sample_support2]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 173:0-179:1
    Visibility: public -/
def gamgee128.vector.sample_support2
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 66#usize) × Clause0_Xof)
  := do
  let bytes := Array.repeat 1056#usize 0#u8
  let i ← gamgee128.vector.DRAW_BYTES
  let i1 ← i * weight
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := i1 }
  let (xof1, s1) ← hashHasherInst.read xof s
  let bytes1 := index_mut_back s1
  let s2 ← lift (Array.to_slice bytes1)
  let support ← gamgee128.vector.support2_from_bytes s2 weight
  let _ ← ct.zeroize_u8 bytes1
  ok (support, xof1)
/-- [gamgee::gamgee128::vector::compare]: loop body 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.vector.compare_loop.body
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L)
  (iter : core.ops.range.Range Std.Usize) (r : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (UScalar.cast .U16 i3)
    let r1 ← lift (r ||| i4)
    ok (cont (iter1, r1))
/-- [gamgee::gamgee128::vector::compare]: loop 0:
    Source: 'src/gamgee128/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop]
def gamgee128.vector.compare_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 L)
  (b : Array Std.U8 L) (r : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, r1) => gamgee128.vector.compare_loop.body a b iter1 r1)
    (iter, r)
/-- [gamgee::gamgee128::vector::compare]:
    Source: 'src/gamgee128/../generic/vector.rs', lines 183:0-189:1
    Visibility: public -/
def gamgee128.vector.compare
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L) :
  Result Std.U8
  := do
  let r ←
    gamgee128.vector.compare_loop { start := 0#usize, «end» := L } a b
      256#u16
  let i ← lift (core.num.U16.wrapping_sub r 1#u16)
  let i1 ← i >>> 8#i32
  ok (UScalar.cast .U8 i1)
/-- [gamgee::gamgee128::dense::parity]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 25:0-34:1 -/
def gamgee128.dense.parity (x : Std.U64) : Result Std.U64 := do
  let i ← x >>> 32#i32
  let p ← lift (x ^^^ i)
  let i1 ← p >>> 16#i32
  let p1 ← lift (p ^^^ i1)
  let i2 ← p1 >>> 8#i32
  let p2 ← lift (p1 ^^^ i2)
  let i3 ← p2 >>> 4#i32
  let p3 ← lift (p2 ^^^ i3)
  let i4 ← p3 >>> 2#i32
  let p4 ← lift (p3 ^^^ i4)
  let i5 ← p4 >>> 1#i32
  let p5 ← lift (p4 ^^^ i5)
  ok (p5 &&& 1#u64)
/-- [gamgee::gamgee128::dense::parity_and]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.parity_and_loop.body
  (a : Array Std.U64 386#usize) (b : Array Std.U64 386#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some w =>
    let i ← Array.index_usize a w
    let i1 ← Array.index_usize b w
    let i2 ← lift (i &&& i1)
    let acc1 ← lift (acc ^^^ i2)
    ok (cont (iter1, acc1))
/-- [gamgee::gamgee128::dense::parity_and]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.parity_and_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 386#usize)
  (b : Array Std.U64 386#usize) (acc : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, acc1) => gamgee128.dense.parity_and_loop.body a b iter1 acc1)
    (iter, acc)
/-- [gamgee::gamgee128::dense::parity_and]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 38:0-44:1
    Visibility: public -/
def gamgee128.dense.parity_and
  (a : Array Std.U64 386#usize) (b : Array Std.U64 386#usize) :
  Result Std.U64
  := do
  let i ← gamgee128.params.VEC_N_WORDS
  let acc ←
    gamgee128.dense.parity_and_loop { start := 0#usize, «end» := i } a b
      0#u64
  gamgee128.dense.parity acc
/-- [gamgee::gamgee128::dense::xor_into]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop_body]
def gamgee128.dense.xor_into_loop.body
  (v : Array Std.U64 386#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U64 386#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    386#usize)) (Array Std.U64 386#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some w =>
    let i ← Array.index_usize v w
    let i1 ← Array.index_usize o w
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update o w i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::dense::xor_into]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop]
def gamgee128.dense.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U64 386#usize)
  (v : Array Std.U64 386#usize) :
  Result (Array Std.U64 386#usize)
  := do
  loop
    (fun (iter1, o1) => gamgee128.dense.xor_into_loop.body v iter1 o1)
    (iter, o)
/-- [gamgee::gamgee128::dense::xor_into]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 47:0-51:1 -/
def gamgee128.dense.xor_into
  (o : Array Std.U64 386#usize) (v : Array Std.U64 386#usize) :
  Result (Array Std.U64 386#usize)
  := do
  let i ← gamgee128.params.VEC_N_WORDS
  gamgee128.dense.xor_into_loop { start := 0#usize, «end» := i } o v
/-- [gamgee::gamgee128::dense::dense_rows]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.dense_rows_loop.body
  {R : Std.Usize} (supports : Array (Array Std.U32 66#usize) R)
  (weight : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Array (Array Std.U64 386#usize) R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) R)) (Array (Array Std.U64 386#usize) R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let a ← Array.index_usize supports i
    let a1 ← gamgee128.vector.write_support_to_vector a weight
    let a2 ← Array.update rows i a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::dense::dense_rows]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.dense_rows_loop
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (supports : Array (Array Std.U32 66#usize) R) (weight : Std.Usize)
  (rows : Array (Array Std.U64 386#usize) R) :
  Result (Array (Array Std.U64 386#usize) R)
  := do
  loop
    (fun (iter1, rows1) => gamgee128.dense.dense_rows_loop.body supports weight
      iter1 rows1)
    (iter, rows)
/-- [gamgee::gamgee128::dense::dense_rows]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 55:0-61:1
    Visibility: public -/
def gamgee128.dense.dense_rows
  {R : Std.Usize} (supports : Array (Array Std.U32 66#usize) R)
  (weight : Std.Usize) :
  Result (Array (Array Std.U64 386#usize) R)
  := do
  let a := Array.repeat 386#usize 0#u64
  let rows ←
    heap.filled R (core.clone.CloneArray 386#usize core.clone.CloneU64) a
  gamgee128.dense.dense_rows_loop { start := 0#usize, «end» := R } supports
    weight rows
/-- [gamgee::util::load_le_at]: loop body 0:
    Source: 'src/util.rs', lines 5:4-7:5
    Visibility: public -/
@[rust_loop_body]
def util.load_le_at_loop0.body
  {W : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 W))
    (Array Std.U64 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i => let a ← Array.update words i 0#u64
              ok (cont (iter1, a))
/-- [gamgee::util::load_le_at]: loop 0:
    Source: 'src/util.rs', lines 5:4-7:5
    Visibility: public -/
@[rust_loop]
def util.load_le_at_loop0
  {W : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 W) :
  Result (Array Std.U64 W)
  := do
  loop
    (fun (iter1, words1) => util.load_le_at_loop0.body iter1 words1)
    (iter, words)
/-- [gamgee::util::load_le_at]: loop body 1:
    Source: 'src/util.rs', lines 8:4-10:5
    Visibility: public -/
@[rust_loop_body]
def util.load_le_at_loop1.body
  {W : Std.Usize} {L : Std.Usize} (bytes : Array Std.U8 L) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 W))
    (Array Std.U64 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Array.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i % 8#usize
    let i5 ← 8#usize * i4
    let i6 ← i3 <<< i5
    let i7 ← i / 8#usize
    let i8 ← Array.index_usize words i7
    let i9 ← lift (i8 ||| i6)
    let a ← Array.update words i7 i9
    ok (cont (iter1, a))
/-- [gamgee::util::load_le_at]: loop 1:
    Source: 'src/util.rs', lines 8:4-10:5
    Visibility: public -/
@[rust_loop]
def util.load_le_at_loop1
  {W : Std.Usize} {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 W) (bytes : Array Std.U8 L) («at» : Std.Usize) :
  Result (Array Std.U64 W)
  := do
  loop
    (fun (iter1, words1) => util.load_le_at_loop1.body bytes «at» iter1
      words1)
    (iter, words)
/-- [gamgee::util::load_le_at]:
    Source: 'src/util.rs', lines 4:0-11:1
    Visibility: public -/
def util.load_le_at
  {W : Std.Usize} {L : Std.Usize} (words : Array Std.U64 W)
  (bytes : Array Std.U8 L) («at» : Std.Usize) :
  Result (Array Std.U64 W)
  := do
  let words1 ← util.load_le_at_loop0 { start := 0#usize, «end» := W } words
  let i ← 8#usize * W
  util.load_le_at_loop1 { start := 0#usize, «end» := i } words1 bytes «at»
/-- [gamgee::gamgee128::gamgee::ROW_DOMAIN]
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 18:0-18:32
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.gamgee.ROW_DOMAIN : Std.U8 := 4#u8
/-- [gamgee::gamgee128::gamgee::expand_row_bytes]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 27:0-33:1
    Visibility: public -/
def gamgee128.gamgee.expand_row_bytes
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U8 3088#usize) :
  Result (Array Std.U8 3088#usize)
  := do
  let i1 ← lift (UScalar.cast .U32 i)
  let index ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice seed_ek)
  let s1 ← lift (Array.to_slice index)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee128.gamgee.ROW_DOMAIN ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let xof ← hashHasherInst.shake256 s3
  let _ ← ct.zeroize_u8 index
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← hashHasherInst.read xof s4
  ok (to_slice_mut_back s5)
/-- [gamgee::gamgee128::dense::key_row]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.key_row_loop0.body
  (x_i : Array Std.U64 386#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 386#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    386#usize)) (Array Std.U64 386#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize x_i w
    let a ← Array.update out w i
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::dense::key_row]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.key_row_loop0
  (iter : core.ops.range.Range Std.Usize) (x_i : Array Std.U64 386#usize)
  (out : Array Std.U64 386#usize) :
  Result (Array Std.U64 386#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee128.dense.key_row_loop0.body x_i iter1 out1)
    (iter, out)
/-- [gamgee::gamgee128::dense::key_row]: loop body 1:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.key_row_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (y_i : Array Std.U32 66#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 386#usize)
  (bytes : Array Std.U8 3088#usize) (row : Array Std.U64 386#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    386#usize) × (Array Std.U8 3088#usize) × (Array Std.U64 386#usize))
    ((Array Std.U64 386#usize) × (Array Std.U8 3088#usize) × (Array Std.U64
    386#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bytes, row))
  | some t =>
    let i ← Array.index_usize y_i t
    let i1 ← lift (UScalar.cast .Usize i)
    let bytes1 ←
      gamgee128.gamgee.expand_row_bytes hashHasherInst seed_ek i1 bytes
    let row1 ← util.load_le_at row bytes1 0#usize
    let out1 ← gamgee128.dense.xor_into out row1
    ok (cont (iter1, out1, bytes1, row1))
/-- [gamgee::gamgee128::dense::key_row]: loop 1:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.key_row_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) (y_i : Array Std.U32 66#usize)
  (out : Array Std.U64 386#usize) (bytes : Array Std.U8 3088#usize)
  (row : Array Std.U64 386#usize) :
  Result ((Array Std.U64 386#usize) × (Array Std.U8 3088#usize) × (Array
    Std.U64 386#usize))
  := do
  loop
    (fun (iter1, out1, bytes1, row1) => gamgee128.dense.key_row_loop1.body
      hashHasherInst seed_ek y_i iter1 out1 bytes1 row1)
    (iter, out, bytes, row)
/-- [gamgee::gamgee128::dense::key_row]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 67:0-80:1
    Visibility: public -/
def gamgee128.dense.key_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x_i : Array Std.U64 386#usize) (y_i : Array Std.U32 66#usize)
  (out : Array Std.U64 386#usize) :
  Result (Array Std.U64 386#usize)
  := do
  let bytes := Array.repeat 3088#usize 0#u8
  let row := Array.repeat 386#usize 0#u64
  let i ← gamgee128.params.VEC_N_WORDS
  let out1 ←
    gamgee128.dense.key_row_loop0 { start := 0#usize, «end» := i } x_i out
  let (out2, bytes1, row1) ←
    gamgee128.dense.key_row_loop1 hashHasherInst
      { start := 0#usize, «end» := gamgee128.params.OMEGA } seed_ek y_i out1
      bytes row
  let _ ← ct.zeroize_u8 bytes1
  let _ ← ct.zeroize_u64 row1
  ok out2
/-- [gamgee::gamgee128::params::A]
    Source: 'src/gamgee128/params.rs', lines 14:0-14:24
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.params.A : Std.Usize := 86#usize
/-- [gamgee::gamgee128::dense::key_rows]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.key_rows_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 386#usize) 86#usize)
  (y : Array (Array Std.U32 66#usize) 86#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 386#usize) 86#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 86#usize)) (Array (Array Std.U64 386#usize) 86#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let a ← Array.index_usize x i
    let a1 ← Array.index_usize y i
    let (a2, index_mut_back) ← Array.index_mut_usize s i
    let a3 ← gamgee128.dense.key_row hashHasherInst seed_ek a a1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee128::dense::key_rows]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.key_rows_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 386#usize) 86#usize)
  (y : Array (Array Std.U32 66#usize) 86#usize)
  (s : Array (Array Std.U64 386#usize) 86#usize) :
  Result (Array (Array Std.U64 386#usize) 86#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee128.dense.key_rows_loop.body hashHasherInst
      seed_ek x y iter1 s1)
    (iter, s)
/-- [gamgee::gamgee128::dense::key_rows]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 83:0-89:1
    Visibility: public -/
def gamgee128.dense.key_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 386#usize) 86#usize)
  (y : Array (Array Std.U32 66#usize) 86#usize) :
  Result (Array (Array Std.U64 386#usize) 86#usize)
  := do
  let a := Array.repeat 386#usize 0#u64
  let s ←
    heap.filled 86#usize (core.clone.CloneArray 386#usize core.clone.CloneU64)
      a
  gamgee128.dense.key_rows_loop hashHasherInst
    { start := 0#usize, «end» := gamgee128.params.A } seed_ek x y s
/-- [gamgee::gamgee128::params::C]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 8:0-8:36
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.C : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee128.params.N2 gamgee128.params.A
/-- [gamgee::gamgee128::params::B]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 10:0-10:28
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.B : Result Std.Usize := do
  let i ← gamgee128.params.C
  gamgee128.params.N1 * i
/-- [gamgee::gamgee128::gamgee::expand_row]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 36:0-40:1
    Visibility: public -/
def gamgee128.gamgee.expand_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U64 386#usize) :
  Result (Array Std.U64 386#usize)
  := do
  let bytes := Array.repeat 3088#usize 0#u8
  let bytes1 ←
    gamgee128.gamgee.expand_row_bytes hashHasherInst seed_ek i bytes
  util.load_le_at out bytes1 0#usize
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop body 1:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.ciphertext_rows_loop0_loop0.body
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (row : Array Std.U64 386#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 90#usize)) (Array (Array Std.U64 386#usize) 90#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let a ← Array.index_usize r2 j
    let i ← gamgee128.dense.parity_and a row
    let i1 ← l % 64#usize
    let i2 ← i <<< i1
    let i3 ← l / 64#usize
    let a1 ← Array.index_usize u j
    let i4 ← Array.index_usize a1 i3
    let i5 ← lift (i4 ||| i2)
    let (a2, index_mut_back) ← Array.index_mut_usize u j
    let a3 ← Array.update a2 i3 i5
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop 1:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.ciphertext_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize)
  (row : Array Std.U64 386#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 386#usize) 90#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee128.dense.ciphertext_rows_loop0_loop0.body r2 row
      l iter1 u1)
    (iter, u)
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.ciphertext_rows_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 386#usize) 90#usize)
  (row : Array Std.U64 386#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 90#usize) × (Array Std.U64 386#usize)) (Array (Array
    Std.U64 386#usize) 90#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some l =>
    let row1 ← gamgee128.gamgee.expand_row hashHasherInst seed_ek l row
    let i ← gamgee128.params.B
    let u1 ←
      gamgee128.dense.ciphertext_rows_loop0_loop0
        { start := 0#usize, «end» := i } r2 u row1 l
    ok (cont (iter1, u1, row1))
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.ciphertext_rows_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize)
  (row : Array Std.U64 386#usize) :
  Result (Array (Array Std.U64 386#usize) 90#usize)
  := do
  loop
    (fun (iter1, u1, row1) => gamgee128.dense.ciphertext_rows_loop0.body
      hashHasherInst seed_ek r2 iter1 u1 row1)
    (iter, u, row)
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop body 2:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.ciphertext_rows_loop1.body
  (r1 : Array (Array Std.U64 386#usize) 90#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 90#usize)) (Array (Array Std.U64 386#usize) 90#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let a1 ← Array.index_usize r1 j
    let a2 ← gamgee128.dense.xor_into a a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))
/-- [gamgee::gamgee128::dense::ciphertext_rows]: loop 2:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.ciphertext_rows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r1 : Array (Array Std.U64 386#usize) 90#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) :
  Result (Array (Array Std.U64 386#usize) 90#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee128.dense.ciphertext_rows_loop1.body r1 iter1 u1)
    (iter, u)
/-- [gamgee::gamgee128::dense::ciphertext_rows]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 92:0-105:1
    Visibility: public -/
def gamgee128.dense.ciphertext_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r1 : Array (Array Std.U64 386#usize) 90#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize) :
  Result (Array (Array Std.U64 386#usize) 90#usize)
  := do
  let a := Array.repeat 386#usize 0#u64
  let u ←
    heap.filled 90#usize (core.clone.CloneArray 386#usize core.clone.CloneU64)
      a
  let row := Array.repeat 386#usize 0#u64
  let u1 ←
    gamgee128.dense.ciphertext_rows_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee128.params.N } seed_ek r2 u row
  let i ← gamgee128.params.B
  gamgee128.dense.ciphertext_rows_loop1 { start := 0#usize, «end» := i } r1
    u1
/-- [gamgee::gamgee128::params::N1N2]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 6:0-6:32
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.N1N2 : Result Std.Usize :=
  gamgee128.params.N1 * gamgee128.params.N2
/-- [gamgee::gamgee128::gamgee::cell]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 44:0-48:1
    Visibility: public -/
def gamgee128.gamgee.cell
  (p : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let k ← p / gamgee128.params.N2
  let t ← p % gamgee128.params.N2
  let i ← t % gamgee128.params.A
  let i1 ← gamgee128.params.C
  let i2 ← k * i1
  let i3 ← t / gamgee128.params.A
  let i4 ← i2 + i3
  ok (i, i4)
/-- [gamgee::gamgee128::dense::masked_codeword]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.masked_codeword_loop.body
  (s : Array (Array Std.U64 386#usize) 86#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    120#usize)) (Array Std.U64 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let (i, j) ← gamgee128.gamgee.cell p
    let a ← Array.index_usize s i
    let a1 ← Array.index_usize r2 j
    let i1 ← gamgee128.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize v i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update v i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::dense::masked_codeword]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.masked_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 386#usize) 86#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize) (v : Array Std.U64 120#usize)
  :
  Result (Array Std.U64 120#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee128.dense.masked_codeword_loop.body s r2 iter1
      v1)
    (iter, v)
/-- [gamgee::gamgee128::dense::masked_codeword]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 108:0-115:1
    Visibility: public -/
def gamgee128.dense.masked_codeword
  (s : Array (Array Std.U64 386#usize) 86#usize)
  (r2 : Array (Array Std.U64 386#usize) 90#usize)
  (cw : Array Std.U64 120#usize) :
  Result (Array Std.U64 120#usize)
  := do
  let i ← gamgee128.params.N1N2
  gamgee128.dense.masked_codeword_loop { start := 0#usize, «end» := i } s r2
    cw
/-- [gamgee::gamgee128::dense::noisy_codeword]: loop body 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.dense.noisy_codeword_loop.body
  (y : Array (Array Std.U64 386#usize) 86#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize)
  (iter : core.ops.range.Range Std.Usize) (noisy : Array Std.U64 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    120#usize)) (Array Std.U64 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done noisy)
  | some p =>
    let (i, j) ← gamgee128.gamgee.cell p
    let a ← Array.index_usize y i
    let a1 ← Array.index_usize u j
    let i1 ← gamgee128.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize noisy i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update noisy i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::dense::noisy_codeword]: loop 0:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop]
def gamgee128.dense.noisy_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 386#usize) 86#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize)
  (noisy : Array Std.U64 120#usize) :
  Result (Array Std.U64 120#usize)
  := do
  loop
    (fun (iter1, noisy1) => gamgee128.dense.noisy_codeword_loop.body y u iter1
      noisy1)
    (iter, noisy)
/-- [gamgee::gamgee128::dense::noisy_codeword]:
    Source: 'src/gamgee128/../scheme/dense.rs', lines 118:0-125:1
    Visibility: public -/
def gamgee128.dense.noisy_codeword
  (y : Array (Array Std.U64 386#usize) 86#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) (v : Array Std.U64 120#usize)
  :
  Result (Array Std.U64 120#usize)
  := do
  let i ← gamgee128.params.N1N2
  gamgee128.dense.noisy_codeword_loop { start := 0#usize, «end» := i } y u v
/-- [gamgee::gamgee128::gamgee::THETA_DOMAIN]
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 20:0-20:34
    Visibility: public -/
@[global_simps, irreducible] def gamgee128.gamgee.THETA_DOMAIN : Std.U8 := 6#u8
/-- [gamgee::gamgee128::params::VEC_N1N2_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 26:0-26:51
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.VEC_N1N2_BYTES : Result Std.Usize := do
  let i ← gamgee128.params.N1N2
  core.num.Usize.div_ceil i 8#usize
/-- [gamgee::gamgee128::params::VEC_N_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 24:0-24:45
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.VEC_N_BYTES : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee128.params.N 8#usize
/-- [gamgee::gamgee128::gamgee::sample_key_secrets]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.sample_key_secrets_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 66#usize) 86#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 66#usize) 86#usize)) (Clause0_Xof × (Array (Array
    Std.U32 66#usize) 86#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xof, y))
  | some i =>
    let (a, xof1) ←
      gamgee128.vector.sample_support1 hashHasherInst xof
        gamgee128.params.OMEGA
    let a1 ← Array.update y i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee128::gamgee::sample_key_secrets]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.sample_key_secrets_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 66#usize) 86#usize) :
  Result (Clause0_Xof × (Array (Array Std.U32 66#usize) 86#usize))
  := do
  loop
    (fun (iter1, xof1, y1) => gamgee128.gamgee.sample_key_secrets_loop0.body
      hashHasherInst iter1 xof1 y1)
    (iter, xof, y)
/-- [gamgee::gamgee128::gamgee::sample_key_secrets]: loop body 1:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.sample_key_secrets_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 66#usize) 86#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 66#usize) 86#usize)) (Array (Array Std.U32 66#usize)
    86#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (a, xof1) ←
      gamgee128.vector.sample_support1 hashHasherInst xof
        gamgee128.params.OMEGA
    let a1 ← Array.update x i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee128::gamgee::sample_key_secrets]: loop 1:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.sample_key_secrets_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 66#usize) 86#usize) :
  Result (Array (Array Std.U32 66#usize) 86#usize)
  := do
  loop
    (fun (iter1, xof1, x1) => gamgee128.gamgee.sample_key_secrets_loop1.body
      hashHasherInst iter1 xof1 x1)
    (iter, xof, x)
/-- [gamgee::gamgee128::gamgee::sample_key_secrets]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 59:0-71:1
    Visibility: public -/
def gamgee128.gamgee.sample_key_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_dk : Array Std.U8 32#usize) (with_x : Bool) :
  Result gamgee128.gamgee.KeySecrets
  := do
  let s ← lift (Array.to_slice seed_dk)
  let xof ← gamgee128.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 66#usize 0#u32
  let y ←
    heap.filled 86#usize (core.clone.CloneArray 66#usize core.clone.CloneU32) a
  let (xof1, y1) ←
    gamgee128.gamgee.sample_key_secrets_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee128.params.A } xof y
  let x_rows ← if with_x
                 then ok gamgee128.params.A
                 else ok 0#usize
  let a1 := Array.repeat 66#usize 0#u32
  let x ←
    heap.filled 86#usize (core.clone.CloneArray 66#usize core.clone.CloneU32)
      a1
  let x1 ←
    gamgee128.gamgee.sample_key_secrets_loop1 hashHasherInst
      { start := 0#usize, «end» := x_rows } xof1 x
  ok { y := y1, x := x1 }
/-- [gamgee::gamgee128::params::SEED_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 21:0-21:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.SEED_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee128::gamgee::sample_encrypt_secrets]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.sample_encrypt_secrets_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 66#usize) 90#usize)
  (r1 : Array (Array Std.U32 66#usize) 90#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 66#usize) 90#usize) × (Array (Array Std.U32
    66#usize) 90#usize)) ((Array (Array Std.U32 66#usize) 90#usize) × (Array
    (Array Std.U32 66#usize) 90#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r2, r1))
  | some j =>
    let (a, xof1) ←
      gamgee128.vector.sample_support2 hashHasherInst xof
        gamgee128.params.OMEGA_R
    let a1 ← Array.update r2 j a
    let (a2, xof2) ←
      gamgee128.vector.sample_support2 hashHasherInst xof1
        gamgee128.params.OMEGA_R
    let a3 ← Array.update r1 j a2
    ok (cont (iter1, xof2, a1, a3))
/-- [gamgee::gamgee128::gamgee::sample_encrypt_secrets]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.sample_encrypt_secrets_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 66#usize) 90#usize)
  (r1 : Array (Array Std.U32 66#usize) 90#usize) :
  Result ((Array (Array Std.U32 66#usize) 90#usize) × (Array (Array Std.U32
    66#usize) 90#usize))
  := do
  loop
    (fun (iter1, xof1, r21, r11) =>
      gamgee128.gamgee.sample_encrypt_secrets_loop.body hashHasherInst iter1
      xof1 r21 r11)
    (iter, xof, r2, r1)
/-- [gamgee::gamgee128::gamgee::sample_encrypt_secrets]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 77:0-92:1
    Visibility: public -/
def gamgee128.gamgee.sample_encrypt_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (theta : Array Std.U8 32#usize) :
  Result ((Array (Array Std.U32 66#usize) 90#usize) × (Array (Array Std.U32
    66#usize) 90#usize))
  := do
  let xof ←
    if gamgee128.params.THETA_BYTES = gamgee128.params.SEED_BYTES
    then
      do
      let s ← lift (Array.to_slice theta)
      gamgee128.symmetric.xof_init_dom_sep hashHasherInst s
        gamgee128.gamgee.THETA_DOMAIN
    else
      do
      let s ← lift (Array.to_slice theta)
      gamgee128.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 66#usize 0#u32
  let r2 ←
    heap.filled 90#usize (core.clone.CloneArray 66#usize core.clone.CloneU32) a
  let a1 := Array.repeat 66#usize 0#u32
  let r1 ←
    heap.filled 90#usize (core.clone.CloneArray 66#usize core.clone.CloneU32)
      a1
  let i ← gamgee128.params.B
  gamgee128.gamgee.sample_encrypt_secrets_loop hashHasherInst
    { start := 0#usize, «end» := i } xof r2 r1
/-- [gamgee::gamgee128::gamgee::key_rows_from_ek]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.key_rows_from_ek_loop.body
  (ek : Array Std.U8 265600#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 386#usize) 86#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 86#usize)) (Array (Array Std.U64 386#usize) 86#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize s i
    let i1 ← gamgee128.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee128.params.SEED_BYTES + i2
    let a1 ← util.load_le_at a ek i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::gamgee::key_rows_from_ek]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.key_rows_from_ek_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 265600#usize)
  (s : Array (Array Std.U64 386#usize) 86#usize) :
  Result (Array (Array Std.U64 386#usize) 86#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee128.gamgee.key_rows_from_ek_loop.body ek iter1
      s1)
    (iter, s)
/-- [gamgee::gamgee128::gamgee::key_rows_from_ek]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 95:0-101:1
    Visibility: public -/
def gamgee128.gamgee.key_rows_from_ek
  (ek : Array Std.U8 265600#usize) :
  Result (Array (Array Std.U64 386#usize) 86#usize)
  := do
  let a := Array.repeat 386#usize 0#u64
  let s ←
    heap.filled 86#usize (core.clone.CloneArray 386#usize core.clone.CloneU64)
      a
  gamgee128.gamgee.key_rows_from_ek_loop
    { start := 0#usize, «end» := gamgee128.params.A } ek s
/-- [gamgee::gamgee128::gamgee::parse_ciphertext]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.parse_ciphertext_loop.body
  (c : Array Std.U8 278896#usize) (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 386#usize) 90#usize)) (Array (Array Std.U64 386#usize) 90#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let i ← gamgee128.params.VEC_N_BYTES
    let i1 ← j * i
    let a1 ← util.load_le_at a c i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee128::gamgee::parse_ciphertext]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.parse_ciphertext_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 278896#usize)
  (u : Array (Array Std.U64 386#usize) 90#usize) :
  Result (Array (Array Std.U64 386#usize) 90#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee128.gamgee.parse_ciphertext_loop.body c iter1 u1)
    (iter, u)
/-- [gamgee::gamgee128::gamgee::parse_ciphertext]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 105:0-113:1
    Visibility: public -/
def gamgee128.gamgee.parse_ciphertext
  (c : Array Std.U8 278896#usize) :
  Result ((Array (Array Std.U64 386#usize) 90#usize) × (Array Std.U64
    120#usize))
  := do
  let a := Array.repeat 386#usize 0#u64
  let u ←
    heap.filled 90#usize (core.clone.CloneArray 386#usize core.clone.CloneU64)
      a
  let i ← gamgee128.params.B
  let u1 ←
    gamgee128.gamgee.parse_ciphertext_loop { start := 0#usize, «end» := i } c
      u
  let v := Array.repeat 120#usize 0#u64
  let i1 ← gamgee128.params.VEC_N_BYTES
  let i2 ← i * i1
  let v1 ← util.load_le_at v c i2
  ok (u1, v1)
/-- [gamgee::util::store_le_at]: loop body 0:
    Source: 'src/util.rs', lines 16:4-18:5
    Visibility: public -/
@[rust_loop_body]
def util.store_le_at_loop.body
  {W : Std.Usize} {L : Std.Usize} («at» : Std.Usize)
  (words : Array Std.U64 W) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8 L))
    (Array Std.U8 L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize words i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← «at» + i
    let i7 ← lift (UScalar.cast .U8 i5)
    let a ← Array.update bytes i6 i7
    ok (cont (iter1, a))
/-- [gamgee::util::store_le_at]: loop 0:
    Source: 'src/util.rs', lines 16:4-18:5
    Visibility: public -/
@[rust_loop]
def util.store_le_at_loop
  {W : Std.Usize} {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 L) («at» : Std.Usize) (words : Array Std.U64 W) :
  Result (Array Std.U8 L)
  := do
  loop
    (fun (iter1, bytes1) => util.store_le_at_loop.body «at» words iter1
      bytes1)
    (iter, bytes)
/-- [gamgee::util::store_le_at]:
    Source: 'src/util.rs', lines 15:0-19:1
    Visibility: public -/
def util.store_le_at
  {W : Std.Usize} {L : Std.Usize} (bytes : Array Std.U8 L) («at» : Std.Usize)
  (words : Array Std.U64 W) :
  Result (Array Std.U8 L)
  := do
  let i ← 8#usize * W
  util.store_le_at_loop { start := 0#usize, «end» := i } bytes «at» words
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.pke_keygen_loop0.body
  (keypair_seed : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seed_dk, seed_ek))
  | some i =>
    let i1 ← Array.index_usize keypair_seed i
    let a ← Array.update seed_dk i i1
    let i2 ← gamgee128.params.SEED_BYTES + i
    let i3 ← Array.index_usize keypair_seed i2
    let a1 ← Array.update seed_ek i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.pke_keygen_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keypair_seed : Array Std.U8 64#usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seed_dk1, seed_ek1) => gamgee128.gamgee.pke_keygen_loop0.body
      keypair_seed iter1 seed_dk1 seed_ek1)
    (iter, seed_dk, seed_ek)
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop body 1:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.pke_keygen_loop1.body
  (seed_ek : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (ek : Array Std.U8 265600#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    265600#usize)) (Array Std.U8 265600#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← Array.index_usize seed_ek i
    let a ← Array.update ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop 1:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.pke_keygen_loop1
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 265600#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 265600#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee128.gamgee.pke_keygen_loop1.body seed_ek iter1
      ek1)
    (iter, ek)
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop body 2:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.pke_keygen_loop2.body
  (s : Array (Array Std.U64 386#usize) 86#usize)
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 265600#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    265600#usize)) (Array Std.U8 265600#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← gamgee128.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee128.params.SEED_BYTES + i2
    let a ← Array.index_usize s i
    let ek1 ← util.store_le_at ek i3 a
    ok (cont (iter1, ek1))
/-- [gamgee::gamgee128::gamgee::pke_keygen]: loop 2:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.pke_keygen_loop2
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 265600#usize)
  (s : Array (Array Std.U64 386#usize) 86#usize) :
  Result (Array Std.U8 265600#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee128.gamgee.pke_keygen_loop2.body s iter1 ek1)
    (iter, ek)
/-- [gamgee::gamgee128::gamgee::pke_keygen]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 117:0-141:1
    Visibility: public -/
def gamgee128.gamgee.pke_keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_pke : Array Std.U8 32#usize)
  (ek : Array Std.U8 265600#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 265600#usize))
  := do
  let keypair_seed ← gamgee128.symmetric.hash_i hashHasherInst seed_pke
  let seed_dk := Array.repeat 32#usize 0#u8
  let seed_ek := Array.repeat 32#usize 0#u8
  let (seed_dk1, seed_ek1) ←
    gamgee128.gamgee.pke_keygen_loop0
      { start := 0#usize, «end» := gamgee128.params.SEED_BYTES } keypair_seed
      seed_dk seed_ek
  let _ ← ct.zeroize_u8 keypair_seed
  let secrets ←
    gamgee128.gamgee.sample_key_secrets hashHasherInst seed_dk1 true
  let x ← gamgee128.dense.dense_rows secrets.x gamgee128.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.x
  let s ← gamgee128.dense.key_rows hashHasherInst seed_ek1 x secrets.y
  let _ ← ct.zeroize_rows_u32 secrets.y
  let _ ← ct.zeroize_rows_u64 x
  let ek1 ←
    gamgee128.gamgee.pke_keygen_loop1
      { start := 0#usize, «end» := gamgee128.params.SEED_BYTES } ek seed_ek1
  let ek2 ←
    gamgee128.gamgee.pke_keygen_loop2
      { start := 0#usize, «end» := gamgee128.params.A } ek1 s
  ok (seed_dk1, ek2)
/-- [gamgee::gamgee128::gamgee::pke_encrypt_rows]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.pke_encrypt_rows_loop.body
  (ek : Array Std.U8 265600#usize) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seed_ek)
  | some i =>
    let i1 ← Array.index_usize ek i
    let a ← Array.update seed_ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::gamgee::pke_encrypt_rows]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.pke_encrypt_rows_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 265600#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, seed_ek1) => gamgee128.gamgee.pke_encrypt_rows_loop.body ek
      iter1 seed_ek1)
    (iter, seed_ek)
/-- [gamgee::gamgee128::gamgee::pke_encrypt_rows]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 150:0-168:1
    Visibility: public -/
def gamgee128.gamgee.pke_encrypt_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 265600#usize) (m : Array Std.U8 16#usize)
  (theta : Array Std.U8 32#usize) :
  Result gamgee128.gamgee.Encryption
  := do
  let seed_ek := Array.repeat 32#usize 0#u8
  let seed_ek1 ←
    gamgee128.gamgee.pke_encrypt_rows_loop
      { start := 0#usize, «end» := gamgee128.params.SEED_BYTES } ek seed_ek
  let s ← gamgee128.gamgee.key_rows_from_ek ek
  let (r2_supports, r1_supports) ←
    gamgee128.gamgee.sample_encrypt_secrets hashHasherInst theta
  let r2 ← gamgee128.dense.dense_rows r2_supports gamgee128.params.OMEGA_R
  let r1 ← gamgee128.dense.dense_rows r1_supports gamgee128.params.OMEGA_R
  let _ ← ct.zeroize_rows_u32 r2_supports
  let _ ← ct.zeroize_rows_u32 r1_supports
  let u ← gamgee128.dense.ciphertext_rows hashHasherInst seed_ek1 r1 r2
  let cw ← gamgee128.code.encode m
  let v ← gamgee128.dense.masked_codeword s r2 cw
  let _ ← ct.zeroize_rows_u64 r2
  let _ ← ct.zeroize_rows_u64 r1
  let _ ← ct.zeroize_u64 cw
  ok { u, v }
/-- [gamgee::gamgee128::gamgee::pke_encrypt]: loop body 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.gamgee.pke_encrypt_loop.body
  (e : gamgee128.gamgee.Encryption) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 278896#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    278896#usize)) ((Array Std.U8 278896#usize) ×
    gamgee128.gamgee.Encryption))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, e))
  | some j =>
    let i ← gamgee128.params.VEC_N_BYTES
    let i1 ← j * i
    let a ← Array.index_usize e.u j
    let c1 ← util.store_le_at c i1 a
    ok (cont (iter1, c1))
/-- [gamgee::gamgee128::gamgee::pke_encrypt]: loop 0:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop]
def gamgee128.gamgee.pke_encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 278896#usize)
  (e : gamgee128.gamgee.Encryption) :
  Result ((Array Std.U8 278896#usize) × gamgee128.gamgee.Encryption)
  := do
  loop
    (fun (iter1, c1) => gamgee128.gamgee.pke_encrypt_loop.body e iter1 c1)
    (iter, c)
/-- [gamgee::gamgee128::gamgee::pke_encrypt]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 172:0-185:1
    Visibility: public -/
def gamgee128.gamgee.pke_encrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 265600#usize) (m : Array Std.U8 16#usize)
  (theta : Array Std.U8 32#usize) (c : Array Std.U8 278896#usize) :
  Result (Array Std.U8 278896#usize)
  := do
  let e ← gamgee128.gamgee.pke_encrypt_rows hashHasherInst ek m theta
  let i ← gamgee128.params.B
  let (c1, e1) ←
    gamgee128.gamgee.pke_encrypt_loop { start := 0#usize, «end» := i } c e
  let i1 ← gamgee128.params.VEC_N_BYTES
  let i2 ← i * i1
  let c2 ← util.store_le_at c1 i2 e1.v
  let _ ← ct.zeroize_rows_u64 e1.u
  let _ ← ct.zeroize_u64 e1.v
  ok c2
/-- [gamgee::gamgee128::gamgee::pke_decrypt_noisy]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 188:0-196:1
    Visibility: public -/
def gamgee128.gamgee.pke_decrypt_noisy
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 278896#usize) :
  Result (Array Std.U64 120#usize)
  := do
  let secrets ← gamgee128.gamgee.sample_key_secrets hashHasherInst dk false
  let y ← gamgee128.dense.dense_rows secrets.y gamgee128.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.y
  let (u, v) ← gamgee128.gamgee.parse_ciphertext c
  let noisy ← gamgee128.dense.noisy_codeword y u v
  let _ ← ct.zeroize_rows_u64 y
  ok noisy
/-- [gamgee::gamgee128::gamgee::pke_decrypt]:
    Source: 'src/gamgee128/../scheme/gamgee.rs', lines 199:0-204:1
    Visibility: public -/
def gamgee128.gamgee.pke_decrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 278896#usize) :
  Result (Array Std.U8 16#usize)
  := do
  let noisy ← gamgee128.gamgee.pke_decrypt_noisy hashHasherInst dk c
  let m ← gamgee128.code.decode noisy
  let _ ← ct.zeroize_u64 noisy
  ok m
/-- [gamgee::gamgee128::params::SALT_BYTES]
    Source: 'src/gamgee128/params.rs', lines 22:0-22:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.SALT_BYTES : Std.Usize := 16#usize
/-- [gamgee::gamgee128::params::CIPHERTEXT_BYTES]
    Source: 'src/gamgee128/../scheme/gamgee_params_derived.rs', lines 41:0-41:82
    Visibility: public -/
@[global_simps, irreducible]
def gamgee128.params.CIPHERTEXT_BYTES : Result Std.Usize := do
  let i ← gamgee128.params.B
  let i1 ← gamgee128.params.VEC_N_BYTES
  let i2 ← i * i1
  let i3 ← gamgee128.params.VEC_N1N2_BYTES
  let i4 ← i2 + i3
  i4 + gamgee128.params.SALT_BYTES
/-- [gamgee::gamgee128::kem::SALT_AT]
    Source: 'src/gamgee128/../scheme/kem.rs', lines 15:0-15:53 -/
@[global_simps, irreducible]
def gamgee128.kem.SALT_AT : Result Std.Usize := do
  let i ← gamgee128.params.CIPHERTEXT_BYTES
  i - gamgee128.params.SALT_BYTES
/-- [gamgee::gamgee128::kem::keygen]:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 19:0-29:1
    Visibility: public -/
def gamgee128.kem.keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_kem : Array Std.U8 32#usize) :
  Result ((Array Std.U8 265600#usize) × (Array Std.U8 32#usize))
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice seed_kem)
  let i ← lift (UScalar.cast .U8 gamgee128.params.K)
  let xof ← gamgee128.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (_, s2) ← hashHasherInst.read xof s1
  let ek ← heap.zeroed 265600#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek1) ← gamgee128.gamgee.pke_keygen hashHasherInst seed_pke1 ek
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  ok (ek1, seed_kem)
/-- [gamgee::gamgee128::kem::encaps_derand]: loop body 0:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.encaps_derand_loop0.body
  (k_theta : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (theta : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta)
  | some i =>
    let i1 ← gamgee128.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta i1
    let a ← Array.update theta i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::encaps_derand]: loop 0:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.encaps_derand_loop0
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 64#usize)
  (theta : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, theta1) => gamgee128.kem.encaps_derand_loop0.body k_theta
      iter1 theta1)
    (iter, theta)
/-- [gamgee::gamgee128::kem::encaps_derand]: loop body 1:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.encaps_derand_loop1.body
  (salt : Array Std.U8 16#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 278896#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    278896#usize)) (Array Std.U8 278896#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee128.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::encaps_derand]: loop 1:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.encaps_derand_loop1
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 16#usize)
  (c : Array Std.U8 278896#usize) :
  Result (Array Std.U8 278896#usize)
  := do
  loop
    (fun (iter1, c1) => gamgee128.kem.encaps_derand_loop1.body salt iter1 c1)
    (iter, c)
/-- [gamgee::gamgee128::kem::encaps_derand]: loop body 2:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.encaps_derand_loop2.body
  (k_theta : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (k : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let i1 ← Array.index_usize k_theta i
    let a ← Array.update k i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::encaps_derand]: loop 2:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.encaps_derand_loop2
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 64#usize)
  (k : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k1) => gamgee128.kem.encaps_derand_loop2.body k_theta iter1
      k1)
    (iter, k)
/-- [gamgee::gamgee128::kem::encaps_derand]:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 33:0-57:1
    Visibility: public -/
def gamgee128.kem.encaps_derand
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 265600#usize) (m : Array Std.U8 16#usize)
  (salt : Array Std.U8 16#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 278896#usize))
  := do
  let h_ek ← gamgee128.symmetric.hash_h hashHasherInst ek
  let k_theta ← gamgee128.symmetric.hash_g hashHasherInst h_ek m salt
  let theta := Array.repeat 32#usize 0#u8
  let theta1 ←
    gamgee128.kem.encaps_derand_loop0
      { start := 0#usize, «end» := gamgee128.params.THETA_BYTES } k_theta
      theta
  let c ← heap.zeroed 278896#usize
  let c1 ← gamgee128.gamgee.pke_encrypt hashHasherInst ek m theta1 c
  let a ←
    gamgee128.kem.encaps_derand_loop1
      { start := 0#usize, «end» := gamgee128.params.SALT_BYTES } salt c1
  let k := Array.repeat 32#usize 0#u8
  let k1 ←
    gamgee128.kem.encaps_derand_loop2
      { start := 0#usize, «end» := gamgee128.params.SHARED_SECRET_BYTES }
      k_theta k
  let _ ← ct.zeroize_u8 k_theta
  let _ ← ct.zeroize_u8 theta1
  ok (k1, a)
/-- [gamgee::gamgee128::kem::decaps]: loop body 0:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.decaps_loop0.body
  (c_kem : Array Std.U8 278896#usize) (iter : core.ops.range.Range Std.Usize)
  (salt : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize)) (Array Std.U8 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done salt)
  | some i =>
    let i1 ← gamgee128.kem.SALT_AT
    let i2 ← i1 + i
    let i3 ← Array.index_usize c_kem i2
    let a ← Array.update salt i i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::decaps]: loop 0:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.decaps_loop0
  (iter : core.ops.range.Range Std.Usize) (c_kem : Array Std.U8 278896#usize)
  (salt : Array Std.U8 16#usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (iter1, salt1) => gamgee128.kem.decaps_loop0.body c_kem iter1 salt1)
    (iter, salt)
/-- [gamgee::gamgee128::kem::decaps]: loop body 1:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.decaps_loop1.body
  (k_theta_prime : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (theta_prime : Array Std.U8 32#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta_prime)
  | some i =>
    let i1 ← gamgee128.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta_prime i1
    let a ← Array.update theta_prime i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::decaps]: loop 1:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.decaps_loop1
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 64#usize) (theta_prime : Array Std.U8 32#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, theta_prime1) => gamgee128.kem.decaps_loop1.body k_theta_prime
      iter1 theta_prime1)
    (iter, theta_prime)
/-- [gamgee::gamgee128::kem::decaps]: loop body 2:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.decaps_loop2.body
  (salt : Array Std.U8 16#usize) (iter : core.ops.range.Range Std.Usize)
  (c_prime : Array Std.U8 278896#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    278896#usize)) (Array Std.U8 278896#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c_prime)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee128.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c_prime i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::decaps]: loop 2:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.decaps_loop2
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 16#usize)
  (c_prime : Array Std.U8 278896#usize) :
  Result (Array Std.U8 278896#usize)
  := do
  loop
    (fun (iter1, c_prime1) => gamgee128.kem.decaps_loop2.body salt iter1
      c_prime1)
    (iter, c_prime)
/-- [gamgee::gamgee128::kem::decaps]: loop body 3:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop_body]
def gamgee128.kem.decaps_loop3.body
  (k_theta_prime : Array Std.U8 64#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (k_prime : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k_prime)
  | some i =>
    let i1 ← Array.index_usize k_theta_prime i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Array.index_usize k_bar i
    let i4 ← lift (~~~ mask)
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (i2 ^^^ i5)
    let a ← Array.update k_prime i i6
    ok (cont (iter1, a))
/-- [gamgee::gamgee128::kem::decaps]: loop 3:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop]
def gamgee128.kem.decaps_loop3
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 64#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (k_prime : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k_prime1) => gamgee128.kem.decaps_loop3.body k_theta_prime
      k_bar mask iter1 k_prime1)
    (iter, k_prime)
/-- [gamgee::gamgee128::kem::decaps]:
    Source: 'src/gamgee128/../scheme/kem.rs', lines 62:0-108:1
    Visibility: public -/
def gamgee128.kem.decaps
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c_kem : Array Std.U8 278896#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let sigma := Array.repeat 16#usize 0#u8
  let s ← lift (Array.to_slice dk)
  let i ← lift (UScalar.cast .U8 gamgee128.params.K)
  let xof ← gamgee128.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (xof1, s2) ← hashHasherInst.read xof s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut sigma)
  let (_, s4) ← hashHasherInst.read xof1 s3
  let ek_pke ← heap.zeroed 265600#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek_pke1) ←
    gamgee128.gamgee.pke_keygen hashHasherInst seed_pke1 ek_pke
  let salt := Array.repeat 16#usize 0#u8
  let sigma1 := to_slice_mut_back1 s4
  let salt1 ←
    gamgee128.kem.decaps_loop0
      { start := 0#usize, «end» := gamgee128.params.SALT_BYTES } c_kem salt
  let m_prime ← gamgee128.gamgee.pke_decrypt hashHasherInst dk_pke c_kem
  let h_ek ← gamgee128.symmetric.hash_h hashHasherInst ek_pke1
  let k_theta_prime ←
    gamgee128.symmetric.hash_g hashHasherInst h_ek m_prime salt1
  let theta_prime := Array.repeat 32#usize 0#u8
  let theta_prime1 ←
    gamgee128.kem.decaps_loop1
      { start := 0#usize, «end» := gamgee128.params.THETA_BYTES }
      k_theta_prime theta_prime
  let c_prime ← heap.zeroed 278896#usize
  let c_prime1 ←
    gamgee128.gamgee.pke_encrypt hashHasherInst ek_pke1 m_prime theta_prime1
      c_prime
  let c_prime2 ←
    gamgee128.kem.decaps_loop2
      { start := 0#usize, «end» := gamgee128.params.SALT_BYTES } salt1
      c_prime1
  let k_bar ← gamgee128.symmetric.hash_j hashHasherInst h_ek sigma1 c_kem
  let i1 ← gamgee128.vector.compare c_kem c_prime2
  let i2 ← lift (core.num.U8.wrapping_sub i1 1#u8)
  let mask ← ct.barrier core.marker.CopyU8 i2
  let k_prime := Array.repeat 32#usize 0#u8
  let k_prime1 ←
    gamgee128.kem.decaps_loop3
      { start := 0#usize, «end» := gamgee128.params.SHARED_SECRET_BYTES }
      k_theta_prime k_bar mask k_prime
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  let _ ← ct.zeroize_u8 sigma1
  let _ ← ct.zeroize_u8 m_prime
  let _ ← ct.zeroize_u8 k_theta_prime
  let _ ← ct.zeroize_u8 theta_prime1
  let _ ← ct.zeroize_u8 k_bar
  let _ ← ct.zeroize_u8 c_prime2
  ok k_prime1
/-- [gamgee::gamgee192::params::RS_POLY_COEFS]
    Source: 'src/gamgee192/params.rs', lines 38:0-38:109
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.RS_POLY_COEFS : Array Std.U8 17#usize :=
  Array.make 17#usize [
    93#u8, 57#u8, 69#u8, 99#u8, 35#u8, 218#u8, 45#u8, 16#u8, 150#u8, 208#u8,
    126#u8, 105#u8, 25#u8, 97#u8, 39#u8, 113#u8, 1#u8
    ]
/-- [gamgee::gamgee192::params::K]
    Source: 'src/gamgee192/params.rs', lines 20:0-20:24
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.K : Std.Usize := 24#usize
/-- [gamgee::gamgee192::params::N1]
    Source: 'src/gamgee192/params.rs', lines 6:0-6:25
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.N1 : Std.Usize := 40#usize
/-- [gamgee::gamgee192::params::DELTA]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 13:0-13:38
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.DELTA : Result Std.Usize := do
  let i ← gamgee192.params.N1 - gamgee192.params.K
  i / 2#usize
/-- [gamgee::gamgee192::params::G]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 15:0-15:35
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.G : Result Std.Usize := do
  let i ← gamgee192.params.DELTA
  let i1 ← 2#usize * i
  i1 + 1#usize
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop body 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop_body]
def gamgee192.gf.gf_carryless_mul_loop0.body
  (u : Array Std.U16 4#usize) (tmp1 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp1 i1)
    let i2 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i3 ← lift (tmp2 ||| i2)
    let i4 ← i3 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i4)
    let i5 ← Array.index_usize u i
    let i6 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i7 ← lift (UScalar.cast .U16 i6)
    let i8 ← ct.barrier core.marker.CopyU16 i7
    let i9 ← lift (i5 &&& i8)
    let g1 ← lift (g ^^^ i9)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop]
def gamgee192.gf.gf_carryless_mul_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp1 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee192.gf.gf_carryless_mul_loop0.body u tmp1 iter1
      g1)
    (iter, g)
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop body 2:
    Source: 'src/gamgee192/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop_body]
def gamgee192.gf.gf_carryless_mul_loop1_loop0.body
  (u : Array Std.U16 4#usize) (tmp3 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp3 i)
    let i1 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i2 ← lift (tmp2 ||| i1)
    let i3 ← i2 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i3)
    let i4 ← Array.index_usize u j
    let i5 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← ct.barrier core.marker.CopyU16 i6
    let i8 ← lift (i4 &&& i7)
    let g1 ← lift (g ^^^ i8)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop 2:
    Source: 'src/gamgee192/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop]
def gamgee192.gf.gf_carryless_mul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp3 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee192.gf.gf_carryless_mul_loop1_loop0.body u tmp3
      iter1 g1)
    (iter, g)
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop body 1:
    Source: 'src/gamgee192/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop_body]
def gamgee192.gf.gf_carryless_mul_loop1.body
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (ControlFlow (Std.U16 × Std.U16 × Std.U16 × Std.U32) (Std.U16 ×
    Std.U16))
  := do
  if i < 8#u32
  then
    let i1 ← lift (UScalar.cast .U32 a)
    let i2 ← i1 >>> i
    let tmp3 ← lift (i2 &&& 3#u32)
    let g1 ←
      gamgee192.gf.gf_carryless_mul_loop1_loop0
        { start := 0#usize, «end» := 4#usize } u 0#u16 tmp3
    let i3 ← g1 <<< i
    let l1 ← lift (l ^^^ i3)
    let i4 ← 8#u32 - i
    let i5 ← g1 >>> i4
    let h1 ← lift (h ^^^ i5)
    let i6 ← i + 2#u32
    ok (cont (g1, l1, h1, i6))
  else ok (done (l, h))
/-- [gamgee::gamgee192::gf::gf_carryless_mul]: loop 1:
    Source: 'src/gamgee192/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop]
def gamgee192.gf.gf_carryless_mul_loop1
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (Std.U16 × Std.U16)
  := do
  loop
    (fun (g1, l1, h1, i1) => gamgee192.gf.gf_carryless_mul_loop1.body a u g1 l1
      h1 i1)
    (g, l, h, i)
/-- [gamgee::gamgee192::gf::gf_carryless_mul]:
    Source: 'src/gamgee192/../generic/gf.rs', lines 34:0-70:1 -/
def gamgee192.gf.gf_carryless_mul
  (a : Std.U8) (b : Std.U8) : Result (Array Std.U8 2#usize) := do
  let i ← lift (b &&& 127#u8)
  let u1 ← lift (UScalar.cast .U16 i)
  let u2 ← u1 <<< 1#i32
  let u3 ← lift (u2 ^^^ u1)
  let i1 ← lift (a &&& 3#u8)
  let tmp1 ← lift (UScalar.cast .U32 i1)
  let g ←
    gamgee192.gf.gf_carryless_mul_loop0
      { start := 0#usize, «end» := 4#usize }
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) 0#u16 tmp1
  let (l, h) ←
    gamgee192.gf.gf_carryless_mul_loop1 a
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) g g 0#u16 2#u32
  let i2 ← b >>> 7#i32
  let i3 ← lift (i2 &&& 1#u8)
  let i4 ← lift (UScalar.cast .U16 i3)
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i4)
  let i5 ← lift (UScalar.cast .U16 a)
  let i6 ← i5 <<< 7#i32
  let i7 ← lift (i6 &&& mask)
  let l1 ← lift (l ^^^ i7)
  let i8 ← lift (UScalar.cast .U16 a)
  let i9 ← i8 >>> 1#i32
  let i10 ← lift (i9 &&& mask)
  let h1 ← lift (h ^^^ i10)
  let i11 ← lift (UScalar.cast .U8 l1)
  let i12 ← lift (UScalar.cast .U8 h1)
  ok (Array.make 2#usize [ i11, i12 ])
/-- [gamgee::gamgee192::gf::GF_REDUCTION_TAPS]
    Source: 'src/gamgee192/../generic/gf.rs', lines 8:0-8:45 -/
@[global_simps, irreducible]
def gamgee192.gf.GF_REDUCTION_TAPS : Array Std.U8 3#usize :=
  Array.make 3#usize [ 4#u8, 3#u8, 1#u8 ]
/-- [gamgee::gamgee192::gf::GF_M]
    Source: 'src/gamgee192/../generic/gf.rs', lines 6:0-6:20 -/
@[global_simps, irreducible] def gamgee192.gf.GF_M : Std.U32 := 8#u32
/-- [gamgee::gamgee192::gf::gf_reduce]: loop body 1:
    Source: 'src/gamgee192/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop_body]
def gamgee192.gf.gf_reduce_loop0_loop0.body
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.U64 × Std.U8 × Std.Usize) Std.U16)
  := do
  if j >= 1#usize
  then
    let i ← j - 1#usize
    let z2 ← Array.index_usize gamgee192.gf.GF_REDUCTION_TAPS i
    let i1 ← z2 - z1
    let dist ← lift (UScalar.cast .U32 i1)
    let m1 ← m <<< dist
    let i2 ← lift (UScalar.cast .U64 x)
    let i3 ← lift (i2 ^^^ m1)
    let x1 ← lift (UScalar.cast .U16 i3)
    ok (cont (x1, m1, z2, i))
  else ok (done x)
/-- [gamgee::gamgee192::gf::gf_reduce]: loop 1:
    Source: 'src/gamgee192/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop]
def gamgee192.gf.gf_reduce_loop0_loop0
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (x1, m1, z11, j1) => gamgee192.gf.gf_reduce_loop0_loop0.body x1 m1 z11
      j1)
    (x, m, z1, j)
/-- [gamgee::gamgee192::gf::gf_reduce]: loop body 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop_body]
def gamgee192.gf.gf_reduce_loop0.body
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done x)
  | some _ =>
    let i ← x >>> gamgee192.gf.GF_M
    let m ← lift (UScalar.cast .U64 i)
    let i1 ← 1#u16 <<< gamgee192.gf.GF_M
    let i2 ← i1 - 1#u16
    let x1 ← lift (x &&& i2)
    let i3 ← lift (UScalar.cast .U16 m)
    let x2 ← lift (x1 ^^^ i3)
    let s ← lift (Array.to_slice gamgee192.gf.GF_REDUCTION_TAPS)
    let j := Slice.len s
    let x3 ← gamgee192.gf.gf_reduce_loop0_loop0 x2 m 0#u8 j
    ok (cont (iter1, x3))
/-- [gamgee::gamgee192::gf::gf_reduce]: loop 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop]
def gamgee192.gf.gf_reduce_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) : Result Std.U16 := do
  loop
    (fun (iter1, x1) => gamgee192.gf.gf_reduce_loop0.body iter1 x1)
    (iter, x)
/-- [gamgee::gamgee192::gf::gf_reduce]:
    Source: 'src/gamgee192/../generic/gf.rs', lines 13:0-31:1 -/
@[reducible]
def gamgee192.gf.gf_reduce (x : Std.U16) : Result Std.U16 := do
  gamgee192.gf.gf_reduce_loop0 { start := 0#i32, «end» := 2#i32 } x
/-- [gamgee::gamgee192::gf::gf_mul]:
    Source: 'src/gamgee192/../generic/gf.rs', lines 73:0-76:1 -/
def gamgee192.gf.gf_mul (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U8 a)
  let i1 ← lift (UScalar.cast .U8 b)
  let c ← gamgee192.gf.gf_carryless_mul i i1
  let i2 ← Array.index_usize c 0#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Array.index_usize c 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← i5 <<< 8#i32
  let i7 ← lift (i3 ^^^ i6)
  gamgee192.gf.gf_reduce i7
/-- [gamgee::gamgee192::reed_solomon::encode_shift]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.encode_shift_loop.body
  (gate_value : Std.U8) (generator : Array Std.U16 17#usize)
  (cdw_bytes : Array Std.U8 40#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 40#usize) × Std.Usize) (Array Std.U8
    40#usize))
  := do
  if k >= 1#usize
  then
    let i ← k - 1#usize
    let i1 ← Array.index_usize cdw_bytes i
    let i2 ← lift (UScalar.cast .U16 gate_value)
    let i3 ← Array.index_usize generator k
    let i4 ← gamgee192.gf.gf_mul i2 i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← lift (i1 ^^^ i5)
    let a ← Array.update cdw_bytes k i6
    ok (cont (a, i))
  else ok (done cdw_bytes)
/-- [gamgee::gamgee192::reed_solomon::encode_shift]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop]
def gamgee192.reed_solomon.encode_shift_loop
  (cdw_bytes : Array Std.U8 40#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 17#usize) (k : Std.Usize) :
  Result (Array Std.U8 40#usize)
  := do
  loop
    (fun (cdw_bytes1, k1) => gamgee192.reed_solomon.encode_shift_loop.body
      gate_value generator cdw_bytes1 k1)
    (cdw_bytes, k)
/-- [gamgee::gamgee192::reed_solomon::encode_shift]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 30:0-36:1 -/
def gamgee192.reed_solomon.encode_shift
  (cdw_bytes : Array Std.U8 40#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 17#usize) :
  Result (Array Std.U8 40#usize)
  := do
  let i ← gamgee192.params.N1 - gamgee192.params.K
  let k ← i - 1#usize
  gamgee192.reed_solomon.encode_shift_loop cdw_bytes gate_value generator k
/-- [gamgee::gamgee192::reed_solomon::encode]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_solomon.encode_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 17#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    17#usize)) (Array Std.U16 17#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rs_generator_polynomial)
  | some c =>
    let i ← Array.index_usize gamgee192.params.RS_POLY_COEFS c
    let i1 ← lift (UScalar.cast .U16 i)
    let a ← Array.update rs_generator_polynomial c i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::encode]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_solomon.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 17#usize) :
  Result (Array Std.U16 17#usize)
  := do
  loop
    (fun (iter1, rs_generator_polynomial1) =>
      gamgee192.reed_solomon.encode_loop0.body iter1 rs_generator_polynomial1)
    (iter, rs_generator_polynomial)
/-- [gamgee::gamgee192::reed_solomon::encode]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_solomon.encode_loop1.body
  (msg : Array Std.U8 24#usize)
  (rs_generator_polynomial : Array Std.U16 17#usize)
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 40#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    40#usize)) (Array Std.U8 40#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← gamgee192.params.K - 1#usize
    let i2 ← i1 - i
    let i3 ← Array.index_usize msg i2
    let i4 ← gamgee192.params.N1 - gamgee192.params.K
    let i5 ← i4 - 1#usize
    let i6 ← Array.index_usize cdw_bytes i5
    let gate_value ← lift (i3 ^^^ i6)
    let cdw_bytes1 ←
      gamgee192.reed_solomon.encode_shift cdw_bytes gate_value
        rs_generator_polynomial
    let i7 ← lift (UScalar.cast .U16 gate_value)
    let i8 ← Array.index_usize rs_generator_polynomial 0#usize
    let i9 ← gamgee192.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a ← Array.update cdw_bytes1 0#usize i10
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::encode]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_solomon.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 24#usize)
  (rs_generator_polynomial : Array Std.U16 17#usize)
  (cdw_bytes : Array Std.U8 40#usize) :
  Result (Array Std.U8 40#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee192.reed_solomon.encode_loop1.body msg
      rs_generator_polynomial iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee192::reed_solomon::encode]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_solomon.encode_loop2.body
  (msg : Array Std.U8 24#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw_bytes : Array Std.U8 40#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    40#usize)) (Array Std.U8 40#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← gamgee192.params.N1 - gamgee192.params.K
    let i3 ← i2 + i
    let a ← Array.update cdw_bytes i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::encode]: loop 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_solomon.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 24#usize)
  (cdw_bytes : Array Std.U8 40#usize) :
  Result (Array Std.U8 40#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee192.reed_solomon.encode_loop2.body msg
      iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee192::reed_solomon::encode]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 48:0-66:1
    Visibility: public -/
def gamgee192.reed_solomon.encode
  (msg : Array Std.U8 24#usize) : Result (Array Std.U8 40#usize) := do
  let rs_generator_polynomial := Array.repeat 17#usize 0#u16
  let i ← gamgee192.params.G
  let rs_generator_polynomial1 ←
    gamgee192.reed_solomon.encode_loop0 { start := 0#usize, «end» := i }
      rs_generator_polynomial
  let cdw_bytes := Array.repeat 40#usize 0#u8
  let cdw_bytes1 ←
    gamgee192.reed_solomon.encode_loop1
      { start := 0#usize, «end» := gamgee192.params.K } msg
      rs_generator_polynomial1 cdw_bytes
  gamgee192.reed_solomon.encode_loop2
    { start := 0#usize, «end» := gamgee192.params.K } msg cdw_bytes1
/-- [gamgee::gamgee192::reed_muller::bit0mask]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 18:0-20:1 -/
def gamgee192.reed_muller.bit0mask (x : Std.U32) : Result Std.U32 := do
  let i ← lift (x &&& 1#u32)
  ok (core.num.U32.wrapping_sub 0#u32 i)
/-- [gamgee::gamgee192::reed_muller::encode_byte]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 32:0-51:1 -/
def gamgee192.reed_muller.encode_byte
  (message : Std.U32) : Result (Array Std.U32 4#usize) := do
  let word := Array.repeat 4#usize 0#u32
  let i ← message >>> 7#i32
  let first_word ← gamgee192.reed_muller.bit0mask i
  let i1 ← gamgee192.reed_muller.bit0mask message
  let i2 ← lift (i1 &&& 1431655765#u32)
  let first_word1 ← lift (first_word ^^^ i2)
  let i3 ← message >>> 1#i32
  let i4 ← gamgee192.reed_muller.bit0mask i3
  let i5 ← lift (i4 &&& 858993459#u32)
  let first_word2 ← lift (first_word1 ^^^ i5)
  let i6 ← message >>> 2#i32
  let i7 ← gamgee192.reed_muller.bit0mask i6
  let i8 ← lift (i7 &&& 252645135#u32)
  let first_word3 ← lift (first_word2 ^^^ i8)
  let i9 ← message >>> 3#i32
  let i10 ← gamgee192.reed_muller.bit0mask i9
  let i11 ← lift (i10 &&& 4278255360#u32)
  let first_word4 ← lift (first_word3 ^^^ i11)
  let i12 ← message >>> 4#i32
  let i13 ← gamgee192.reed_muller.bit0mask i12
  let i14 ← lift (i13 &&& 4294901760#u32)
  let first_word5 ← lift (first_word4 ^^^ i14)
  let word1 ← Array.update word 0#usize first_word5
  let i15 ← message >>> 5#i32
  let i16 ← gamgee192.reed_muller.bit0mask i15
  let first_word6 ← lift (first_word5 ^^^ i16)
  let word2 ← Array.update word1 1#usize first_word6
  let i17 ← message >>> 6#i32
  let i18 ← gamgee192.reed_muller.bit0mask i17
  let first_word7 ← lift (first_word6 ^^^ i18)
  let word3 ← Array.update word2 3#usize first_word7
  let i19 ← gamgee192.reed_muller.bit0mask i15
  let first_word8 ← lift (first_word7 ^^^ i19)
  Array.update word3 2#usize first_word8
/-- [gamgee::gamgee192::reed_muller::set_u32]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 26:0-29:1 -/
def gamgee192.reed_muller.set_u32
  (cdw : Array Std.U64 240#usize) (idx : Std.Usize) (v : Std.U32) :
  Result (Array Std.U64 240#usize)
  := do
  let i ← idx % 2#usize
  let shift ← 32#usize * i
  let i1 ← idx / 2#usize
  let i2 ← Array.index_usize cdw i1
  let i3 ← 4294967295#u64 <<< shift
  let i4 ← lift (~~~ i3)
  let i5 ← lift (i2 &&& i4)
  let i6 ← lift (UScalar.cast .U64 v)
  let i7 ← i6 <<< shift
  let i8 ← lift (i5 ||| i7)
  Array.update cdw i1 i8
/-- [gamgee::gamgee192::params::N2]
    Source: 'src/gamgee192/params.rs', lines 8:0-8:26
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.N2 : Std.Usize := 384#usize
/-- [gamgee::gamgee192::reed_muller::MULTIPLICITY]
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 12:0-12:45 -/
@[global_simps, irreducible]
def gamgee192.reed_muller.MULTIPLICITY : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee192.params.N2 128#usize
/-- [gamgee::gamgee192::reed_muller::encode]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.encode_loop0_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    240#usize)) (Array Std.U64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some part =>
    let i ← pos + copy
    let i1 ← i * 4#usize
    let i2 ← i1 + part
    let i3 ← Array.index_usize word part
    let cdw1 ← gamgee192.reed_muller.set_u32 cdw i2 i3
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee192::reed_muller::encode]: loop 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.encode_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 240#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize) :
  Result (Array Std.U64 240#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee192.reed_muller.encode_loop0_loop0_loop0.body
      word pos copy iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee192::reed_muller::encode]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.encode_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    240#usize)) (Array Std.U64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some copy =>
    let cdw1 ←
      gamgee192.reed_muller.encode_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } cdw word pos copy
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee192::reed_muller::encode]: loop 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.encode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 240#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) :
  Result (Array Std.U64 240#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee192.reed_muller.encode_loop0_loop0.body word
      pos iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee192::reed_muller::encode]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.encode_loop0.body
  (msg : Array Std.U8 40#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    240#usize)) (Array Std.U64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← lift (UScalar.cast .U32 i1)
    let word ← gamgee192.reed_muller.encode_byte i2
    let i3 ← gamgee192.reed_muller.MULTIPLICITY
    let pos ← i * i3
    let cdw1 ←
      gamgee192.reed_muller.encode_loop0_loop0
        { start := 0#usize, «end» := i3 } cdw word pos
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee192::reed_muller::encode]: loop 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 40#usize)
  (cdw : Array Std.U64 240#usize) :
  Result (Array Std.U64 240#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee192.reed_muller.encode_loop0.body msg iter1
      cdw1)
    (iter, cdw)
/-- [gamgee::gamgee192::reed_muller::encode]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 109:0-121:1
    Visibility: public -/
def gamgee192.reed_muller.encode
  (msg : Array Std.U8 40#usize) : Result (Array Std.U64 240#usize) := do
  let cdw := Array.repeat 240#usize 0#u64
  gamgee192.reed_muller.encode_loop0
    { start := 0#usize, «end» := gamgee192.params.N1 } msg cdw
/-- [gamgee::gamgee192::code::encode]:
    Source: 'src/gamgee192/../generic/code.rs', lines 8:0-13:1
    Visibility: public -/
def gamgee192.code.encode
  (m : Array Std.U8 24#usize) : Result (Array Std.U64 240#usize) := do
  let rs ← gamgee192.reed_solomon.encode m
  let em ← gamgee192.reed_muller.encode rs
  let _ ← ct.zeroize_u8 rs
  ok em
/-- [gamgee::gamgee192::params::EVAL_ALPHA_POW]
    Source: 'src/gamgee192/params.rs', lines 62:0-87:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.EVAL_ALPHA_POW : Array (Array Std.U8 8#usize) 24#usize :=
  Array.make 24#usize [
    Array.make 8#usize [
      23#u8, 14#u8, 202#u8, 84#u8, 128#u8, 117#u8, 65#u8, 160#u8
      ],
    Array.make 8#usize [
      13#u8, 81#u8, 176#u8, 177#u8, 188#u8, 237#u8, 93#u8, 236#u8
      ],
    Array.make 8#usize [
      242#u8, 66#u8, 45#u8, 175#u8, 239#u8, 61#u8, 22#u8, 163#u8
      ],
    Array.make 8#usize [
      167#u8, 227#u8, 7#u8, 88#u8, 159#u8, 21#u8, 147#u8, 240#u8
      ],
    Array.make 8#usize [
      148#u8, 145#u8, 99#u8, 128#u8, 116#u8, 194#u8, 125#u8, 154#u8
      ],
    Array.make 8#usize [
      133#u8, 139#u8, 252#u8, 223#u8, 64#u8, 22#u8, 187#u8, 127#u8
      ],
    Array.make 8#usize [
      138#u8, 222#u8, 67#u8, 126#u8, 94#u8, 174#u8, 48#u8, 136#u8
      ],
    Array.make 8#usize [
      143#u8, 207#u8, 111#u8, 100#u8, 250#u8, 146#u8, 118#u8, 215#u8
      ],
    Array.make 8#usize [
      140#u8, 202#u8, 175#u8, 117#u8, 194#u8, 163#u8, 127#u8, 205#u8
      ],
    Array.make 8#usize [
      141#u8, 203#u8, 232#u8, 116#u8, 58#u8, 29#u8, 131#u8, 204#u8
      ],
    Array.make 8#usize [
      123#u8, 153#u8, 182#u8, 192#u8, 32#u8, 249#u8, 166#u8, 49#u8
      ],
    Array.make 8#usize [
      41#u8, 45#u8, 137#u8, 61#u8, 47#u8, 219#u8, 103#u8, 38#u8
      ],
    Array.make 8#usize [
      238#u8, 9#u8, 223#u8, 65#u8, 125#u8, 127#u8, 184#u8, 170#u8
      ],
    Array.make 8#usize [
      90#u8, 244#u8, 130#u8, 86#u8, 97#u8, 158#u8, 20#u8, 164#u8
      ],
    Array.make 8#usize [
      54#u8, 99#u8, 239#u8, 194#u8, 29#u8, 8#u8, 171#u8, 53#u8
      ],
    Array.make 8#usize [
      18#u8, 31#u8, 213#u8, 78#u8, 16#u8, 59#u8, 235#u8, 255#u8
      ],
    Array.make 8#usize [
      14#u8, 84#u8, 117#u8, 160#u8, 154#u8, 205#u8, 170#u8, 246#u8
      ],
    Array.make 8#usize [
      243#u8, 67#u8, 156#u8, 174#u8, 179#u8, 209#u8, 247#u8, 162#u8
      ],
    Array.make 8#usize [
      81#u8, 177#u8, 237#u8, 236#u8, 189#u8, 12#u8, 225#u8, 13#u8
      ],
    Array.make 8#usize [
      198#u8, 37#u8, 64#u8, 125#u8, 131#u8, 171#u8, 114#u8, 141#u8
      ],
    Array.make 8#usize [
      66#u8, 175#u8, 61#u8, 163#u8, 8#u8, 38#u8, 15#u8, 243#u8
      ],
    Array.make 8#usize [
      62#u8, 35#u8, 195#u8, 105#u8, 77#u8, 52#u8, 180#u8, 134#u8
      ],
    Array.make 8#usize [
      227#u8, 88#u8, 21#u8, 240#u8, 212#u8, 10#u8, 132#u8, 70#u8
      ],
    Array.make 8#usize [
      168#u8, 182#u8, 50#u8, 249#u8, 211#u8, 115#u8, 242#u8, 7#u8
      ]
    ]
/-- [gamgee::gamgee192::reed_solomon::T]
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 7:0-7:23 -/
@[global_simps, irreducible]
def gamgee192.reed_solomon.T : Result Std.Usize := gamgee192.params.DELTA
/-- [gamgee::gamgee192::reed_solomon::compute_z_polynomial]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_z_polynomial_loop0_loop0.body
  (syndromes : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.U16 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    9#usize)) (Array Std.U16 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i1 ← j + 1#usize
    let sj1 ← Array.index_usize sigma i1
    let i2 ← i - 1#usize
    let i3 ← i2 - j
    let sj2 ← Array.index_usize syndromes i3
    let i4 ← gamgee192.gf.gf_mul sj1 sj2
    let i5 ← i + 1#usize
    let i6 ← Array.index_usize z i5
    let i7 ← lift (i6 ^^^ i4)
    let a ← Array.update z i5 i7
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::compute_z_polynomial]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_z_polynomial_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 16#usize)
  (sigma : Array Std.U16 9#usize) (z : Array Std.U16 9#usize) (i : Std.Usize) :
  Result (Array Std.U16 9#usize)
  := do
  loop
    (fun (iter1, z1) =>
      gamgee192.reed_solomon.compute_z_polynomial_loop0_loop0.body syndromes
      sigma i iter1 z1)
    (iter, z)
/-- [gamgee::gamgee192::reed_solomon::compute_z_polynomial]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_z_polynomial_loop0.body
  (syndromes : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize)
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    9#usize)) (Array Std.U16 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize syndromes i
    let i2 ← i + 1#usize
    let a ← Array.update z i2 i1
    let z1 ←
      gamgee192.reed_solomon.compute_z_polynomial_loop0_loop0
        { start := 0#usize, «end» := i } syndromes sigma a i
    let i3 ← i + 1#usize
    let i4 ← Array.index_usize sigma i3
    let i5 ← Array.index_usize z1 i3
    let i6 ← lift (i5 ^^^ i4)
    let a1 ← Array.update z1 i3 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee192::reed_solomon::compute_z_polynomial]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_z_polynomial_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 16#usize)
  (sigma : Array Std.U16 9#usize) (z : Array Std.U16 9#usize) :
  Result (Array Std.U16 9#usize)
  := do
  loop
    (fun (iter1, z1) => gamgee192.reed_solomon.compute_z_polynomial_loop0.body
      syndromes sigma iter1 z1)
    (iter, z)
/-- [gamgee::gamgee192::reed_solomon::compute_z_polynomial]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 187:0-200:1 -/
def gamgee192.reed_solomon.compute_z_polynomial
  (syndromes : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize) :
  Result (Array Std.U16 9#usize)
  := do
  let z := Array.repeat 9#usize 0#u16
  let a ← Array.update z 0#usize 1#u16
  let i ← gamgee192.reed_solomon.T
  gamgee192.reed_solomon.compute_z_polynomial_loop0
    { start := 0#usize, «end» := i } syndromes sigma a
/-- [gamgee::gamgee192::reed_solomon::is_zero]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 22:0-27:1 -/
def gamgee192.reed_solomon.is_zero (x : Std.U8) : Result Std.U8 := do
  let t ← lift (UScalar.cast .U16 x)
  let i ← lift (core.num.U16.wrapping_sub 0#u16 t)
  let t1 ← lift (t ||| i)
  let i1 ← t1 >>> 8#i32
  let i2 ← lift (i1 ^^^ 1#u16)
  let t2 ← lift (i2 &&& 1#u16)
  let i3 ← ct.barrier core.marker.CopyU16 t2
  ok (UScalar.cast .U8 i3)
/-- [gamgee::gamgee192::gf::gf_square]: loop body 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop_body]
def gamgee192.gf.gf_square_loop.body
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done s)
  | some i =>
    let b1 ← b <<< 1#i32
    let i1 ← 2#u32 * i
    let i2 ← 1#u32 <<< i1
    let i3 ← lift (b1 &&& i2)
    let s1 ← lift (s ^^^ i3)
    ok (cont (iter1, b1, s1))
/-- [gamgee::gamgee192::gf::gf_square]: loop 0:
    Source: 'src/gamgee192/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop]
def gamgee192.gf.gf_square_loop
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, b1, s1) => gamgee192.gf.gf_square_loop.body iter1 b1 s1)
    (iter, b, s)
/-- [gamgee::gamgee192::gf::gf_square]:
    Source: 'src/gamgee192/../generic/gf.rs', lines 79:0-87:1 -/
def gamgee192.gf.gf_square (a : Std.U16) : Result Std.U16 := do
  let b ← lift (UScalar.cast .U32 a)
  let s ← lift (b &&& 1#u32)
  let s1 ←
    gamgee192.gf.gf_square_loop
      { start := 1#u32, «end» := gamgee192.gf.GF_M } b s
  let i ← lift (UScalar.cast .U16 s1)
  gamgee192.gf.gf_reduce i
/-- [gamgee::gamgee192::gf::gf_inverse]:
    Source: 'src/gamgee192/../generic/gf.rs', lines 90:0-102:1 -/
def gamgee192.gf.gf_inverse (a : Std.U16) : Result Std.U16 := do
  let inv ← gamgee192.gf.gf_square a
  let tmp1 ← gamgee192.gf.gf_mul inv a
  let inv1 ← gamgee192.gf.gf_square inv
  let tmp2 ← gamgee192.gf.gf_mul inv1 tmp1
  let tmp11 ← gamgee192.gf.gf_mul inv1 tmp2
  let inv2 ← gamgee192.gf.gf_mul tmp11 inv1
  let inv3 ← gamgee192.gf.gf_square inv2
  let inv4 ← gamgee192.gf.gf_square inv3
  let inv5 ← gamgee192.gf.gf_square inv4
  let inv6 ← gamgee192.gf.gf_mul inv5 tmp2
  gamgee192.gf.gf_square inv6
/-- [gamgee::gamgee192::reed_solomon::batch_inverse]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.batch_inverse_loop0.body
  (a : Array Std.U8 24#usize) (iter : core.ops.range.Range Std.Usize)
  («prefix» : Array Std.U8 24#usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    24#usize) × Std.U8) ((Array Std.U8 24#usize) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («prefix», acc))
  | some i =>
    let i1 ← Array.index_usize a i
    let a_is_zero ← gamgee192.reed_solomon.is_zero i1
    let safe_a ← lift (i1 ||| a_is_zero)
    let a1 ← Array.update «prefix» i acc
    let i2 ← lift (UScalar.cast .U16 acc)
    let i3 ← lift (UScalar.cast .U16 safe_a)
    let i4 ← gamgee192.gf.gf_mul i2 i3
    let acc1 ← lift (UScalar.cast .U8 i4)
    ok (cont (iter1, a1, acc1))
/-- [gamgee::gamgee192::reed_solomon::batch_inverse]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop]
def gamgee192.reed_solomon.batch_inverse_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 24#usize)
  («prefix» : Array Std.U8 24#usize) (acc : Std.U8) :
  Result ((Array Std.U8 24#usize) × Std.U8)
  := do
  loop
    (fun (iter1, prefix1, acc1) =>
      gamgee192.reed_solomon.batch_inverse_loop0.body a iter1 prefix1 acc1)
    (iter, «prefix», acc)
/-- [gamgee::gamgee192::reed_solomon::batch_inverse]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.batch_inverse_loop1.body
  (a : Array Std.U8 24#usize) («prefix» : Array Std.U8 24#usize)
  (inv_all : Std.U8) (inv : Array Std.U8 24#usize) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 24#usize) × Std.U8 × Std.Usize) (Array
    Std.U8 24#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize a i1
    let a_is_zero ← gamgee192.reed_solomon.is_zero i2
    let safe_a ← lift (i2 ||| a_is_zero)
    let i3 ← Array.index_usize «prefix» i1
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← lift (UScalar.cast .U16 suffix)
    let i6 ← gamgee192.gf.gf_mul i4 i5
    let prod_except_i ← lift (UScalar.cast .U8 i6)
    let i7 ← lift (UScalar.cast .U16 prod_except_i)
    let i8 ← lift (UScalar.cast .U16 inv_all)
    let i9 ← gamgee192.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a1 ← Array.update inv i1 i10
    let i11 ← lift (UScalar.cast .U16 suffix)
    let i12 ← lift (UScalar.cast .U16 safe_a)
    let i13 ← gamgee192.gf.gf_mul i11 i12
    let suffix1 ← lift (UScalar.cast .U8 i13)
    ok (cont (a1, suffix1, i1))
  else ok (done inv)
/-- [gamgee::gamgee192::reed_solomon::batch_inverse]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop]
def gamgee192.reed_solomon.batch_inverse_loop1
  (a : Array Std.U8 24#usize) (inv : Array Std.U8 24#usize)
  («prefix» : Array Std.U8 24#usize) (inv_all : Std.U8) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (Array Std.U8 24#usize)
  := do
  loop
    (fun (inv1, suffix1, i1) => gamgee192.reed_solomon.batch_inverse_loop1.body
      a «prefix» inv_all inv1 suffix1 i1)
    (inv, suffix, i)
/-- [gamgee::gamgee192::reed_solomon::batch_inverse]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 158:0-184:1 -/
def gamgee192.reed_solomon.batch_inverse
  (a : Array Std.U8 24#usize) : Result (Array Std.U8 24#usize) := do
  let inv := Array.repeat 24#usize 0#u8
  let «prefix» := Array.repeat 24#usize 0#u8
  let (prefix1, acc) ←
    gamgee192.reed_solomon.batch_inverse_loop0
      { start := 0#usize, «end» := gamgee192.params.K } a «prefix» 1#u8
  let i ← lift (UScalar.cast .U16 acc)
  let i1 ← gamgee192.gf.gf_inverse i
  let inv_all ← lift (UScalar.cast .U8 i1)
  let inv1 ←
    gamgee192.reed_solomon.batch_inverse_loop1 a inv prefix1 inv_all 1#u8
      gamgee192.params.K
  let _ ← ct.zeroize_u8 prefix1
  ok inv1
/-- [gamgee::gamgee192::reed_solomon::evaluate_poly_at_powers]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.evaluate_poly_at_powers_loop.body
  (poly : Array Std.U16 9#usize) (beta_inv_pows : Array Std.U8 8#usize)
  (iter : core.ops.range.RangeInclusive Std.Usize) (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) × Std.U16)
    Std.U16)
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j - 1#usize
    let i1 ← Array.index_usize beta_inv_pows i
    let beta_j ← lift (UScalar.cast .U16 i1)
    let i2 ← Array.index_usize poly j
    let i3 ← gamgee192.gf.gf_mul i2 beta_j
    let out1 ← lift (out ^^^ i3)
    ok (cont (iter1, out1))
/-- [gamgee::gamgee192::reed_solomon::evaluate_poly_at_powers]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop]
def gamgee192.reed_solomon.evaluate_poly_at_powers_loop
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (poly : Array Std.U16 9#usize) (beta_inv_pows : Array Std.U8 8#usize)
  (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) =>
      gamgee192.reed_solomon.evaluate_poly_at_powers_loop.body poly
      beta_inv_pows iter1 out1)
    (iter, out)
/-- [gamgee::gamgee192::reed_solomon::evaluate_poly_at_powers]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 138:0-145:1 -/
def gamgee192.reed_solomon.evaluate_poly_at_powers
  (poly : Array Std.U16 9#usize) (beta_inv_pows : Array Std.U8 8#usize) :
  Result Std.U16
  := do
  let out ← Array.index_usize poly 0#usize
  let i ← gamgee192.reed_solomon.T
  let iter ← core.ops.range.RangeInclusive.new 1#usize i
  gamgee192.reed_solomon.evaluate_poly_at_powers_loop iter poly beta_inv_pows
    out
/-- [gamgee::gamgee192::reed_solomon::make_nonzero_mask]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 15:0-18:1 -/
def gamgee192.reed_solomon.make_nonzero_mask
  (x : Std.U16) : Result Std.U16 := do
  let i ← lift (core.num.U16.wrapping_sub 0#u16 x)
  let i1 ← lift (x ^^^ i)
  let i2 ← i1 >>> 15#i32
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
  ct.barrier core.marker.CopyU16 mask
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.correct_errors_loop0.body
  (sigma : Array Std.U16 9#usize) (sigma_odd : Array Std.U16 9#usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 9#usize) × Std.Usize) (Array Std.U16
    9#usize))
  := do
  let i1 ← gamgee192.reed_solomon.T
  if i <= i1
  then
    let i2 ← Array.index_usize sigma i
    let a ← Array.update sigma_odd i i2
    let i3 ← i + 2#usize
    ok (cont (a, i3))
  else ok (done sigma_odd)
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop]
def gamgee192.reed_solomon.correct_errors_loop0
  (sigma : Array Std.U16 9#usize) (sigma_odd : Array Std.U16 9#usize)
  (i : Std.Usize) :
  Result (Array Std.U16 9#usize)
  := do
  loop
    (fun (sigma_odd1, i1) => gamgee192.reed_solomon.correct_errors_loop0.body
      sigma sigma_odd1 i1)
    (sigma_odd, i)
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.correct_errors_loop1.body
  (z : Array Std.U16 9#usize) (sigma_odd : Array Std.U16 9#usize)
  (iter : core.ops.range.Range Std.Usize)
  (numerator_array : Array Std.U8 24#usize)
  (denominator_array : Array Std.U8 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    24#usize) × (Array Std.U8 24#usize)) ((Array Std.U8 24#usize) × (Array
    Std.U8 24#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numerator_array, denominator_array))
  | some i =>
    let a ← Array.index_usize gamgee192.params.EVAL_ALPHA_POW i
    let i1 ← gamgee192.reed_solomon.evaluate_poly_at_powers z a
    let i2 ← lift (UScalar.cast .U8 i1)
    let a1 ← Array.update numerator_array i i2
    let i3 ← gamgee192.reed_solomon.evaluate_poly_at_powers sigma_odd a
    let i4 ← lift (UScalar.cast .U8 i3)
    let a2 ← Array.update denominator_array i i4
    ok (cont (iter1, a1, a2))
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop]
def gamgee192.reed_solomon.correct_errors_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 9#usize)
  (sigma_odd : Array Std.U16 9#usize) (numerator_array : Array Std.U8 24#usize)
  (denominator_array : Array Std.U8 24#usize) :
  Result ((Array Std.U8 24#usize) × (Array Std.U8 24#usize))
  := do
  loop
    (fun (iter1, numerator_array1, denominator_array1) =>
      gamgee192.reed_solomon.correct_errors_loop1.body z sigma_odd iter1
      numerator_array1 denominator_array1)
    (iter, numerator_array, denominator_array)
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.correct_errors_loop2.body
  (cdw_bytes : Array Std.U8 40#usize) (error_positions : Array Std.U8 24#usize)
  (numerator_array : Array Std.U8 24#usize)
  (denominator_array : Array Std.U8 24#usize)
  (inverse_denominator_array : Array Std.U8 24#usize)
  (iter : core.ops.range.Range Std.Usize) (message : Array Std.U8 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    24#usize)) (Array Std.U8 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let i1 ← Array.index_usize error_positions i
    let i2 ← lift (UScalar.cast .U16 i1)
    let has_error ← gamgee192.reed_solomon.make_nonzero_mask i2
    let i3 ← Array.index_usize denominator_array i
    let i4 ← lift (UScalar.cast .U16 i3)
    let den_nonzero ← gamgee192.reed_solomon.make_nonzero_mask i4
    let valid ← lift (has_error &&& den_nonzero)
    let i5 ← Array.index_usize numerator_array i
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← Array.index_usize inverse_denominator_array i
    let i8 ← lift (UScalar.cast .U16 i7)
    let i9 ← gamgee192.gf.gf_mul i6 i8
    let mag ← lift (UScalar.cast .U8 i9)
    let i10 ← lift (UScalar.cast .U8 valid)
    let corr ← lift (i10 &&& mag)
    let i11 ← gamgee192.params.N1 - gamgee192.params.K
    let i12 ← i + i11
    let i13 ← Array.index_usize cdw_bytes i12
    let i14 ← lift (i13 ^^^ corr)
    let a ← Array.update message i i14
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::correct_errors]: loop 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop]
def gamgee192.reed_solomon.correct_errors_loop2
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 40#usize)
  (error_positions : Array Std.U8 24#usize) (message : Array Std.U8 24#usize)
  (numerator_array : Array Std.U8 24#usize)
  (denominator_array : Array Std.U8 24#usize)
  (inverse_denominator_array : Array Std.U8 24#usize) :
  Result (Array Std.U8 24#usize)
  := do
  loop
    (fun (iter1, message1) => gamgee192.reed_solomon.correct_errors_loop2.body
      cdw_bytes error_positions numerator_array denominator_array
      inverse_denominator_array iter1 message1)
    (iter, message)
/-- [gamgee::gamgee192::reed_solomon::correct_errors]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 203:0-244:1 -/
def gamgee192.reed_solomon.correct_errors
  (cdw_bytes : Array Std.U8 40#usize) (syndromes : Array Std.U16 16#usize)
  (sigma : Array Std.U16 9#usize) (error_positions : Array Std.U8 24#usize) :
  Result (Array Std.U8 24#usize)
  := do
  let message := Array.repeat 24#usize 0#u8
  let z ← gamgee192.reed_solomon.compute_z_polynomial syndromes sigma
  let sigma_odd := Array.repeat 9#usize 0#u16
  let sigma_odd1 ←
    gamgee192.reed_solomon.correct_errors_loop0 sigma sigma_odd 1#usize
  let numerator_array := Array.repeat 24#usize 0#u8
  let denominator_array := Array.repeat 24#usize 0#u8
  let (numerator_array1, denominator_array1) ←
    gamgee192.reed_solomon.correct_errors_loop1
      { start := 0#usize, «end» := gamgee192.params.K } z sigma_odd1
      numerator_array denominator_array
  let inverse_denominator_array ←
    gamgee192.reed_solomon.batch_inverse denominator_array1
  let message1 ←
    gamgee192.reed_solomon.correct_errors_loop2
      { start := 0#usize, «end» := gamgee192.params.K } cdw_bytes
      error_positions message numerator_array1 denominator_array1
      inverse_denominator_array
  let _ ← ct.zeroize_u16 z
  let _ ← ct.zeroize_u16 sigma_odd1
  let _ ← ct.zeroize_u8 numerator_array1
  let _ ← ct.zeroize_u8 denominator_array1
  let _ ← ct.zeroize_u8 inverse_denominator_array
  ok message1
/-- [gamgee::gamgee192::reed_solomon::compute_error_positions]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_error_positions_loop.body
  (sigma : Array Std.U16 9#usize) (iter : core.ops.range.Range Std.Usize)
  (error_positions : Array Std.U8 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    24#usize)) (Array Std.U8 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done error_positions)
  | some i =>
    let a ← Array.index_usize gamgee192.params.EVAL_ALPHA_POW i
    let val ← gamgee192.reed_solomon.evaluate_poly_at_powers sigma a
    let i1 ← lift (val &&& 255#u16)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← gamgee192.reed_solomon.is_zero i2
    let a1 ← Array.update error_positions i i3
    ok (cont (iter1, a1))
/-- [gamgee::gamgee192::reed_solomon::compute_error_positions]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_error_positions_loop
  (iter : core.ops.range.Range Std.Usize) (sigma : Array Std.U16 9#usize)
  (error_positions : Array Std.U8 24#usize) :
  Result (Array Std.U8 24#usize)
  := do
  loop
    (fun (iter1, error_positions1) =>
      gamgee192.reed_solomon.compute_error_positions_loop.body sigma iter1
      error_positions1)
    (iter, error_positions)
/-- [gamgee::gamgee192::reed_solomon::compute_error_positions]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 148:0-155:1 -/
def gamgee192.reed_solomon.compute_error_positions
  (sigma : Array Std.U16 9#usize) : Result (Array Std.U8 24#usize) := do
  let error_positions := Array.repeat 24#usize 0#u8
  gamgee192.reed_solomon.compute_error_positions_loop
    { start := 0#usize, «end» := gamgee192.params.K } sigma error_positions
/-- [gamgee::gamgee192::reed_solomon::sigma_update]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.sigma_update_loop.body
  (x_sigma_rho : Array Std.U16 9#usize) (d : Std.U16) (lim : Std.Usize)
  (sigma : Array Std.U16 9#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 9#usize) × Std.Usize) (Array Std.U16
    9#usize))
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize x_sigma_rho i
    let i2 ← gamgee192.gf.gf_mul d i1
    let i3 ← Array.index_usize sigma i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update sigma i i4
    let i5 ← i + 1#usize
    ok (cont (a, i5))
  else ok (done sigma)
/-- [gamgee::gamgee192::reed_solomon::sigma_update]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop]
def gamgee192.reed_solomon.sigma_update_loop
  (sigma : Array Std.U16 9#usize) (x_sigma_rho : Array Std.U16 9#usize)
  (d : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result (Array Std.U16 9#usize)
  := do
  loop
    (fun (sigma1, i1) => gamgee192.reed_solomon.sigma_update_loop.body
      x_sigma_rho d lim sigma1 i1)
    (sigma, i)
/-- [gamgee::gamgee192::reed_solomon::sigma_update]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 39:0-45:1 -/
@[reducible]
def gamgee192.reed_solomon.sigma_update
  (sigma : Array Std.U16 9#usize) (x_sigma_rho : Array Std.U16 9#usize)
  (d : Std.U16) (lim : Std.Usize) :
  Result (Array Std.U16 9#usize)
  := do
  gamgee192.reed_solomon.sigma_update_loop sigma x_sigma_rho d lim 1#usize
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
  (sigma_mu : Array Std.U16 9#usize) (promote_mask : Std.U16)
  (x_sigma_rho : Array Std.U16 9#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 9#usize) × Std.Usize) (Array Std.U16
    9#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize sigma_mu i1
    let i3 ← lift (promote_mask &&& i2)
    let i4 ← lift (~~~ promote_mask)
    let i5 ← Array.index_usize x_sigma_rho i1
    let i6 ← lift (i4 &&& i5)
    let i7 ← lift (i3 ^^^ i6)
    let a ← Array.update x_sigma_rho i i7
    ok (cont (a, i1))
  else ok (done x_sigma_rho)
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop0
  (x_sigma_rho : Array Std.U16 9#usize) (sigma_mu : Array Std.U16 9#usize)
  (promote_mask : Std.U16) (i : Std.Usize) :
  Result (Array Std.U16 9#usize)
  := do
  loop
    (fun (x_sigma_rho1, i1) =>
      gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
      sigma_mu promote_mask x_sigma_rho1 i1)
    (x_sigma_rho, i)
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
  (syndrome : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize)
  (mu : Std.U16) (lim : Std.Usize) (d_mu : Std.U16) (i : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.Usize) Std.U16)
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize sigma i
    let i2 ← lift (UScalar.cast .Usize mu)
    let i3 ← i2 + 1#usize
    let i4 ← i3 - i
    let i5 ← Array.index_usize syndrome i4
    let i6 ← gamgee192.gf.gf_mul i1 i5
    let d_mu1 ← lift (d_mu ^^^ i6)
    let i7 ← i + 1#usize
    ok (cont (d_mu1, i7))
  else ok (done d_mu)
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop 2:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop1
  (syndrome : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize)
  (d_mu : Std.U16) (mu : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (d_mu1, i1) =>
      gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
      syndrome sigma mu lim d_mu1 i1)
    (d_mu, i)
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0.body
  (i : Std.Usize) (syndrome : Array Std.U16 16#usize)
  (iter : core.ops.range.Range Std.U16) (sigma : Array Std.U16 9#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 9#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Array Std.U16
    9#usize) × Std.U16 × (Array Std.U16 9#usize) × Std.U16 × Std.U16 ×
    Std.U16 × Std.U16) ((Array Std.U16 9#usize) × (Array Std.U16 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (sigma, x_sigma_rho))
  | some mu =>
    let i1 ← lift (core.num.U16.wrapping_sub 0#u16 d_mu)
    let i2 ← i1 >>> 15#i32
    let d_nonzero_mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
    let i3 ← gamgee192.gf.gf_inverse d_rho
    let d_mu_over_d_rho ← gamgee192.gf.gf_mul d_mu i3
    let i4 ← lift (UScalar.cast .Usize mu)
    let i5 ← i4 + 1#usize
    let lim ←
      if i5 < i
      then do
           let i6 ← lift (UScalar.cast .Usize mu)
           i6 + 1#usize
      else ok i
    let sigma1 ←
      gamgee192.reed_solomon.sigma_update sigma x_sigma_rho d_mu_over_d_rho lim
    let i6 ← lift (core.num.U16.wrapping_sub mu rho)
    let deg_x_sigma_rho ← lift (core.num.U16.wrapping_add i6 deg_sigma_rho)
    let i7 ← lift (core.num.U16.wrapping_sub deg_sigma deg_x_sigma_rho)
    let i8 ← i7 >>> 15#i32
    let deg_would_grow_mask ← lift (core.num.U16.wrapping_sub 0#u16 i8)
    let i9 ← lift (d_nonzero_mask &&& deg_would_grow_mask)
    let promote_mask ← ct.barrier core.marker.CopyU16 i9
    let i10 ← lift (deg_x_sigma_rho ^^^ deg_sigma)
    let i11 ← lift (promote_mask &&& i10)
    let deg_sigma1 ← lift (deg_sigma ^^^ i11)
    let x_sigma_rho1 ←
      gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop0
        x_sigma_rho sigma promote_mask i
    let _ ← ct.zeroize_u16 sigma
    let i12 ← lift (deg_sigma ^^^ deg_sigma_rho)
    let i13 ← lift (promote_mask &&& i12)
    let deg_sigma_rho1 ← lift (deg_sigma_rho ^^^ i13)
    let i14 ← lift (mu ^^^ rho)
    let i15 ← lift (promote_mask &&& i14)
    let rho1 ← lift (rho ^^^ i15)
    let i16 ← lift (d_mu ^^^ d_rho)
    let i17 ← lift (promote_mask &&& i16)
    let d_rho1 ← lift (d_rho ^^^ i17)
    let i18 ← lift (UScalar.cast .Usize mu)
    let i19 ← i18 + 1#usize
    let i20 ← 2#usize * i
    if i19 < i20
    then
      let i21 ← lift (UScalar.cast .Usize mu)
      let i22 ← i21 + 1#usize
      let d_mu1 ← Array.index_usize syndrome i22
      let i23 ← lift (UScalar.cast .Usize mu)
      let i24 ← i23 + 1#usize
      let lim1 ←
        if i24 < i
        then do
             let i25 ← lift (UScalar.cast .Usize mu)
             i25 + 1#usize
        else ok i
      let d_mu2 ←
        gamgee192.reed_solomon.compute_error_locator_polynomial_loop0_loop1
          syndrome sigma1 d_mu1 mu lim1 1#usize
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu2))
    else
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu))
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_error_locator_polynomial_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.U16)
  (syndrome : Array Std.U16 16#usize) (sigma : Array Std.U16 9#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 9#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result ((Array Std.U16 9#usize) × (Array Std.U16 9#usize))
  := do
  loop
    (fun (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
      d_rho1, d_mu1) =>
      gamgee192.reed_solomon.compute_error_locator_polynomial_loop0.body i
      syndrome iter1 sigma1 deg_sigma1 x_sigma_rho1 deg_sigma_rho1 rho1 d_rho1
      d_mu1)
    (iter, sigma, deg_sigma, x_sigma_rho, deg_sigma_rho, rho, d_rho, d_mu)
/-- [gamgee::gamgee192::reed_solomon::compute_error_locator_polynomial]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 82:0-135:1 -/
def gamgee192.reed_solomon.compute_error_locator_polynomial
  (syndrome : Array Std.U16 16#usize) : Result (Array Std.U16 9#usize) := do
  let sigma := Array.repeat 9#usize 0#u16
  let x_sigma_rho := Array.repeat 9#usize 0#u16
  let a ← Array.update x_sigma_rho 1#usize 1#u16
  let d_mu ← Array.index_usize syndrome 0#usize
  let a1 ← Array.update sigma 0#usize 1#u16
  let i ← gamgee192.reed_solomon.T
  let i1 ← 2#usize * i
  let i2 ← lift (UScalar.cast .U16 i1)
  let (sigma1, x_sigma_rho1) ←
    gamgee192.reed_solomon.compute_error_locator_polynomial_loop0 i
      { start := 0#u16, «end» := i2 } syndrome a1 0#u16 a 0#u16 65535#u16
      1#u16 d_mu
  let _ ← ct.zeroize_u16 x_sigma_rho1
  ok sigma1
/-- [gamgee::gamgee192::params::ALPHA_IJ_POW]
    Source: 'src/gamgee192/params.rs', lines 41:0-58:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.ALPHA_IJ_POW : Array (Array Std.U8 39#usize) 16#usize :=
  Array.make 16#usize [
    Array.make 39#usize [
      3#u8, 5#u8, 15#u8, 17#u8, 51#u8, 85#u8, 255#u8, 26#u8, 46#u8, 114#u8,
      150#u8, 161#u8, 248#u8, 19#u8, 53#u8, 95#u8, 225#u8, 56#u8, 72#u8,
      216#u8, 115#u8, 149#u8, 164#u8, 247#u8, 2#u8, 6#u8, 10#u8, 30#u8, 34#u8,
      102#u8, 170#u8, 229#u8, 52#u8, 92#u8, 228#u8, 55#u8, 89#u8, 235#u8, 38#u8
      ],
    Array.make 39#usize [
      5#u8, 17#u8, 85#u8, 26#u8, 114#u8, 161#u8, 19#u8, 95#u8, 56#u8, 216#u8,
      149#u8, 247#u8, 6#u8, 30#u8, 102#u8, 229#u8, 92#u8, 55#u8, 235#u8,
      106#u8, 217#u8, 144#u8, 230#u8, 83#u8, 4#u8, 20#u8, 68#u8, 79#u8, 104#u8,
      211#u8, 178#u8, 76#u8, 103#u8, 224#u8, 77#u8, 98#u8, 241#u8, 24#u8,
      120#u8
      ],
    Array.make 39#usize [
      15#u8, 85#u8, 46#u8, 161#u8, 53#u8, 56#u8, 115#u8, 247#u8, 10#u8, 102#u8,
      52#u8, 55#u8, 38#u8, 217#u8, 171#u8, 83#u8, 12#u8, 68#u8, 209#u8, 211#u8,
      205#u8, 103#u8, 59#u8, 98#u8, 8#u8, 120#u8, 158#u8, 107#u8, 127#u8,
      179#u8, 219#u8, 181#u8, 249#u8, 80#u8, 29#u8, 187#u8, 163#u8, 43#u8,
      146#u8
      ],
    Array.make 39#usize [
      17#u8, 26#u8, 161#u8, 95#u8, 216#u8, 247#u8, 30#u8, 229#u8, 55#u8,
      106#u8, 144#u8, 83#u8, 20#u8, 79#u8, 211#u8, 76#u8, 224#u8, 98#u8, 24#u8,
      131#u8, 107#u8, 129#u8, 73#u8, 181#u8, 16#u8, 11#u8, 187#u8, 254#u8,
      135#u8, 47#u8, 233#u8, 251#u8, 210#u8, 93#u8, 250#u8, 195#u8, 71#u8,
      91#u8, 156#u8
      ],
    Array.make 39#usize [
      51#u8, 114#u8, 53#u8, 216#u8, 2#u8, 102#u8, 228#u8, 106#u8, 171#u8, 4#u8,
      204#u8, 211#u8, 212#u8, 77#u8, 8#u8, 131#u8, 189#u8, 179#u8, 154#u8,
      16#u8, 29#u8, 97#u8, 125#u8, 47#u8, 32#u8, 58#u8, 194#u8, 250#u8, 94#u8,
      64#u8, 116#u8, 159#u8, 239#u8, 188#u8, 128#u8, 232#u8, 37#u8, 197#u8,
      99#u8
      ],
    Array.make 39#usize [
      85#u8, 161#u8, 56#u8, 247#u8, 102#u8, 55#u8, 217#u8, 83#u8, 68#u8,
      211#u8, 103#u8, 98#u8, 120#u8, 107#u8, 179#u8, 181#u8, 80#u8, 187#u8,
      43#u8, 47#u8, 96#u8, 210#u8, 50#u8, 195#u8, 64#u8, 156#u8, 213#u8,
      130#u8, 137#u8, 232#u8, 111#u8, 252#u8, 7#u8, 176#u8, 74#u8, 168#u8,
      243#u8, 41#u8, 133#u8
      ],
    Array.make 39#usize [
      255#u8, 19#u8, 115#u8, 30#u8, 228#u8, 217#u8, 245#u8, 79#u8, 205#u8,
      77#u8, 40#u8, 107#u8, 206#u8, 87#u8, 29#u8, 254#u8, 236#u8, 96#u8,
      109#u8, 250#u8, 61#u8, 44#u8, 186#u8, 130#u8, 128#u8, 101#u8, 67#u8,
      165#u8, 153#u8, 74#u8, 227#u8, 18#u8, 140#u8, 13#u8, 151#u8, 199#u8,
      17#u8, 150#u8, 56#u8
      ],
    Array.make 39#usize [
      26#u8, 95#u8, 247#u8, 229#u8, 106#u8, 83#u8, 79#u8, 76#u8, 98#u8, 131#u8,
      129#u8, 181#u8, 11#u8, 254#u8, 47#u8, 251#u8, 93#u8, 195#u8, 91#u8,
      159#u8, 130#u8, 155#u8, 234#u8, 252#u8, 27#u8, 69#u8, 168#u8, 18#u8,
      143#u8, 57#u8, 28#u8, 3#u8, 46#u8, 225#u8, 2#u8, 52#u8, 190#u8, 245#u8,
      209#u8
      ],
    Array.make 39#usize [
      46#u8, 56#u8, 10#u8, 55#u8, 171#u8, 68#u8, 205#u8, 98#u8, 158#u8, 179#u8,
      249#u8, 187#u8, 146#u8, 96#u8, 194#u8, 195#u8, 237#u8, 213#u8, 223#u8,
      232#u8, 67#u8, 7#u8, 202#u8, 168#u8, 54#u8, 133#u8, 124#u8, 199#u8,
      85#u8, 53#u8, 247#u8, 52#u8, 217#u8, 12#u8, 211#u8, 59#u8, 120#u8,
      127#u8, 181#u8
      ],
    Array.make 39#usize [
      114#u8, 216#u8, 102#u8, 106#u8, 4#u8, 211#u8, 77#u8, 131#u8, 179#u8,
      16#u8, 97#u8, 47#u8, 58#u8, 250#u8, 64#u8, 159#u8, 188#u8, 232#u8,
      197#u8, 27#u8, 74#u8, 198#u8, 141#u8, 57#u8, 108#u8, 51#u8, 53#u8, 2#u8,
      228#u8, 171#u8, 204#u8, 212#u8, 8#u8, 189#u8, 154#u8, 29#u8, 125#u8,
      32#u8, 194#u8
      ],
    Array.make 39#usize [
      150#u8, 149#u8, 52#u8, 144#u8, 204#u8, 103#u8, 40#u8, 129#u8, 249#u8,
      97#u8, 113#u8, 210#u8, 65#u8, 44#u8, 239#u8, 155#u8, 177#u8, 7#u8,
      207#u8, 198#u8, 140#u8, 221#u8, 82#u8, 46#u8, 216#u8, 170#u8, 217#u8,
      60#u8, 76#u8, 8#u8, 220#u8, 196#u8, 187#u8, 236#u8, 58#u8, 21#u8, 91#u8,
      100#u8, 137#u8
      ],
    Array.make 39#usize [
      161#u8, 247#u8, 55#u8, 83#u8, 211#u8, 98#u8, 107#u8, 181#u8, 187#u8,
      47#u8, 210#u8, 195#u8, 156#u8, 130#u8, 232#u8, 252#u8, 176#u8, 168#u8,
      41#u8, 57#u8, 199#u8, 46#u8, 115#u8, 52#u8, 171#u8, 209#u8, 59#u8,
      158#u8, 219#u8, 29#u8, 146#u8, 22#u8, 21#u8, 237#u8, 239#u8, 182#u8,
      67#u8, 45#u8, 139#u8
      ],
    Array.make 39#usize [
      248#u8, 6#u8, 38#u8, 20#u8, 212#u8, 120#u8, 206#u8, 11#u8, 146#u8, 58#u8,
      65#u8, 156#u8, 157#u8, 101#u8, 99#u8, 69#u8, 81#u8, 133#u8, 253#u8,
      51#u8, 56#u8, 170#u8, 144#u8, 209#u8, 77#u8, 208#u8, 181#u8, 214#u8,
      147#u8, 194#u8, 71#u8, 186#u8, 137#u8, 177#u8, 27#u8, 139#u8, 90#u8,
      23#u8, 199#u8
      ],
    Array.make 39#usize [
      19#u8, 30#u8, 217#u8, 79#u8, 77#u8, 107#u8, 87#u8, 254#u8, 96#u8, 250#u8,
      44#u8, 130#u8, 101#u8, 165#u8, 74#u8, 18#u8, 13#u8, 199#u8, 150#u8, 2#u8,
      38#u8, 60#u8, 169#u8, 158#u8, 154#u8, 214#u8, 174#u8, 231#u8, 192#u8,
      239#u8, 88#u8, 31#u8, 202#u8, 81#u8, 148#u8, 36#u8, 26#u8, 149#u8, 55#u8
      ],
    Array.make 39#usize [
      53#u8, 102#u8, 171#u8, 211#u8, 8#u8, 179#u8, 29#u8, 47#u8, 194#u8, 64#u8,
      239#u8, 232#u8, 99#u8, 74#u8, 54#u8, 57#u8, 1#u8, 53#u8, 102#u8, 171#u8,
      211#u8, 8#u8, 179#u8, 29#u8, 47#u8, 194#u8, 64#u8, 239#u8, 232#u8, 99#u8,
      74#u8, 54#u8, 57#u8, 1#u8, 53#u8, 102#u8, 171#u8, 211#u8, 8#u8
      ],
    Array.make 39#usize [
      95#u8, 229#u8, 83#u8, 76#u8, 131#u8, 181#u8, 254#u8, 251#u8, 195#u8,
      159#u8, 155#u8, 252#u8, 69#u8, 18#u8, 57#u8, 3#u8, 225#u8, 52#u8, 245#u8,
      212#u8, 158#u8, 196#u8, 25#u8, 22#u8, 94#u8, 186#u8, 182#u8, 31#u8,
      207#u8, 54#u8, 75#u8, 5#u8, 56#u8, 92#u8, 4#u8, 103#u8, 185#u8, 87#u8,
      43#u8
      ]
    ]
/-- [gamgee::gamgee192::reed_solomon::compute_syndromes]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_syndromes_loop0_loop0.body
  (cdw : Array Std.U8 40#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 16#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some j =>
    let i1 ← Array.index_usize cdw j
    let i2 ← lift (UScalar.cast .U16 i1)
    massert (i < 16#usize)
    let i3 ← j - 1#usize
    let a ← Array.index_usize gamgee192.params.ALPHA_IJ_POW i
    let i4 ← Array.index_usize a i3
    let i5 ← lift (UScalar.cast .U16 i4)
    let i6 ← gamgee192.gf.gf_mul i2 i5
    let i7 ← Array.index_usize syndromes i
    let i8 ← lift (i7 ^^^ i6)
    let a1 ← Array.update syndromes i i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee192::reed_solomon::compute_syndromes]: loop 1:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_syndromes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 40#usize)
  (syndromes : Array Std.U16 16#usize) (i : Std.Usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee192.reed_solomon.compute_syndromes_loop0_loop0.body cdw i iter1
      syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee192::reed_solomon::compute_syndromes]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop_body]
def gamgee192.reed_solomon.compute_syndromes_loop0.body
  (cdw : Array Std.U8 40#usize) (iter : core.ops.range.Range Std.Usize)
  (syndromes : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some i =>
    let syndromes1 ←
      gamgee192.reed_solomon.compute_syndromes_loop0_loop0
        { start := 1#usize, «end» := gamgee192.params.N1 } cdw syndromes i
    let i1 ← Array.index_usize cdw 0#usize
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← Array.index_usize syndromes1 i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update syndromes1 i i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_solomon::compute_syndromes]: loop 0:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop]
def gamgee192.reed_solomon.compute_syndromes_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 40#usize)
  (syndromes : Array Std.U16 16#usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee192.reed_solomon.compute_syndromes_loop0.body cdw iter1 syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee192::reed_solomon::compute_syndromes]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 69:0-78:1 -/
def gamgee192.reed_solomon.compute_syndromes
  (cdw : Array Std.U8 40#usize) : Result (Array Std.U16 16#usize) := do
  let syndromes := Array.repeat 16#usize 0#u16
  let i ← gamgee192.reed_solomon.T
  let i1 ← 2#usize * i
  gamgee192.reed_solomon.compute_syndromes_loop0
    { start := 0#usize, «end» := i1 } cdw syndromes
/-- [gamgee::gamgee192::reed_solomon::decode]:
    Source: 'src/gamgee192/../generic/reed_solomon.rs', lines 247:0-257:1
    Visibility: public -/
def gamgee192.reed_solomon.decode
  (cdw : Array Std.U8 40#usize) : Result (Array Std.U8 24#usize) := do
  let syndromes ← gamgee192.reed_solomon.compute_syndromes cdw
  let sigma ←
    gamgee192.reed_solomon.compute_error_locator_polynomial syndromes
  let error_positions ← gamgee192.reed_solomon.compute_error_positions sigma
  let message ←
    gamgee192.reed_solomon.correct_errors cdw syndromes sigma error_positions
  let _ ← ct.zeroize_u16 syndromes
  let _ ← ct.zeroize_u16 sigma
  let _ ← ct.zeroize_u8 error_positions
  ok message
/-- [gamgee::gamgee192::reed_muller::find_peaks]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop_body]
def gamgee192.reed_muller.find_peaks_loop.body
  (transform : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.I32
    × Std.I32) (Std.I32 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (peak_value, peak_pos))
  | some i =>
    let i1 ← Array.index_usize transform i
    let t ← lift (IScalar.cast .I32 i1)
    let i2 ← lift (IScalar.cast_fromBool .I32 (t > 0#i32))
    let pos_mask ← -. i2
    let i3 ← lift (pos_mask &&& t)
    let i4 ← lift (~~~ pos_mask)
    let i5 ← lift (core.num.I32.wrapping_sub 0#i32 t)
    let i6 ← lift (i4 &&& i5)
    let absolute ← lift (i3 ||| i6)
    let i7 ← lift (core.num.I32.wrapping_sub peak_abs_value absolute)
    let gt ← i7 >>> 31#i32
    let i8 ← lift (gt &&& t)
    let i9 ← lift (~~~ gt)
    let i10 ← lift (i9 &&& peak_value)
    let peak_value1 ← lift (i8 ||| i10)
    let i11 ← lift (UScalar.hcast .I32 i)
    let i12 ← lift (gt &&& i11)
    let i13 ← lift (~~~ gt)
    let i14 ← lift (i13 &&& peak_pos)
    let peak_pos1 ← lift (i12 ||| i14)
    let i15 ← lift (gt &&& absolute)
    let i16 ← lift (~~~ gt)
    let i17 ← lift (i16 &&& peak_abs_value)
    let peak_abs_value1 ← lift (i15 ||| i17)
    ok (cont (iter1, peak_abs_value1, peak_value1, peak_pos1))
/-- [gamgee::gamgee192::reed_muller::find_peaks]: loop 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop]
def gamgee192.reed_muller.find_peaks_loop
  (iter : core.ops.range.Range Std.Usize) (transform : Array Std.I16 128#usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (Std.I32 × Std.I32)
  := do
  loop
    (fun (iter1, peak_abs_value1, peak_value1, peak_pos1) =>
      gamgee192.reed_muller.find_peaks_loop.body transform iter1
      peak_abs_value1 peak_value1 peak_pos1)
    (iter, peak_abs_value, peak_value, peak_pos)
/-- [gamgee::gamgee192::reed_muller::find_peaks]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 91:0-106:1 -/
def gamgee192.reed_muller.find_peaks
  (transform : Array Std.I16 128#usize) : Result Std.I32 := do
  let (peak_value, peak_pos) ←
    gamgee192.reed_muller.find_peaks_loop
      { start := 0#usize, «end» := 128#usize } transform 0#i32 0#i32 0#i32
  let i ← lift (IScalar.cast_fromBool .I32 (peak_value > 0#i32))
  let i1 ← 128#i32 * i
  ok (peak_pos ||| i1)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop_body]
def gamgee192.reed_muller.expand_and_sum_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies 0#usize
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← part * 32#usize
    let i5 ← i4 + bit
    let i6 ← lift (UScalar.hcast .I16 i3)
    let a1 ← Array.update dest i5 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop]
def gamgee192.reed_muller.expand_and_sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee192.reed_muller.expand_and_sum_loop0_loop0.body copies part iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop_body]
def gamgee192.reed_muller.expand_and_sum_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee192.reed_muller.expand_and_sum_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop]
def gamgee192.reed_muller.expand_and_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee192.reed_muller.expand_and_sum_loop0.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop body 4:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop_body]
def gamgee192.reed_muller.expand_and_sum_loop1_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies c
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.hcast .I16 i3)
    let i5 ← part * 32#usize
    let i6 ← i5 + bit
    let i7 ← Array.index_usize dest i6
    let i8 ← i7 + i4
    let a1 ← Array.update dest i6 i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop 4:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop]
def gamgee192.reed_muller.expand_and_sum_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee192.reed_muller.expand_and_sum_loop1_loop0_loop0.body copies c part
      iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop body 3:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop_body]
def gamgee192.reed_muller.expand_and_sum_loop1_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee192.reed_muller.expand_and_sum_loop1_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies c part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop 3:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop]
def gamgee192.reed_muller.expand_and_sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee192.reed_muller.expand_and_sum_loop1_loop0.body copies c iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop_body]
def gamgee192.reed_muller.expand_and_sum_loop1.body
  (copies : Array (Array Std.U32 4#usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some c =>
    let dest1 ←
      gamgee192.reed_muller.expand_and_sum_loop1_loop0
        { start := 0#usize, «end» := 4#usize } dest copies c
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]: loop 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop]
def gamgee192.reed_muller.expand_and_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee192.reed_muller.expand_and_sum_loop1.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee192::reed_muller::expand_and_sum]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 75:0-88:1 -/
def gamgee192.reed_muller.expand_and_sum
  (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  let dest1 ←
    gamgee192.reed_muller.expand_and_sum_loop0
      { start := 0#usize, «end» := 4#usize } dest copies
  let i ← gamgee192.reed_muller.MULTIPLICITY
  gamgee192.reed_muller.expand_and_sum_loop1 { start := 1#usize, «end» := i }
    dest1 copies
/-- [gamgee::gamgee192::reed_muller::butterfly]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop_body]
def gamgee192.reed_muller.butterfly_loop.body
  (p1 : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (p2 : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p2)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize p1 i1
    let i3 ← i1 + 1#usize
    let i4 ← Array.index_usize p1 i3
    let i5 ← i2 + i4
    let p21 ← Array.update p2 i i5
    let i6 ← Array.index_usize p1 i1
    let i7 ← i1 + 1#usize
    let i8 ← Array.index_usize p1 i7
    let i9 ← i6 - i8
    let i10 ← i + 64#usize
    let a ← Array.update p21 i10 i9
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::reed_muller::butterfly]: loop 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop]
def gamgee192.reed_muller.butterfly_loop
  (iter : core.ops.range.Range Std.Usize) (p1 : Array Std.I16 128#usize)
  (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, p21) => gamgee192.reed_muller.butterfly_loop.body p1 iter1
      p21)
    (iter, p2)
/-- [gamgee::gamgee192::reed_muller::butterfly]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 66:0-71:1 -/
@[reducible]
def gamgee192.reed_muller.butterfly
  (p1 : Array Std.I16 128#usize) (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  gamgee192.reed_muller.butterfly_loop
    { start := 0#usize, «end» := 64#usize } p1 p2
/-- [gamgee::gamgee192::reed_muller::hadamard]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 54:0-63:1 -/
def gamgee192.reed_muller.hadamard
  (src : Array Std.I16 128#usize) (dst : Array Std.I16 128#usize) :
  Result ((Array Std.I16 128#usize) × (Array Std.I16 128#usize))
  := do
  let dst1 ← gamgee192.reed_muller.butterfly src dst
  let src1 ← gamgee192.reed_muller.butterfly dst1 src
  let dst2 ← gamgee192.reed_muller.butterfly src1 dst1
  let src2 ← gamgee192.reed_muller.butterfly dst2 src1
  let dst3 ← gamgee192.reed_muller.butterfly src2 dst2
  let src3 ← gamgee192.reed_muller.butterfly dst3 src2
  let dst4 ← gamgee192.reed_muller.butterfly src3 dst3
  ok (src3, dst4)
/-- [gamgee::gamgee192::reed_muller::get_u32]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 22:0-24:1 -/
def gamgee192.reed_muller.get_u32
  (cdw : Array Std.U64 240#usize) (idx : Std.Usize) : Result Std.U32 := do
  let i ← idx / 2#usize
  let i1 ← Array.index_usize cdw i
  let i2 ← idx % 2#usize
  let i3 ← 32#usize * i2
  let i4 ← i1 >>> i3
  ok (UScalar.cast .U32 i4)
/-- [gamgee::gamgee192::reed_muller::decode]: loop body 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.decode_loop0_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 240#usize) (i1 : Std.Usize)
  (copy : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 3#usize)) (Array (Array Std.U32 4#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some part =>
    let i2 ← i1 * i
    let i3 ← i2 + copy
    let i4 ← i3 * 4#usize
    let i5 ← i4 + part
    let i6 ← gamgee192.reed_muller.get_u32 cdw i5
    let (a, index_mut_back) ← Array.index_mut_usize copies copy
    let a1 ← Array.update a part i6
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::reed_muller::decode]: loop 2:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.decode_loop0_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 240#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (copy : Std.Usize) :
  Result (Array (Array Std.U32 4#usize) 3#usize)
  := do
  loop
    (fun (iter1, copies1) =>
      gamgee192.reed_muller.decode_loop0_loop0_loop0.body i cdw i1 copy iter1
      copies1)
    (iter, copies)
/-- [gamgee::gamgee192::reed_muller::decode]: loop body 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.decode_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 240#usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 3#usize)) (Array (Array Std.U32 4#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some copy =>
    let copies1 ←
      gamgee192.reed_muller.decode_loop0_loop0_loop0 i
        { start := 0#usize, «end» := 4#usize } cdw i1 copies copy
    ok (cont (iter1, copies1))
/-- [gamgee::gamgee192::reed_muller::decode]: loop 1:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.decode_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 240#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array (Array Std.U32 4#usize) 3#usize)
  := do
  loop
    (fun (iter1, copies1) => gamgee192.reed_muller.decode_loop0_loop0.body i
      cdw i1 iter1 copies1)
    (iter, copies)
/-- [gamgee::gamgee192::reed_muller::decode]: loop body 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.reed_muller.decode_loop0.body
  (cdw : Array Std.U64 240#usize) (iter : core.ops.range.Range Std.Usize)
  (msg : Array Std.U8 40#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    40#usize) × (Array Std.I16 128#usize) × (Array Std.I16 128#usize))
    ((Array Std.U8 40#usize) × (Array Std.I16 128#usize) × (Array Std.I16
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (msg, expanded, transform))
  | some i =>
    let a := Array.repeat 4#usize 0#u32
    let copies := Array.repeat 3#usize a
    let i1 ← gamgee192.reed_muller.MULTIPLICITY
    let copies1 ←
      gamgee192.reed_muller.decode_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } cdw i copies
    let expanded1 ← gamgee192.reed_muller.expand_and_sum expanded copies1
    let (expanded2, transform1) ←
      gamgee192.reed_muller.hadamard expanded1 transform
    let i2 ← lift (UScalar.hcast .I16 i1)
    let i3 ← 64#i16 * i2
    let i4 ← Array.index_usize transform1 0#usize
    let i5 ← i4 - i3
    let transform2 ← Array.update transform1 0#usize i5
    let i6 ← gamgee192.reed_muller.find_peaks transform2
    let i7 ← lift (IScalar.hcast .U8 i6)
    let a1 ← Array.update msg i i7
    let _ ← ct.zeroize_rows_u32 copies1
    ok (cont (iter1, a1, expanded2, transform2))
/-- [gamgee::gamgee192::reed_muller::decode]: loop 0:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop]
def gamgee192.reed_muller.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 240#usize)
  (msg : Array Std.U8 40#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result ((Array Std.U8 40#usize) × (Array Std.I16 128#usize) × (Array
    Std.I16 128#usize))
  := do
  loop
    (fun (iter1, msg1, expanded1, transform1) =>
      gamgee192.reed_muller.decode_loop0.body cdw iter1 msg1 expanded1
      transform1)
    (iter, msg, expanded, transform)
/-- [gamgee::gamgee192::reed_muller::decode]:
    Source: 'src/gamgee192/../generic/reed_muller.rs', lines 124:0-144:1
    Visibility: public -/
def gamgee192.reed_muller.decode
  (cdw : Array Std.U64 240#usize) : Result (Array Std.U8 40#usize) := do
  let msg := Array.repeat 40#usize 0#u8
  let expanded := Array.repeat 128#usize 0#i16
  let transform := Array.repeat 128#usize 0#i16
  let (msg1, expanded1, transform1) ←
    gamgee192.reed_muller.decode_loop0
      { start := 0#usize, «end» := gamgee192.params.N1 } cdw msg expanded
      transform
  let _ ← ct.zeroize_i16 expanded1
  let _ ← ct.zeroize_i16 transform1
  ok msg1
/-- [gamgee::gamgee192::code::decode]:
    Source: 'src/gamgee192/../generic/code.rs', lines 15:0-20:1
    Visibility: public -/
def gamgee192.code.decode
  (em : Array Std.U64 240#usize) : Result (Array Std.U8 24#usize) := do
  let rs ← gamgee192.reed_muller.decode em
  let m ← gamgee192.reed_solomon.decode rs
  let _ ← ct.zeroize_u8 rs
  ok m
/-- [gamgee::gamgee192::symmetric::G_DOMAIN]
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 8:0-8:23 -/
@[global_simps, irreducible] def gamgee192.symmetric.G_DOMAIN : Std.U8 := 0#u8
/-- [gamgee::gamgee192::symmetric::H_DOMAIN]
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 9:0-9:23 -/
@[global_simps, irreducible] def gamgee192.symmetric.H_DOMAIN : Std.U8 := 1#u8
/-- [gamgee::gamgee192::symmetric::I_DOMAIN]
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 10:0-10:23 -/
@[global_simps, irreducible] def gamgee192.symmetric.I_DOMAIN : Std.U8 := 2#u8
/-- [gamgee::gamgee192::symmetric::J_DOMAIN]
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 11:0-11:23 -/
@[global_simps, irreducible] def gamgee192.symmetric.J_DOMAIN : Std.U8 := 3#u8
/-- [gamgee::gamgee192::symmetric::G2_DOMAIN]
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 13:0-13:24 -/
@[global_simps, irreducible] def gamgee192.symmetric.G2_DOMAIN : Std.U8 := 5#u8
/-- [gamgee::gamgee192::symmetric::xof_init]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 16:0-19:1
    Visibility: public -/
def gamgee192.symmetric.xof_init
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ seed ]))
  hashHasherInst.shake256 s
/-- [gamgee::gamgee192::symmetric::xof_init_dom_sep]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 22:0-26:1
    Visibility: public -/
def gamgee192.symmetric.xof_init_dom_sep
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) (domain_separator : Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ domain_separator ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ seed, s ]))
  hashHasherInst.shake256 s1
/-- [gamgee::gamgee192::params::THETA_BYTES]
    Source: 'src/gamgee192/params.rs', lines 24:0-24:34
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.THETA_BYTES : Std.Usize := 64#usize
/-- [gamgee::gamgee192::params::SHARED_SECRET_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 42:0-42:42
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.SHARED_SECRET_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee192::params::G_OUTPUT_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 44:0-44:68
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.G_OUTPUT_BYTES : Result Std.Usize :=
  gamgee192.params.SHARED_SECRET_BYTES + gamgee192.params.THETA_BYTES
/-- [gamgee::gamgee192::symmetric::hash_g]: loop body 0:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.symmetric.hash_g_loop0.body
  (first : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 96#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    96#usize)) (Array Std.U8 96#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize first i
    let a ← Array.update out i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::symmetric::hash_g]: loop 0:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop]
def gamgee192.symmetric.hash_g_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 96#usize)
  (first : Array Std.U8 64#usize) :
  Result (Array Std.U8 96#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee192.symmetric.hash_g_loop0.body first iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee192::symmetric::hash_g]: loop body 1:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop_body]
def gamgee192.symmetric.hash_g_loop1.body
  (second : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 96#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    96#usize)) (Array Std.U8 96#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize second i
    let i2 ← 64#usize + i
    let a ← Array.update out i2 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::symmetric::hash_g]: loop 1:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop]
def gamgee192.symmetric.hash_g_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 96#usize)
  (second : Array Std.U8 64#usize) :
  Result (Array Std.U8 96#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee192.symmetric.hash_g_loop1.body second iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee192::symmetric::hash_g]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 30:0-47:1
    Visibility: public -/
def gamgee192.symmetric.hash_g
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (m : Array Std.U8 24#usize)
  (salt : Array Std.U8 24#usize) :
  Result (Array Std.U8 96#usize)
  := do
  let out := Array.repeat 96#usize 0#u8
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice m)
  let s2 ← lift (Array.to_slice salt)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee192.symmetric.G_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let first ← hashHasherInst.sha3_512 s4
  let out1 ←
    gamgee192.symmetric.hash_g_loop0 { start := 0#usize, «end» := 64#usize }
      out first
  let _ ← ct.zeroize_u8 first
  let i ← gamgee192.params.G_OUTPUT_BYTES
  if i > 64#usize
  then
    let s5 ← lift (Array.to_slice h_ek)
    let s6 ← lift (Array.to_slice m)
    let s7 ← lift (Array.to_slice salt)
    let s8 ←
      lift (Array.to_slice
        (Array.make 1#usize [ gamgee192.symmetric.G2_DOMAIN ]))
    let s9 ← lift (Array.to_slice (Array.make 4#usize [ s5, s6, s7, s8 ]))
    let second ← hashHasherInst.sha3_512 s9
    let i1 ← i - 64#usize
    let out2 ←
      gamgee192.symmetric.hash_g_loop1 { start := 0#usize, «end» := i1 } out1
        second
    let _ ← ct.zeroize_u8 second
    ok out2
  else ok out1
/-- [gamgee::gamgee192::symmetric::hash_h]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 52:0-55:1
    Visibility: public -/
def gamgee192.symmetric.hash_h
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 786464#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice ek)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee192.symmetric.H_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_256 s2
/-- [gamgee::gamgee192::symmetric::hash_i]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 58:0-61:1
    Visibility: public -/
def gamgee192.symmetric.hash_i
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee192.symmetric.I_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_512 s2
/-- [gamgee::gamgee192::symmetric::hash_j]:
    Source: 'src/gamgee192/../generic/symmetric.rs', lines 65:0-68:1
    Visibility: public -/
def gamgee192.symmetric.hash_j
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (sigma : Array Std.U8 24#usize)
  (c_kem : Array Std.U8 739224#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice sigma)
  let s2 ← lift (Array.to_slice c_kem)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee192.symmetric.J_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  hashHasherInst.sha3_256 s4
/-- [gamgee::gamgee192::params::OMEGA_R]
    Source: 'src/gamgee192/params.rs', lines 12:0-12:30
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.OMEGA_R : Std.Usize := 98#usize
/-- [gamgee::gamgee192::params::OMEGA]
    Source: 'src/gamgee192/params.rs', lines 10:0-10:28
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.OMEGA : Std.Usize := 98#usize
/-- [gamgee::gamgee192::params::SAMPLE2_DRAW_BITS]
    Source: 'src/gamgee192/params.rs', lines 17:0-17:41
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.SAMPLE2_DRAW_BITS : Std.Usize := 224#usize
/-- [gamgee::gamgee192::vector::DRAW_BYTES]
    Source: 'src/gamgee192/../generic/vector.rs', lines 13:0-13:48 -/
@[global_simps, irreducible]
def gamgee192.vector.DRAW_BYTES : Result Std.Usize :=
  gamgee192.params.SAMPLE2_DRAW_BITS / 8#usize
/-- [gamgee::gamgee192::vector::FULL_LIMBS]
    Source: 'src/gamgee192/../generic/vector.rs', lines 18:0-18:41 -/
@[global_simps, irreducible]
def gamgee192.vector.FULL_LIMBS : Result Std.Usize := do
  let i ← gamgee192.vector.DRAW_BYTES
  i / 8#usize
/-- [gamgee::gamgee192::vector::HALF_LIMB]
    Source: 'src/gamgee192/../generic/vector.rs', lines 19:0-19:44 -/
@[global_simps, irreducible]
def gamgee192.vector.HALF_LIMB : Result Bool := do
  let i ← gamgee192.vector.DRAW_BYTES
  let i1 ← i % 8#usize
  ok (i1 = 4#usize)
/-- [gamgee::gamgee192::vector::is_equal]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 23:0-25:1 -/
def gamgee192.vector.is_equal
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  let i1 ← lift (core.num.U32.wrapping_sub v2 v1)
  let i2 ← lift (i ||| i1)
  let i3 ← i2 >>> 31#i32
  ok (1#u32 ^^^ i3)
/-- [gamgee::gamgee192::vector::is_less]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 29:0-31:1 -/
def gamgee192.vector.is_less
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  i >>> 31#i32
/-- [gamgee::gamgee192::params::N]
    Source: 'src/gamgee192/params.rs', lines 4:0-4:27
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.N : Std.Usize := 49152#usize
/-- [gamgee::gamgee192::params::N_MU]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 33:0-33:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.N_MU : Result Std.U64 := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← lift (UScalar.cast .U64 gamgee192.params.N)
  i / i1
/-- [gamgee::gamgee192::vector::barrett_reduce]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 35:0-43:1 -/
def gamgee192.vector.barrett_reduce (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← gamgee192.params.N_MU
  let i2 ← i * i1
  let q ← i2 >>> 32#i32
  let i3 ← lift (UScalar.cast .U32 q)
  let i4 ← lift (UScalar.cast .U32 gamgee192.params.N)
  let i5 ← lift (core.num.U32.wrapping_mul i3 i4)
  let r ← lift (core.num.U32.wrapping_sub x i5)
  let i6 ← lift (UScalar.cast .U32 gamgee192.params.N)
  let i7 ← lift (core.num.U32.wrapping_sub r i6)
  let i8 ← i7 >>> 31#i32
  let reduce_flag ← lift (i8 ^^^ 1#u32)
  let mask ← lift (core.num.U32.wrapping_sub 0#u32 reduce_flag)
  let i9 ← lift (UScalar.cast .U32 gamgee192.params.N)
  let i10 ← lift (mask &&& i9)
  ok (core.num.U32.wrapping_sub r i10)
/-- [gamgee::gamgee192::params::REJECTION_THRESHOLD]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 35:0-35:74
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.REJECTION_THRESHOLD : Result Std.U32 := do
  let i ← 1#u32 <<< 24#i32
  let i1 ← lift (UScalar.cast .U32 gamgee192.params.N)
  let i2 ← i / i1
  let i3 ← lift (UScalar.cast .U32 gamgee192.params.N)
  i2 * i3
/-- [gamgee::gamgee192::vector::generate_random_support1]: loop body 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop_body]
def gamgee192.vector.generate_random_support1_loop0_loop0.body
  (support : Array Std.U32 98#usize) (candidate : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i ← Array.index_usize support k
    let i1 ← gamgee192.vector.is_equal i candidate
    let found1 ← lift (found ||| i1)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee192::vector::generate_random_support1]: loop 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop]
def gamgee192.vector.generate_random_support1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 98#usize)
  (candidate : Std.U32) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee192.vector.generate_random_support1_loop0_loop0.body support
      candidate iter1 found1)
    (iter, found)
/-- [gamgee::gamgee192::vector::generate_random_support1]: loop body 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop_body]
def gamgee192.vector.generate_random_support1_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (weight : Std.Usize) (xof : Clause0_Xof)
  (support : Array Std.U32 98#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (ControlFlow (Clause0_Xof × (Array Std.U32 98#usize) × (Array Std.U8
    3#usize) × Std.Usize) (Clause0_Xof × (Array Std.U32 98#usize) × (Array
    Std.U8 3#usize)))
  := do
  if i < weight
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rand_bytes)
    let (xof1, s1) ← hashHasherInst.read xof s
    let rand_bytes1 := to_slice_mut_back s1
    let i1 ← Array.index_usize rand_bytes1 0#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Array.index_usize rand_bytes1 1#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let i6 ← lift (i2 ||| i5)
    let i7 ← Array.index_usize rand_bytes1 2#usize
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< 16#i32
    let candidate ← lift (i6 ||| i9)
    let i10 ← gamgee192.params.REJECTION_THRESHOLD
    let accept ← gamgee192.vector.is_less candidate i10
    let candidate1 ← gamgee192.vector.barrett_reduce candidate
    let found ←
      gamgee192.vector.generate_random_support1_loop0_loop0
        { start := 0#usize, «end» := i } support candidate1 0#u32
    let i11 ← lift (found ^^^ 1#u32)
    let accept1 ← lift (accept &&& i11)
    let a ← Array.update support i candidate1
    let i12 ← lift (UScalar.cast .Usize accept1)
    let i13 ← i + i12
    ok (cont (xof1, a, rand_bytes1, i13))
  else ok (done (xof, support, rand_bytes))
/-- [gamgee::gamgee192::vector::generate_random_support1]: loop 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop]
def gamgee192.vector.generate_random_support1_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize)
  (support : Array Std.U32 98#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (Clause0_Xof × (Array Std.U32 98#usize) × (Array Std.U8 3#usize))
  := do
  loop
    (fun (xof1, support1, rand_bytes1, i1) =>
      gamgee192.vector.generate_random_support1_loop0.body hashHasherInst
      weight xof1 support1 rand_bytes1 i1)
    (xof, support, rand_bytes, i)
/-- [gamgee::gamgee192::vector::generate_random_support1]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 47:0-71:1 -/
def gamgee192.vector.generate_random_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 98#usize) × Clause0_Xof)
  := do
  let support := Array.repeat 98#usize 0#u32
  let rand_bytes := Array.repeat 3#usize 0#u8
  let (xof1, support1, rand_bytes1) ←
    gamgee192.vector.generate_random_support1_loop0 hashHasherInst xof weight
      support rand_bytes 0#usize
  let _ ← ct.zeroize_u8 rand_bytes1
  ok (support1, xof1)
/-- [gamgee::gamgee192::vector::scale_wide]: loop body 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop_body]
def gamgee192.vector.scale_wide_loop0_loop0.body
  (b : Array Std.U8 28#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    8#usize)) (Array Std.U8 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limb)
  | some l =>
    let i ← 8#usize * t
    let i1 ← i + l
    let i2 ← Array.index_usize b i1
    let a ← Array.update limb l i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::vector::scale_wide]: loop 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop]
def gamgee192.vector.scale_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 28#usize)
  (limb : Array Std.U8 8#usize) (t : Std.Usize) :
  Result (Array Std.U8 8#usize)
  := do
  loop
    (fun (iter1, limb1) => gamgee192.vector.scale_wide_loop0_loop0.body b t
      iter1 limb1)
    (iter, limb)
/-- [gamgee::gamgee192::vector::scale_wide]: loop body 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop_body]
def gamgee192.vector.scale_wide_loop0.body
  (b : Array Std.U8 28#usize) (r : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (carry : Std.U128)
  (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × (Array
    Std.U8 8#usize)) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some t =>
    let limb1 ←
      gamgee192.vector.scale_wide_loop0_loop0
        { start := 0#usize, «end» := 8#usize } b limb t
    let i ← lift (core.num.U64.from_le_bytes limb1)
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 * r
    let i3 ← i2 + carry
    let carry1 ← i3 >>> 64#i32
    ok (cont (iter1, carry1, limb1))
/-- [gamgee::gamgee192::vector::scale_wide]: loop 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop]
def gamgee192.vector.scale_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 28#usize)
  (r : Std.U128) (carry : Std.U128) (limb : Array Std.U8 8#usize) :
  Result Std.U128
  := do
  loop
    (fun (iter1, carry1, limb1) => gamgee192.vector.scale_wide_loop0.body b r
      iter1 carry1 limb1)
    (iter, carry, limb)
/-- [gamgee::gamgee192::vector::scale_wide]: loop body 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop_body]
def gamgee192.vector.scale_wide_loop1.body
  (i : Std.Usize) (b : Array Std.U8 28#usize)
  (iter : core.ops.range.Range Std.Usize) (top : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    4#usize)) (Array Std.U8 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some l =>
    let i1 ← 8#usize * i
    let i2 ← i1 + l
    let i3 ← Array.index_usize b i2
    let a ← Array.update top l i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::vector::scale_wide]: loop 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop]
def gamgee192.vector.scale_wide_loop1
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.U8 28#usize) (top : Array Std.U8 4#usize) :
  Result (Array Std.U8 4#usize)
  := do
  loop
    (fun (iter1, top1) => gamgee192.vector.scale_wide_loop1.body i b iter1
      top1)
    (iter, top)
/-- [gamgee::gamgee192::vector::scale_wide]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 80:0-98:1 -/
def gamgee192.vector.scale_wide
  (b : Array Std.U8 28#usize) (range : Std.U32) : Result Std.U64 := do
  let r ← lift (UScalar.cast .U128 range)
  let limb := Array.repeat 8#usize 0#u8
  let i ← gamgee192.vector.FULL_LIMBS
  let carry ←
    gamgee192.vector.scale_wide_loop0 { start := 0#usize, «end» := i } b r
      0#u128 limb
  let b1 ← gamgee192.vector.HALF_LIMB
  if b1
  then
    let top := Array.repeat 4#usize 0#u8
    let top1 ←
      gamgee192.vector.scale_wide_loop1 i
        { start := 0#usize, «end» := 4#usize } b top
    let i1 ← lift (core.num.U32.from_le_bytes top1)
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i2 * r
    let i4 ← i3 + carry
    let carry1 ← i4 >>> 32#i32
    ok (UScalar.cast .U64 carry1)
  else ok (UScalar.cast .U64 carry)
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop body 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop_body]
def gamgee192.vector.support2_from_bytes_loop0_loop0.body
  (i : Std.Usize) (bytes : Slice Std.U8) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Array Std.U8 28#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    28#usize)) (Array Std.U8 28#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some l =>
    let i2 ← i * i1
    let i3 ← i2 + l
    let i4 ← Slice.index_usize bytes i3
    let a ← Array.update word l i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop]
def gamgee192.vector.support2_from_bytes_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (word : Array Std.U8 28#usize) (i1 : Std.Usize) :
  Result (Array Std.U8 28#usize)
  := do
  loop
    (fun (iter1, word1) =>
      gamgee192.vector.support2_from_bytes_loop0_loop0.body i bytes i1 iter1
      word1)
    (iter, word)
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop body 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop_body]
def gamgee192.vector.support2_from_bytes_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (support : Array Std.U32 98#usize) (word : Array Std.U8 28#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    98#usize) × (Array Std.U8 28#usize)) ((Array Std.U32 98#usize) × (Array
    Std.U8 28#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (support, word))
  | some i =>
    let i1 ← gamgee192.vector.DRAW_BYTES
    let word1 ←
      gamgee192.vector.support2_from_bytes_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } bytes word i
    let scaled ←
      if gamgee192.params.SAMPLE2_DRAW_BITS = 32#usize
      then
        do
        let i2 ← Array.index_usize word1 0#usize
        let i3 ← Array.index_usize word1 1#usize
        let i4 ← Array.index_usize word1 2#usize
        let i5 ← Array.index_usize word1 3#usize
        let i6 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i2, i3, i4, i5 ]))
        let buff ← lift (UScalar.cast .U64 i6)
        let i7 ← gamgee192.params.N - i
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← buff * i8
        i9 >>> 32#i32
      else
        do
        let i2 ← gamgee192.params.N - i
        let i3 ← lift (UScalar.cast .U32 i2)
        gamgee192.vector.scale_wide word1 i3
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i2 + scaled
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← Array.update support i i4
    ok (cont (iter1, a, word1))
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop]
def gamgee192.vector.support2_from_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (support : Array Std.U32 98#usize) (word : Array Std.U8 28#usize) :
  Result ((Array Std.U32 98#usize) × (Array Std.U8 28#usize))
  := do
  loop
    (fun (iter1, support1, word1) =>
      gamgee192.vector.support2_from_bytes_loop0.body bytes iter1 support1
      word1)
    (iter, support, word)
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop body 3:
    Source: 'src/gamgee192/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop_body]
def gamgee192.vector.support2_from_bytes_loop1_loop0.body
  (support : Array Std.U32 98#usize) (iu : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i ← Array.index_usize support j
    let i1 ← Array.index_usize support iu
    let i2 ← gamgee192.vector.is_equal i i1
    let found1 ← lift (found ||| i2)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop 3:
    Source: 'src/gamgee192/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop]
def gamgee192.vector.support2_from_bytes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 98#usize)
  (iu : Std.Usize) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee192.vector.support2_from_bytes_loop1_loop0.body support iu iter1
      found1)
    (iter, found)
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop body 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop_body]
def gamgee192.vector.support2_from_bytes_loop1.body
  (weight : Std.Usize) (support : Array Std.U32 98#usize) (i : Std.I32) :
  Result (ControlFlow ((Array Std.U32 98#usize) × Std.I32) (Array Std.U32
    98#usize))
  := do
  let i1 ← i - 1#i32
  if i > 0#i32
  then
    let iu ← lift (IScalar.hcast .Usize i1)
    let i2 ← iu + 1#usize
    let found ←
      gamgee192.vector.support2_from_bytes_loop1_loop0
        { start := i2, «end» := weight } support iu 0#u32
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 found)
    let mask ← ct.barrier core.marker.CopyU32 i3
    let i4 ← lift (UScalar.cast .U32 iu)
    let i5 ← lift (mask &&& i4)
    let i6 ← lift (~~~ mask)
    let i7 ← Array.index_usize support iu
    let i8 ← lift (i6 &&& i7)
    let i9 ← lift (i5 ^^^ i8)
    let a ← Array.update support iu i9
    ok (cont (a, i1))
  else ok (done support)
/-- [gamgee::gamgee192::vector::support2_from_bytes]: loop 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop]
def gamgee192.vector.support2_from_bytes_loop1
  (weight : Std.Usize) (support : Array Std.U32 98#usize) (i : Std.I32) :
  Result (Array Std.U32 98#usize)
  := do
  loop
    (fun (support1, i1) => gamgee192.vector.support2_from_bytes_loop1.body
      weight support1 i1)
    (support, i)
/-- [gamgee::gamgee192::vector::support2_from_bytes]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 103:0-137:1 -/
def gamgee192.vector.support2_from_bytes
  (bytes : Slice Std.U8) (weight : Std.Usize) :
  Result (Array Std.U32 98#usize)
  := do
  let support := Array.repeat 98#usize 0#u32
  let word := Array.repeat 28#usize 0#u8
  let (support1, word1) ←
    gamgee192.vector.support2_from_bytes_loop0
      { start := 0#usize, «end» := weight } bytes support word
  let _ ← ct.zeroize_u8 word1
  let i ← lift (UScalar.hcast .I32 weight)
  let i1 ← i - 1#i32
  gamgee192.vector.support2_from_bytes_loop1 weight support1 i1
/-- [gamgee::gamgee192::params::VEC_N_WORDS]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 28:0-28:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.VEC_N_WORDS : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee192.params.N 64#usize
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop body 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.vector.write_support_to_vector_loop0.body
  (support : Array Std.U32 98#usize) (iter : core.ops.range.Range Std.Usize)
  (index_tab : Array Std.U32 98#usize) (bit_tab : Array Std.U64 98#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    98#usize) × (Array Std.U64 98#usize)) ((Array Std.U32 98#usize) × (Array
    Std.U64 98#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index_tab, bit_tab))
  | some i =>
    let i1 ← Array.index_usize support i
    let i2 ← i1 >>> 6#i32
    let a ← Array.update index_tab i i2
    let pos ← lift (i1 &&& 63#u32)
    let i3 ← 1#u64 <<< pos
    let a1 ← Array.update bit_tab i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop]
def gamgee192.vector.write_support_to_vector_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 98#usize)
  (index_tab : Array Std.U32 98#usize) (bit_tab : Array Std.U64 98#usize) :
  Result ((Array Std.U32 98#usize) × (Array Std.U64 98#usize))
  := do
  loop
    (fun (iter1, index_tab1, bit_tab1) =>
      gamgee192.vector.write_support_to_vector_loop0.body support iter1
      index_tab1 bit_tab1)
    (iter, index_tab, bit_tab)
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop body 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop_body]
def gamgee192.vector.write_support_to_vector_loop1_loop0.body
  (index_tab : Array Std.U32 98#usize) (bit_tab : Array Std.U64 98#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (val : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some j =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize index_tab j
    let tmp ← lift (core.num.U32.wrapping_sub i1 i2)
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 tmp)
    let i4 ← lift (tmp ||| i3)
    let i5 ← i4 >>> 31#i32
    let val1 ← lift (1#u32 ^^^ i5)
    let i6 ← lift (UScalar.cast .U64 val1)
    let i7 ← lift (core.num.U64.wrapping_sub 0#u64 i6)
    let mask ← ct.barrier core.marker.CopyU64 i7
    let i8 ← Array.index_usize bit_tab j
    let i9 ← lift (i8 &&& mask)
    let val2 ← lift (val ||| i9)
    ok (cont (iter1, val2))
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop 2:
    Source: 'src/gamgee192/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop]
def gamgee192.vector.write_support_to_vector_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (index_tab : Array Std.U32 98#usize)
  (bit_tab : Array Std.U64 98#usize) (i : Std.Usize) (val : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, val1) =>
      gamgee192.vector.write_support_to_vector_loop1_loop0.body index_tab
      bit_tab i iter1 val1)
    (iter, val)
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop body 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.vector.write_support_to_vector_loop1.body
  (weight : Std.Usize) (index_tab : Array Std.U32 98#usize)
  (bit_tab : Array Std.U64 98#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U64 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    768#usize)) (Array Std.U64 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let val ←
      gamgee192.vector.write_support_to_vector_loop1_loop0
        { start := 0#usize, «end» := weight } index_tab bit_tab i 0#u64
    let i1 ← Array.index_usize v i
    let i2 ← lift (i1 ||| val)
    let a ← Array.update v i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::vector::write_support_to_vector]: loop 1:
    Source: 'src/gamgee192/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop]
def gamgee192.vector.write_support_to_vector_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.Usize)
  (v : Array Std.U64 768#usize) (index_tab : Array Std.U32 98#usize)
  (bit_tab : Array Std.U64 98#usize) :
  Result (Array Std.U64 768#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee192.vector.write_support_to_vector_loop1.body
      weight index_tab bit_tab iter1 v1)
    (iter, v)
/-- [gamgee::gamgee192::vector::write_support_to_vector]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 141:0-165:1
    Visibility: public -/
def gamgee192.vector.write_support_to_vector
  (support : Array Std.U32 98#usize) (weight : Std.Usize) :
  Result (Array Std.U64 768#usize)
  := do
  let v := Array.repeat 768#usize 0#u64
  let index_tab := Array.repeat 98#usize 0#u32
  let bit_tab := Array.repeat 98#usize 0#u64
  let (index_tab1, bit_tab1) ←
    gamgee192.vector.write_support_to_vector_loop0
      { start := 0#usize, «end» := weight } support index_tab bit_tab
  let i ← gamgee192.params.VEC_N_WORDS
  let v1 ←
    gamgee192.vector.write_support_to_vector_loop1
      { start := 0#usize, «end» := i } weight v index_tab1 bit_tab1
  let _ ← ct.zeroize_u32 index_tab1
  let _ ← ct.zeroize_u64 bit_tab1
  ok v1
/-- [gamgee::gamgee192::vector::sample_support1]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 168:0-170:1
    Visibility: public -/
def gamgee192.vector.sample_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 98#usize) × Clause0_Xof)
  := do
  gamgee192.vector.generate_random_support1 hashHasherInst xof weight
/-- [gamgee::gamgee192::vector::sample_support2]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 173:0-179:1
    Visibility: public -/
def gamgee192.vector.sample_support2
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 98#usize) × Clause0_Xof)
  := do
  let bytes := Array.repeat 2744#usize 0#u8
  let i ← gamgee192.vector.DRAW_BYTES
  let i1 ← i * weight
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := i1 }
  let (xof1, s1) ← hashHasherInst.read xof s
  let bytes1 := index_mut_back s1
  let s2 ← lift (Array.to_slice bytes1)
  let support ← gamgee192.vector.support2_from_bytes s2 weight
  let _ ← ct.zeroize_u8 bytes1
  ok (support, xof1)
/-- [gamgee::gamgee192::vector::compare]: loop body 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.vector.compare_loop.body
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L)
  (iter : core.ops.range.Range Std.Usize) (r : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (UScalar.cast .U16 i3)
    let r1 ← lift (r ||| i4)
    ok (cont (iter1, r1))
/-- [gamgee::gamgee192::vector::compare]: loop 0:
    Source: 'src/gamgee192/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop]
def gamgee192.vector.compare_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 L)
  (b : Array Std.U8 L) (r : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, r1) => gamgee192.vector.compare_loop.body a b iter1 r1)
    (iter, r)
/-- [gamgee::gamgee192::vector::compare]:
    Source: 'src/gamgee192/../generic/vector.rs', lines 183:0-189:1
    Visibility: public -/
def gamgee192.vector.compare
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L) :
  Result Std.U8
  := do
  let r ←
    gamgee192.vector.compare_loop { start := 0#usize, «end» := L } a b
      256#u16
  let i ← lift (core.num.U16.wrapping_sub r 1#u16)
  let i1 ← i >>> 8#i32
  ok (UScalar.cast .U8 i1)
/-- [gamgee::gamgee192::dense::parity]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 25:0-34:1 -/
def gamgee192.dense.parity (x : Std.U64) : Result Std.U64 := do
  let i ← x >>> 32#i32
  let p ← lift (x ^^^ i)
  let i1 ← p >>> 16#i32
  let p1 ← lift (p ^^^ i1)
  let i2 ← p1 >>> 8#i32
  let p2 ← lift (p1 ^^^ i2)
  let i3 ← p2 >>> 4#i32
  let p3 ← lift (p2 ^^^ i3)
  let i4 ← p3 >>> 2#i32
  let p4 ← lift (p3 ^^^ i4)
  let i5 ← p4 >>> 1#i32
  let p5 ← lift (p4 ^^^ i5)
  ok (p5 &&& 1#u64)
/-- [gamgee::gamgee192::dense::parity_and]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.parity_and_loop.body
  (a : Array Std.U64 768#usize) (b : Array Std.U64 768#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some w =>
    let i ← Array.index_usize a w
    let i1 ← Array.index_usize b w
    let i2 ← lift (i &&& i1)
    let acc1 ← lift (acc ^^^ i2)
    ok (cont (iter1, acc1))
/-- [gamgee::gamgee192::dense::parity_and]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.parity_and_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 768#usize)
  (b : Array Std.U64 768#usize) (acc : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, acc1) => gamgee192.dense.parity_and_loop.body a b iter1 acc1)
    (iter, acc)
/-- [gamgee::gamgee192::dense::parity_and]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 38:0-44:1
    Visibility: public -/
def gamgee192.dense.parity_and
  (a : Array Std.U64 768#usize) (b : Array Std.U64 768#usize) :
  Result Std.U64
  := do
  let i ← gamgee192.params.VEC_N_WORDS
  let acc ←
    gamgee192.dense.parity_and_loop { start := 0#usize, «end» := i } a b
      0#u64
  gamgee192.dense.parity acc
/-- [gamgee::gamgee192::dense::xor_into]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop_body]
def gamgee192.dense.xor_into_loop.body
  (v : Array Std.U64 768#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U64 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    768#usize)) (Array Std.U64 768#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some w =>
    let i ← Array.index_usize v w
    let i1 ← Array.index_usize o w
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update o w i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::dense::xor_into]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop]
def gamgee192.dense.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U64 768#usize)
  (v : Array Std.U64 768#usize) :
  Result (Array Std.U64 768#usize)
  := do
  loop
    (fun (iter1, o1) => gamgee192.dense.xor_into_loop.body v iter1 o1)
    (iter, o)
/-- [gamgee::gamgee192::dense::xor_into]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 47:0-51:1 -/
def gamgee192.dense.xor_into
  (o : Array Std.U64 768#usize) (v : Array Std.U64 768#usize) :
  Result (Array Std.U64 768#usize)
  := do
  let i ← gamgee192.params.VEC_N_WORDS
  gamgee192.dense.xor_into_loop { start := 0#usize, «end» := i } o v
/-- [gamgee::gamgee192::dense::dense_rows]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.dense_rows_loop.body
  {R : Std.Usize} (supports : Array (Array Std.U32 98#usize) R)
  (weight : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Array (Array Std.U64 768#usize) R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) R)) (Array (Array Std.U64 768#usize) R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let a ← Array.index_usize supports i
    let a1 ← gamgee192.vector.write_support_to_vector a weight
    let a2 ← Array.update rows i a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::dense::dense_rows]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.dense_rows_loop
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (supports : Array (Array Std.U32 98#usize) R) (weight : Std.Usize)
  (rows : Array (Array Std.U64 768#usize) R) :
  Result (Array (Array Std.U64 768#usize) R)
  := do
  loop
    (fun (iter1, rows1) => gamgee192.dense.dense_rows_loop.body supports weight
      iter1 rows1)
    (iter, rows)
/-- [gamgee::gamgee192::dense::dense_rows]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 55:0-61:1
    Visibility: public -/
def gamgee192.dense.dense_rows
  {R : Std.Usize} (supports : Array (Array Std.U32 98#usize) R)
  (weight : Std.Usize) :
  Result (Array (Array Std.U64 768#usize) R)
  := do
  let a := Array.repeat 768#usize 0#u64
  let rows ←
    heap.filled R (core.clone.CloneArray 768#usize core.clone.CloneU64) a
  gamgee192.dense.dense_rows_loop { start := 0#usize, «end» := R } supports
    weight rows
/-- [gamgee::gamgee192::gamgee::ROW_DOMAIN]
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 18:0-18:32
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.gamgee.ROW_DOMAIN : Std.U8 := 4#u8
/-- [gamgee::gamgee192::gamgee::expand_row_bytes]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 27:0-33:1
    Visibility: public -/
def gamgee192.gamgee.expand_row_bytes
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U8 6144#usize) :
  Result (Array Std.U8 6144#usize)
  := do
  let i1 ← lift (UScalar.cast .U32 i)
  let index ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice seed_ek)
  let s1 ← lift (Array.to_slice index)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee192.gamgee.ROW_DOMAIN ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let xof ← hashHasherInst.shake256 s3
  let _ ← ct.zeroize_u8 index
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← hashHasherInst.read xof s4
  ok (to_slice_mut_back s5)
/-- [gamgee::gamgee192::dense::key_row]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.key_row_loop0.body
  (x_i : Array Std.U64 768#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    768#usize)) (Array Std.U64 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize x_i w
    let a ← Array.update out w i
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::dense::key_row]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.key_row_loop0
  (iter : core.ops.range.Range Std.Usize) (x_i : Array Std.U64 768#usize)
  (out : Array Std.U64 768#usize) :
  Result (Array Std.U64 768#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee192.dense.key_row_loop0.body x_i iter1 out1)
    (iter, out)
/-- [gamgee::gamgee192::dense::key_row]: loop body 1:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.key_row_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (y_i : Array Std.U32 98#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 768#usize)
  (bytes : Array Std.U8 6144#usize) (row : Array Std.U64 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    768#usize) × (Array Std.U8 6144#usize) × (Array Std.U64 768#usize))
    ((Array Std.U64 768#usize) × (Array Std.U8 6144#usize) × (Array Std.U64
    768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bytes, row))
  | some t =>
    let i ← Array.index_usize y_i t
    let i1 ← lift (UScalar.cast .Usize i)
    let bytes1 ←
      gamgee192.gamgee.expand_row_bytes hashHasherInst seed_ek i1 bytes
    let row1 ← util.load_le_at row bytes1 0#usize
    let out1 ← gamgee192.dense.xor_into out row1
    ok (cont (iter1, out1, bytes1, row1))
/-- [gamgee::gamgee192::dense::key_row]: loop 1:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.key_row_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) (y_i : Array Std.U32 98#usize)
  (out : Array Std.U64 768#usize) (bytes : Array Std.U8 6144#usize)
  (row : Array Std.U64 768#usize) :
  Result ((Array Std.U64 768#usize) × (Array Std.U8 6144#usize) × (Array
    Std.U64 768#usize))
  := do
  loop
    (fun (iter1, out1, bytes1, row1) => gamgee192.dense.key_row_loop1.body
      hashHasherInst seed_ek y_i iter1 out1 bytes1 row1)
    (iter, out, bytes, row)
/-- [gamgee::gamgee192::dense::key_row]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 67:0-80:1
    Visibility: public -/
def gamgee192.dense.key_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x_i : Array Std.U64 768#usize) (y_i : Array Std.U32 98#usize)
  (out : Array Std.U64 768#usize) :
  Result (Array Std.U64 768#usize)
  := do
  let bytes := Array.repeat 6144#usize 0#u8
  let row := Array.repeat 768#usize 0#u64
  let i ← gamgee192.params.VEC_N_WORDS
  let out1 ←
    gamgee192.dense.key_row_loop0 { start := 0#usize, «end» := i } x_i out
  let (out2, bytes1, row1) ←
    gamgee192.dense.key_row_loop1 hashHasherInst
      { start := 0#usize, «end» := gamgee192.params.OMEGA } seed_ek y_i out1
      bytes row
  let _ ← ct.zeroize_u8 bytes1
  let _ ← ct.zeroize_u64 row1
  ok out2
/-- [gamgee::gamgee192::params::A]
    Source: 'src/gamgee192/params.rs', lines 14:0-14:25
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.params.A : Std.Usize := 128#usize
/-- [gamgee::gamgee192::dense::key_rows]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.key_rows_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 768#usize) 128#usize)
  (y : Array (Array Std.U32 98#usize) 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 768#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 128#usize)) (Array (Array Std.U64 768#usize) 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let a ← Array.index_usize x i
    let a1 ← Array.index_usize y i
    let (a2, index_mut_back) ← Array.index_mut_usize s i
    let a3 ← gamgee192.dense.key_row hashHasherInst seed_ek a a1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee192::dense::key_rows]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.key_rows_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 768#usize) 128#usize)
  (y : Array (Array Std.U32 98#usize) 128#usize)
  (s : Array (Array Std.U64 768#usize) 128#usize) :
  Result (Array (Array Std.U64 768#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee192.dense.key_rows_loop.body hashHasherInst
      seed_ek x y iter1 s1)
    (iter, s)
/-- [gamgee::gamgee192::dense::key_rows]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 83:0-89:1
    Visibility: public -/
def gamgee192.dense.key_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 768#usize) 128#usize)
  (y : Array (Array Std.U32 98#usize) 128#usize) :
  Result (Array (Array Std.U64 768#usize) 128#usize)
  := do
  let a := Array.repeat 768#usize 0#u64
  let s ←
    heap.filled 128#usize (core.clone.CloneArray 768#usize core.clone.CloneU64)
      a
  gamgee192.dense.key_rows_loop hashHasherInst
    { start := 0#usize, «end» := gamgee192.params.A } seed_ek x y s
/-- [gamgee::gamgee192::params::C]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 8:0-8:36
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.C : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee192.params.N2 gamgee192.params.A
/-- [gamgee::gamgee192::params::B]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 10:0-10:28
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.B : Result Std.Usize := do
  let i ← gamgee192.params.C
  gamgee192.params.N1 * i
/-- [gamgee::gamgee192::gamgee::expand_row]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 36:0-40:1
    Visibility: public -/
def gamgee192.gamgee.expand_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U64 768#usize) :
  Result (Array Std.U64 768#usize)
  := do
  let bytes := Array.repeat 6144#usize 0#u8
  let bytes1 ←
    gamgee192.gamgee.expand_row_bytes hashHasherInst seed_ek i bytes
  util.load_le_at out bytes1 0#usize
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop body 1:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.ciphertext_rows_loop0_loop0.body
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (row : Array Std.U64 768#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 120#usize)) (Array (Array Std.U64 768#usize) 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let a ← Array.index_usize r2 j
    let i ← gamgee192.dense.parity_and a row
    let i1 ← l % 64#usize
    let i2 ← i <<< i1
    let i3 ← l / 64#usize
    let a1 ← Array.index_usize u j
    let i4 ← Array.index_usize a1 i3
    let i5 ← lift (i4 ||| i2)
    let (a2, index_mut_back) ← Array.index_mut_usize u j
    let a3 ← Array.update a2 i3 i5
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop 1:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.ciphertext_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize)
  (row : Array Std.U64 768#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 768#usize) 120#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee192.dense.ciphertext_rows_loop0_loop0.body r2 row
      l iter1 u1)
    (iter, u)
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.ciphertext_rows_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 768#usize) 120#usize)
  (row : Array Std.U64 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 120#usize) × (Array Std.U64 768#usize)) (Array (Array
    Std.U64 768#usize) 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some l =>
    let row1 ← gamgee192.gamgee.expand_row hashHasherInst seed_ek l row
    let i ← gamgee192.params.B
    let u1 ←
      gamgee192.dense.ciphertext_rows_loop0_loop0
        { start := 0#usize, «end» := i } r2 u row1 l
    ok (cont (iter1, u1, row1))
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.ciphertext_rows_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize)
  (row : Array Std.U64 768#usize) :
  Result (Array (Array Std.U64 768#usize) 120#usize)
  := do
  loop
    (fun (iter1, u1, row1) => gamgee192.dense.ciphertext_rows_loop0.body
      hashHasherInst seed_ek r2 iter1 u1 row1)
    (iter, u, row)
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop body 2:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.ciphertext_rows_loop1.body
  (r1 : Array (Array Std.U64 768#usize) 120#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 120#usize)) (Array (Array Std.U64 768#usize) 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let a1 ← Array.index_usize r1 j
    let a2 ← gamgee192.dense.xor_into a a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))
/-- [gamgee::gamgee192::dense::ciphertext_rows]: loop 2:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.ciphertext_rows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r1 : Array (Array Std.U64 768#usize) 120#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) :
  Result (Array (Array Std.U64 768#usize) 120#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee192.dense.ciphertext_rows_loop1.body r1 iter1 u1)
    (iter, u)
/-- [gamgee::gamgee192::dense::ciphertext_rows]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 92:0-105:1
    Visibility: public -/
def gamgee192.dense.ciphertext_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r1 : Array (Array Std.U64 768#usize) 120#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize) :
  Result (Array (Array Std.U64 768#usize) 120#usize)
  := do
  let a := Array.repeat 768#usize 0#u64
  let u ←
    heap.filled 120#usize (core.clone.CloneArray 768#usize core.clone.CloneU64)
      a
  let row := Array.repeat 768#usize 0#u64
  let u1 ←
    gamgee192.dense.ciphertext_rows_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee192.params.N } seed_ek r2 u row
  let i ← gamgee192.params.B
  gamgee192.dense.ciphertext_rows_loop1 { start := 0#usize, «end» := i } r1
    u1
/-- [gamgee::gamgee192::params::N1N2]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 6:0-6:32
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.N1N2 : Result Std.Usize :=
  gamgee192.params.N1 * gamgee192.params.N2
/-- [gamgee::gamgee192::gamgee::cell]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 44:0-48:1
    Visibility: public -/
def gamgee192.gamgee.cell
  (p : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let k ← p / gamgee192.params.N2
  let t ← p % gamgee192.params.N2
  let i ← t % gamgee192.params.A
  let i1 ← gamgee192.params.C
  let i2 ← k * i1
  let i3 ← t / gamgee192.params.A
  let i4 ← i2 + i3
  ok (i, i4)
/-- [gamgee::gamgee192::dense::masked_codeword]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.masked_codeword_loop.body
  (s : Array (Array Std.U64 768#usize) 128#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    240#usize)) (Array Std.U64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let (i, j) ← gamgee192.gamgee.cell p
    let a ← Array.index_usize s i
    let a1 ← Array.index_usize r2 j
    let i1 ← gamgee192.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize v i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update v i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::dense::masked_codeword]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.masked_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 768#usize) 128#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (v : Array Std.U64 240#usize) :
  Result (Array Std.U64 240#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee192.dense.masked_codeword_loop.body s r2 iter1
      v1)
    (iter, v)
/-- [gamgee::gamgee192::dense::masked_codeword]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 108:0-115:1
    Visibility: public -/
def gamgee192.dense.masked_codeword
  (s : Array (Array Std.U64 768#usize) 128#usize)
  (r2 : Array (Array Std.U64 768#usize) 120#usize)
  (cw : Array Std.U64 240#usize) :
  Result (Array Std.U64 240#usize)
  := do
  let i ← gamgee192.params.N1N2
  gamgee192.dense.masked_codeword_loop { start := 0#usize, «end» := i } s r2
    cw
/-- [gamgee::gamgee192::dense::noisy_codeword]: loop body 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.dense.noisy_codeword_loop.body
  (y : Array (Array Std.U64 768#usize) 128#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize)
  (iter : core.ops.range.Range Std.Usize) (noisy : Array Std.U64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    240#usize)) (Array Std.U64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done noisy)
  | some p =>
    let (i, j) ← gamgee192.gamgee.cell p
    let a ← Array.index_usize y i
    let a1 ← Array.index_usize u j
    let i1 ← gamgee192.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize noisy i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update noisy i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::dense::noisy_codeword]: loop 0:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop]
def gamgee192.dense.noisy_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 768#usize) 128#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize)
  (noisy : Array Std.U64 240#usize) :
  Result (Array Std.U64 240#usize)
  := do
  loop
    (fun (iter1, noisy1) => gamgee192.dense.noisy_codeword_loop.body y u iter1
      noisy1)
    (iter, noisy)
/-- [gamgee::gamgee192::dense::noisy_codeword]:
    Source: 'src/gamgee192/../scheme/dense.rs', lines 118:0-125:1
    Visibility: public -/
def gamgee192.dense.noisy_codeword
  (y : Array (Array Std.U64 768#usize) 128#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) (v : Array Std.U64 240#usize)
  :
  Result (Array Std.U64 240#usize)
  := do
  let i ← gamgee192.params.N1N2
  gamgee192.dense.noisy_codeword_loop { start := 0#usize, «end» := i } y u v
/-- [gamgee::gamgee192::gamgee::THETA_DOMAIN]
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 20:0-20:34
    Visibility: public -/
@[global_simps, irreducible] def gamgee192.gamgee.THETA_DOMAIN : Std.U8 := 6#u8
/-- [gamgee::gamgee192::params::VEC_N1N2_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 26:0-26:51
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.VEC_N1N2_BYTES : Result Std.Usize := do
  let i ← gamgee192.params.N1N2
  core.num.Usize.div_ceil i 8#usize
/-- [gamgee::gamgee192::params::VEC_N_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 24:0-24:45
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.VEC_N_BYTES : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee192.params.N 8#usize
/-- [gamgee::gamgee192::gamgee::sample_key_secrets]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.sample_key_secrets_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 98#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 98#usize) 128#usize)) (Clause0_Xof × (Array (Array
    Std.U32 98#usize) 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xof, y))
  | some i =>
    let (a, xof1) ←
      gamgee192.vector.sample_support1 hashHasherInst xof
        gamgee192.params.OMEGA
    let a1 ← Array.update y i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee192::gamgee::sample_key_secrets]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.sample_key_secrets_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 98#usize) 128#usize) :
  Result (Clause0_Xof × (Array (Array Std.U32 98#usize) 128#usize))
  := do
  loop
    (fun (iter1, xof1, y1) => gamgee192.gamgee.sample_key_secrets_loop0.body
      hashHasherInst iter1 xof1 y1)
    (iter, xof, y)
/-- [gamgee::gamgee192::gamgee::sample_key_secrets]: loop body 1:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.sample_key_secrets_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 98#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 98#usize) 128#usize)) (Array (Array Std.U32 98#usize)
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (a, xof1) ←
      gamgee192.vector.sample_support1 hashHasherInst xof
        gamgee192.params.OMEGA
    let a1 ← Array.update x i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee192::gamgee::sample_key_secrets]: loop 1:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.sample_key_secrets_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 98#usize) 128#usize) :
  Result (Array (Array Std.U32 98#usize) 128#usize)
  := do
  loop
    (fun (iter1, xof1, x1) => gamgee192.gamgee.sample_key_secrets_loop1.body
      hashHasherInst iter1 xof1 x1)
    (iter, xof, x)
/-- [gamgee::gamgee192::gamgee::sample_key_secrets]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 59:0-71:1
    Visibility: public -/
def gamgee192.gamgee.sample_key_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_dk : Array Std.U8 32#usize) (with_x : Bool) :
  Result gamgee192.gamgee.KeySecrets
  := do
  let s ← lift (Array.to_slice seed_dk)
  let xof ← gamgee192.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 98#usize 0#u32
  let y ←
    heap.filled 128#usize (core.clone.CloneArray 98#usize core.clone.CloneU32)
      a
  let (xof1, y1) ←
    gamgee192.gamgee.sample_key_secrets_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee192.params.A } xof y
  let x_rows ← if with_x
                 then ok gamgee192.params.A
                 else ok 0#usize
  let a1 := Array.repeat 98#usize 0#u32
  let x ←
    heap.filled 128#usize (core.clone.CloneArray 98#usize core.clone.CloneU32)
      a1
  let x1 ←
    gamgee192.gamgee.sample_key_secrets_loop1 hashHasherInst
      { start := 0#usize, «end» := x_rows } xof1 x
  ok { y := y1, x := x1 }
/-- [gamgee::gamgee192::params::SEED_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 21:0-21:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.SEED_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee192::gamgee::sample_encrypt_secrets]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.sample_encrypt_secrets_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 98#usize) 120#usize)
  (r1 : Array (Array Std.U32 98#usize) 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 98#usize) 120#usize) × (Array (Array Std.U32
    98#usize) 120#usize)) ((Array (Array Std.U32 98#usize) 120#usize) × (Array
    (Array Std.U32 98#usize) 120#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r2, r1))
  | some j =>
    let (a, xof1) ←
      gamgee192.vector.sample_support2 hashHasherInst xof
        gamgee192.params.OMEGA_R
    let a1 ← Array.update r2 j a
    let (a2, xof2) ←
      gamgee192.vector.sample_support2 hashHasherInst xof1
        gamgee192.params.OMEGA_R
    let a3 ← Array.update r1 j a2
    ok (cont (iter1, xof2, a1, a3))
/-- [gamgee::gamgee192::gamgee::sample_encrypt_secrets]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.sample_encrypt_secrets_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 98#usize) 120#usize)
  (r1 : Array (Array Std.U32 98#usize) 120#usize) :
  Result ((Array (Array Std.U32 98#usize) 120#usize) × (Array (Array Std.U32
    98#usize) 120#usize))
  := do
  loop
    (fun (iter1, xof1, r21, r11) =>
      gamgee192.gamgee.sample_encrypt_secrets_loop.body hashHasherInst iter1
      xof1 r21 r11)
    (iter, xof, r2, r1)
/-- [gamgee::gamgee192::gamgee::sample_encrypt_secrets]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 77:0-92:1
    Visibility: public -/
def gamgee192.gamgee.sample_encrypt_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (theta : Array Std.U8 64#usize) :
  Result ((Array (Array Std.U32 98#usize) 120#usize) × (Array (Array Std.U32
    98#usize) 120#usize))
  := do
  let xof ←
    if gamgee192.params.THETA_BYTES = gamgee192.params.SEED_BYTES
    then
      do
      let s ← lift (Array.to_slice theta)
      gamgee192.symmetric.xof_init_dom_sep hashHasherInst s
        gamgee192.gamgee.THETA_DOMAIN
    else
      do
      let s ← lift (Array.to_slice theta)
      gamgee192.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 98#usize 0#u32
  let r2 ←
    heap.filled 120#usize (core.clone.CloneArray 98#usize core.clone.CloneU32)
      a
  let a1 := Array.repeat 98#usize 0#u32
  let r1 ←
    heap.filled 120#usize (core.clone.CloneArray 98#usize core.clone.CloneU32)
      a1
  let i ← gamgee192.params.B
  gamgee192.gamgee.sample_encrypt_secrets_loop hashHasherInst
    { start := 0#usize, «end» := i } xof r2 r1
/-- [gamgee::gamgee192::gamgee::key_rows_from_ek]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.key_rows_from_ek_loop.body
  (ek : Array Std.U8 786464#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 768#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 128#usize)) (Array (Array Std.U64 768#usize) 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize s i
    let i1 ← gamgee192.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee192.params.SEED_BYTES + i2
    let a1 ← util.load_le_at a ek i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::gamgee::key_rows_from_ek]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.key_rows_from_ek_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 786464#usize)
  (s : Array (Array Std.U64 768#usize) 128#usize) :
  Result (Array (Array Std.U64 768#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee192.gamgee.key_rows_from_ek_loop.body ek iter1
      s1)
    (iter, s)
/-- [gamgee::gamgee192::gamgee::key_rows_from_ek]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 95:0-101:1
    Visibility: public -/
def gamgee192.gamgee.key_rows_from_ek
  (ek : Array Std.U8 786464#usize) :
  Result (Array (Array Std.U64 768#usize) 128#usize)
  := do
  let a := Array.repeat 768#usize 0#u64
  let s ←
    heap.filled 128#usize (core.clone.CloneArray 768#usize core.clone.CloneU64)
      a
  gamgee192.gamgee.key_rows_from_ek_loop
    { start := 0#usize, «end» := gamgee192.params.A } ek s
/-- [gamgee::gamgee192::gamgee::parse_ciphertext]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.parse_ciphertext_loop.body
  (c : Array Std.U8 739224#usize) (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 768#usize) 120#usize)) (Array (Array Std.U64 768#usize) 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let i ← gamgee192.params.VEC_N_BYTES
    let i1 ← j * i
    let a1 ← util.load_le_at a c i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee192::gamgee::parse_ciphertext]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.parse_ciphertext_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 739224#usize)
  (u : Array (Array Std.U64 768#usize) 120#usize) :
  Result (Array (Array Std.U64 768#usize) 120#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee192.gamgee.parse_ciphertext_loop.body c iter1 u1)
    (iter, u)
/-- [gamgee::gamgee192::gamgee::parse_ciphertext]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 105:0-113:1
    Visibility: public -/
def gamgee192.gamgee.parse_ciphertext
  (c : Array Std.U8 739224#usize) :
  Result ((Array (Array Std.U64 768#usize) 120#usize) × (Array Std.U64
    240#usize))
  := do
  let a := Array.repeat 768#usize 0#u64
  let u ←
    heap.filled 120#usize (core.clone.CloneArray 768#usize core.clone.CloneU64)
      a
  let i ← gamgee192.params.B
  let u1 ←
    gamgee192.gamgee.parse_ciphertext_loop { start := 0#usize, «end» := i } c
      u
  let v := Array.repeat 240#usize 0#u64
  let i1 ← gamgee192.params.VEC_N_BYTES
  let i2 ← i * i1
  let v1 ← util.load_le_at v c i2
  ok (u1, v1)
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.pke_keygen_loop0.body
  (keypair_seed : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seed_dk, seed_ek))
  | some i =>
    let i1 ← Array.index_usize keypair_seed i
    let a ← Array.update seed_dk i i1
    let i2 ← gamgee192.params.SEED_BYTES + i
    let i3 ← Array.index_usize keypair_seed i2
    let a1 ← Array.update seed_ek i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.pke_keygen_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keypair_seed : Array Std.U8 64#usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seed_dk1, seed_ek1) => gamgee192.gamgee.pke_keygen_loop0.body
      keypair_seed iter1 seed_dk1 seed_ek1)
    (iter, seed_dk, seed_ek)
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop body 1:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.pke_keygen_loop1.body
  (seed_ek : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (ek : Array Std.U8 786464#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    786464#usize)) (Array Std.U8 786464#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← Array.index_usize seed_ek i
    let a ← Array.update ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop 1:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.pke_keygen_loop1
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 786464#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 786464#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee192.gamgee.pke_keygen_loop1.body seed_ek iter1
      ek1)
    (iter, ek)
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop body 2:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.pke_keygen_loop2.body
  (s : Array (Array Std.U64 768#usize) 128#usize)
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 786464#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    786464#usize)) (Array Std.U8 786464#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← gamgee192.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee192.params.SEED_BYTES + i2
    let a ← Array.index_usize s i
    let ek1 ← util.store_le_at ek i3 a
    ok (cont (iter1, ek1))
/-- [gamgee::gamgee192::gamgee::pke_keygen]: loop 2:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.pke_keygen_loop2
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 786464#usize)
  (s : Array (Array Std.U64 768#usize) 128#usize) :
  Result (Array Std.U8 786464#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee192.gamgee.pke_keygen_loop2.body s iter1 ek1)
    (iter, ek)
/-- [gamgee::gamgee192::gamgee::pke_keygen]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 117:0-141:1
    Visibility: public -/
def gamgee192.gamgee.pke_keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_pke : Array Std.U8 32#usize)
  (ek : Array Std.U8 786464#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 786464#usize))
  := do
  let keypair_seed ← gamgee192.symmetric.hash_i hashHasherInst seed_pke
  let seed_dk := Array.repeat 32#usize 0#u8
  let seed_ek := Array.repeat 32#usize 0#u8
  let (seed_dk1, seed_ek1) ←
    gamgee192.gamgee.pke_keygen_loop0
      { start := 0#usize, «end» := gamgee192.params.SEED_BYTES } keypair_seed
      seed_dk seed_ek
  let _ ← ct.zeroize_u8 keypair_seed
  let secrets ←
    gamgee192.gamgee.sample_key_secrets hashHasherInst seed_dk1 true
  let x ← gamgee192.dense.dense_rows secrets.x gamgee192.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.x
  let s ← gamgee192.dense.key_rows hashHasherInst seed_ek1 x secrets.y
  let _ ← ct.zeroize_rows_u32 secrets.y
  let _ ← ct.zeroize_rows_u64 x
  let ek1 ←
    gamgee192.gamgee.pke_keygen_loop1
      { start := 0#usize, «end» := gamgee192.params.SEED_BYTES } ek seed_ek1
  let ek2 ←
    gamgee192.gamgee.pke_keygen_loop2
      { start := 0#usize, «end» := gamgee192.params.A } ek1 s
  ok (seed_dk1, ek2)
/-- [gamgee::gamgee192::gamgee::pke_encrypt_rows]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.pke_encrypt_rows_loop.body
  (ek : Array Std.U8 786464#usize) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seed_ek)
  | some i =>
    let i1 ← Array.index_usize ek i
    let a ← Array.update seed_ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::gamgee::pke_encrypt_rows]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.pke_encrypt_rows_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 786464#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, seed_ek1) => gamgee192.gamgee.pke_encrypt_rows_loop.body ek
      iter1 seed_ek1)
    (iter, seed_ek)
/-- [gamgee::gamgee192::gamgee::pke_encrypt_rows]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 150:0-168:1
    Visibility: public -/
def gamgee192.gamgee.pke_encrypt_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 786464#usize) (m : Array Std.U8 24#usize)
  (theta : Array Std.U8 64#usize) :
  Result gamgee192.gamgee.Encryption
  := do
  let seed_ek := Array.repeat 32#usize 0#u8
  let seed_ek1 ←
    gamgee192.gamgee.pke_encrypt_rows_loop
      { start := 0#usize, «end» := gamgee192.params.SEED_BYTES } ek seed_ek
  let s ← gamgee192.gamgee.key_rows_from_ek ek
  let (r2_supports, r1_supports) ←
    gamgee192.gamgee.sample_encrypt_secrets hashHasherInst theta
  let r2 ← gamgee192.dense.dense_rows r2_supports gamgee192.params.OMEGA_R
  let r1 ← gamgee192.dense.dense_rows r1_supports gamgee192.params.OMEGA_R
  let _ ← ct.zeroize_rows_u32 r2_supports
  let _ ← ct.zeroize_rows_u32 r1_supports
  let u ← gamgee192.dense.ciphertext_rows hashHasherInst seed_ek1 r1 r2
  let cw ← gamgee192.code.encode m
  let v ← gamgee192.dense.masked_codeword s r2 cw
  let _ ← ct.zeroize_rows_u64 r2
  let _ ← ct.zeroize_rows_u64 r1
  let _ ← ct.zeroize_u64 cw
  ok { u, v }
/-- [gamgee::gamgee192::gamgee::pke_encrypt]: loop body 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.gamgee.pke_encrypt_loop.body
  (e : gamgee192.gamgee.Encryption) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 739224#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    739224#usize)) ((Array Std.U8 739224#usize) ×
    gamgee192.gamgee.Encryption))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, e))
  | some j =>
    let i ← gamgee192.params.VEC_N_BYTES
    let i1 ← j * i
    let a ← Array.index_usize e.u j
    let c1 ← util.store_le_at c i1 a
    ok (cont (iter1, c1))
/-- [gamgee::gamgee192::gamgee::pke_encrypt]: loop 0:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop]
def gamgee192.gamgee.pke_encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 739224#usize)
  (e : gamgee192.gamgee.Encryption) :
  Result ((Array Std.U8 739224#usize) × gamgee192.gamgee.Encryption)
  := do
  loop
    (fun (iter1, c1) => gamgee192.gamgee.pke_encrypt_loop.body e iter1 c1)
    (iter, c)
/-- [gamgee::gamgee192::gamgee::pke_encrypt]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 172:0-185:1
    Visibility: public -/
def gamgee192.gamgee.pke_encrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 786464#usize) (m : Array Std.U8 24#usize)
  (theta : Array Std.U8 64#usize) (c : Array Std.U8 739224#usize) :
  Result (Array Std.U8 739224#usize)
  := do
  let e ← gamgee192.gamgee.pke_encrypt_rows hashHasherInst ek m theta
  let i ← gamgee192.params.B
  let (c1, e1) ←
    gamgee192.gamgee.pke_encrypt_loop { start := 0#usize, «end» := i } c e
  let i1 ← gamgee192.params.VEC_N_BYTES
  let i2 ← i * i1
  let c2 ← util.store_le_at c1 i2 e1.v
  let _ ← ct.zeroize_rows_u64 e1.u
  let _ ← ct.zeroize_u64 e1.v
  ok c2
/-- [gamgee::gamgee192::gamgee::pke_decrypt_noisy]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 188:0-196:1
    Visibility: public -/
def gamgee192.gamgee.pke_decrypt_noisy
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 739224#usize) :
  Result (Array Std.U64 240#usize)
  := do
  let secrets ← gamgee192.gamgee.sample_key_secrets hashHasherInst dk false
  let y ← gamgee192.dense.dense_rows secrets.y gamgee192.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.y
  let (u, v) ← gamgee192.gamgee.parse_ciphertext c
  let noisy ← gamgee192.dense.noisy_codeword y u v
  let _ ← ct.zeroize_rows_u64 y
  ok noisy
/-- [gamgee::gamgee192::gamgee::pke_decrypt]:
    Source: 'src/gamgee192/../scheme/gamgee.rs', lines 199:0-204:1
    Visibility: public -/
def gamgee192.gamgee.pke_decrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 739224#usize) :
  Result (Array Std.U8 24#usize)
  := do
  let noisy ← gamgee192.gamgee.pke_decrypt_noisy hashHasherInst dk c
  let m ← gamgee192.code.decode noisy
  let _ ← ct.zeroize_u64 noisy
  ok m
/-- [gamgee::gamgee192::params::SALT_BYTES]
    Source: 'src/gamgee192/params.rs', lines 22:0-22:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.SALT_BYTES : Std.Usize := 24#usize
/-- [gamgee::gamgee192::params::CIPHERTEXT_BYTES]
    Source: 'src/gamgee192/../scheme/gamgee_params_derived.rs', lines 41:0-41:82
    Visibility: public -/
@[global_simps, irreducible]
def gamgee192.params.CIPHERTEXT_BYTES : Result Std.Usize := do
  let i ← gamgee192.params.B
  let i1 ← gamgee192.params.VEC_N_BYTES
  let i2 ← i * i1
  let i3 ← gamgee192.params.VEC_N1N2_BYTES
  let i4 ← i2 + i3
  i4 + gamgee192.params.SALT_BYTES
/-- [gamgee::gamgee192::kem::SALT_AT]
    Source: 'src/gamgee192/../scheme/kem.rs', lines 15:0-15:53 -/
@[global_simps, irreducible]
def gamgee192.kem.SALT_AT : Result Std.Usize := do
  let i ← gamgee192.params.CIPHERTEXT_BYTES
  i - gamgee192.params.SALT_BYTES
/-- [gamgee::gamgee192::kem::keygen]:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 19:0-29:1
    Visibility: public -/
def gamgee192.kem.keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_kem : Array Std.U8 32#usize) :
  Result ((Array Std.U8 786464#usize) × (Array Std.U8 32#usize))
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice seed_kem)
  let i ← lift (UScalar.cast .U8 gamgee192.params.K)
  let xof ← gamgee192.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (_, s2) ← hashHasherInst.read xof s1
  let ek ← heap.zeroed 786464#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek1) ← gamgee192.gamgee.pke_keygen hashHasherInst seed_pke1 ek
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  ok (ek1, seed_kem)
/-- [gamgee::gamgee192::kem::encaps_derand]: loop body 0:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.encaps_derand_loop0.body
  (k_theta : Array Std.U8 96#usize) (iter : core.ops.range.Range Std.Usize)
  (theta : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta)
  | some i =>
    let i1 ← gamgee192.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta i1
    let a ← Array.update theta i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::encaps_derand]: loop 0:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.encaps_derand_loop0
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 96#usize)
  (theta : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, theta1) => gamgee192.kem.encaps_derand_loop0.body k_theta
      iter1 theta1)
    (iter, theta)
/-- [gamgee::gamgee192::kem::encaps_derand]: loop body 1:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.encaps_derand_loop1.body
  (salt : Array Std.U8 24#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 739224#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    739224#usize)) (Array Std.U8 739224#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee192.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::encaps_derand]: loop 1:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.encaps_derand_loop1
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 24#usize)
  (c : Array Std.U8 739224#usize) :
  Result (Array Std.U8 739224#usize)
  := do
  loop
    (fun (iter1, c1) => gamgee192.kem.encaps_derand_loop1.body salt iter1 c1)
    (iter, c)
/-- [gamgee::gamgee192::kem::encaps_derand]: loop body 2:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.encaps_derand_loop2.body
  (k_theta : Array Std.U8 96#usize) (iter : core.ops.range.Range Std.Usize)
  (k : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let i1 ← Array.index_usize k_theta i
    let a ← Array.update k i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::encaps_derand]: loop 2:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.encaps_derand_loop2
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 96#usize)
  (k : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k1) => gamgee192.kem.encaps_derand_loop2.body k_theta iter1
      k1)
    (iter, k)
/-- [gamgee::gamgee192::kem::encaps_derand]:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 33:0-57:1
    Visibility: public -/
def gamgee192.kem.encaps_derand
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 786464#usize) (m : Array Std.U8 24#usize)
  (salt : Array Std.U8 24#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 739224#usize))
  := do
  let h_ek ← gamgee192.symmetric.hash_h hashHasherInst ek
  let k_theta ← gamgee192.symmetric.hash_g hashHasherInst h_ek m salt
  let theta := Array.repeat 64#usize 0#u8
  let theta1 ←
    gamgee192.kem.encaps_derand_loop0
      { start := 0#usize, «end» := gamgee192.params.THETA_BYTES } k_theta
      theta
  let c ← heap.zeroed 739224#usize
  let c1 ← gamgee192.gamgee.pke_encrypt hashHasherInst ek m theta1 c
  let a ←
    gamgee192.kem.encaps_derand_loop1
      { start := 0#usize, «end» := gamgee192.params.SALT_BYTES } salt c1
  let k := Array.repeat 32#usize 0#u8
  let k1 ←
    gamgee192.kem.encaps_derand_loop2
      { start := 0#usize, «end» := gamgee192.params.SHARED_SECRET_BYTES }
      k_theta k
  let _ ← ct.zeroize_u8 k_theta
  let _ ← ct.zeroize_u8 theta1
  ok (k1, a)
/-- [gamgee::gamgee192::kem::decaps]: loop body 0:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.decaps_loop0.body
  (c_kem : Array Std.U8 739224#usize) (iter : core.ops.range.Range Std.Usize)
  (salt : Array Std.U8 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    24#usize)) (Array Std.U8 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done salt)
  | some i =>
    let i1 ← gamgee192.kem.SALT_AT
    let i2 ← i1 + i
    let i3 ← Array.index_usize c_kem i2
    let a ← Array.update salt i i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::decaps]: loop 0:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.decaps_loop0
  (iter : core.ops.range.Range Std.Usize) (c_kem : Array Std.U8 739224#usize)
  (salt : Array Std.U8 24#usize) :
  Result (Array Std.U8 24#usize)
  := do
  loop
    (fun (iter1, salt1) => gamgee192.kem.decaps_loop0.body c_kem iter1 salt1)
    (iter, salt)
/-- [gamgee::gamgee192::kem::decaps]: loop body 1:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.decaps_loop1.body
  (k_theta_prime : Array Std.U8 96#usize)
  (iter : core.ops.range.Range Std.Usize) (theta_prime : Array Std.U8 64#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta_prime)
  | some i =>
    let i1 ← gamgee192.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta_prime i1
    let a ← Array.update theta_prime i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::decaps]: loop 1:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.decaps_loop1
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 96#usize) (theta_prime : Array Std.U8 64#usize)
  :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, theta_prime1) => gamgee192.kem.decaps_loop1.body k_theta_prime
      iter1 theta_prime1)
    (iter, theta_prime)
/-- [gamgee::gamgee192::kem::decaps]: loop body 2:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.decaps_loop2.body
  (salt : Array Std.U8 24#usize) (iter : core.ops.range.Range Std.Usize)
  (c_prime : Array Std.U8 739224#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    739224#usize)) (Array Std.U8 739224#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c_prime)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee192.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c_prime i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::decaps]: loop 2:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.decaps_loop2
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 24#usize)
  (c_prime : Array Std.U8 739224#usize) :
  Result (Array Std.U8 739224#usize)
  := do
  loop
    (fun (iter1, c_prime1) => gamgee192.kem.decaps_loop2.body salt iter1
      c_prime1)
    (iter, c_prime)
/-- [gamgee::gamgee192::kem::decaps]: loop body 3:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop_body]
def gamgee192.kem.decaps_loop3.body
  (k_theta_prime : Array Std.U8 96#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (k_prime : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k_prime)
  | some i =>
    let i1 ← Array.index_usize k_theta_prime i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Array.index_usize k_bar i
    let i4 ← lift (~~~ mask)
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (i2 ^^^ i5)
    let a ← Array.update k_prime i i6
    ok (cont (iter1, a))
/-- [gamgee::gamgee192::kem::decaps]: loop 3:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop]
def gamgee192.kem.decaps_loop3
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 96#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (k_prime : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k_prime1) => gamgee192.kem.decaps_loop3.body k_theta_prime
      k_bar mask iter1 k_prime1)
    (iter, k_prime)
/-- [gamgee::gamgee192::kem::decaps]:
    Source: 'src/gamgee192/../scheme/kem.rs', lines 62:0-108:1
    Visibility: public -/
def gamgee192.kem.decaps
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c_kem : Array Std.U8 739224#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let sigma := Array.repeat 24#usize 0#u8
  let s ← lift (Array.to_slice dk)
  let i ← lift (UScalar.cast .U8 gamgee192.params.K)
  let xof ← gamgee192.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (xof1, s2) ← hashHasherInst.read xof s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut sigma)
  let (_, s4) ← hashHasherInst.read xof1 s3
  let ek_pke ← heap.zeroed 786464#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek_pke1) ←
    gamgee192.gamgee.pke_keygen hashHasherInst seed_pke1 ek_pke
  let salt := Array.repeat 24#usize 0#u8
  let sigma1 := to_slice_mut_back1 s4
  let salt1 ←
    gamgee192.kem.decaps_loop0
      { start := 0#usize, «end» := gamgee192.params.SALT_BYTES } c_kem salt
  let m_prime ← gamgee192.gamgee.pke_decrypt hashHasherInst dk_pke c_kem
  let h_ek ← gamgee192.symmetric.hash_h hashHasherInst ek_pke1
  let k_theta_prime ←
    gamgee192.symmetric.hash_g hashHasherInst h_ek m_prime salt1
  let theta_prime := Array.repeat 64#usize 0#u8
  let theta_prime1 ←
    gamgee192.kem.decaps_loop1
      { start := 0#usize, «end» := gamgee192.params.THETA_BYTES }
      k_theta_prime theta_prime
  let c_prime ← heap.zeroed 739224#usize
  let c_prime1 ←
    gamgee192.gamgee.pke_encrypt hashHasherInst ek_pke1 m_prime theta_prime1
      c_prime
  let c_prime2 ←
    gamgee192.kem.decaps_loop2
      { start := 0#usize, «end» := gamgee192.params.SALT_BYTES } salt1
      c_prime1
  let k_bar ← gamgee192.symmetric.hash_j hashHasherInst h_ek sigma1 c_kem
  let i1 ← gamgee192.vector.compare c_kem c_prime2
  let i2 ← lift (core.num.U8.wrapping_sub i1 1#u8)
  let mask ← ct.barrier core.marker.CopyU8 i2
  let k_prime := Array.repeat 32#usize 0#u8
  let k_prime1 ←
    gamgee192.kem.decaps_loop3
      { start := 0#usize, «end» := gamgee192.params.SHARED_SECRET_BYTES }
      k_theta_prime k_bar mask k_prime
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  let _ ← ct.zeroize_u8 sigma1
  let _ ← ct.zeroize_u8 m_prime
  let _ ← ct.zeroize_u8 k_theta_prime
  let _ ← ct.zeroize_u8 theta_prime1
  let _ ← ct.zeroize_u8 k_bar
  let _ ← ct.zeroize_u8 c_prime2
  ok k_prime1
/-- [gamgee::gamgee256::params::RS_POLY_COEFS]
    Source: 'src/gamgee256/params.rs', lines 38:0-38:153
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.RS_POLY_COEFS : Array Std.U8 25#usize :=
  Array.make 25#usize [
    171#u8, 108#u8, 173#u8, 187#u8, 199#u8, 93#u8, 56#u8, 251#u8, 133#u8,
    124#u8, 57#u8, 203#u8, 172#u8, 232#u8, 197#u8, 130#u8, 183#u8, 15#u8,
    174#u8, 168#u8, 20#u8, 50#u8, 174#u8, 141#u8, 1#u8
    ]
/-- [gamgee::gamgee256::params::K]
    Source: 'src/gamgee256/params.rs', lines 20:0-20:24
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.params.K : Std.Usize := 32#usize
/-- [gamgee::gamgee256::params::N1]
    Source: 'src/gamgee256/params.rs', lines 6:0-6:25
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.params.N1 : Std.Usize := 56#usize
/-- [gamgee::gamgee256::params::DELTA]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 13:0-13:38
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.DELTA : Result Std.Usize := do
  let i ← gamgee256.params.N1 - gamgee256.params.K
  i / 2#usize
/-- [gamgee::gamgee256::params::G]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 15:0-15:35
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.G : Result Std.Usize := do
  let i ← gamgee256.params.DELTA
  let i1 ← 2#usize * i
  i1 + 1#usize
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop body 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop_body]
def gamgee256.gf.gf_carryless_mul_loop0.body
  (u : Array Std.U16 4#usize) (tmp1 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp1 i1)
    let i2 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i3 ← lift (tmp2 ||| i2)
    let i4 ← i3 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i4)
    let i5 ← Array.index_usize u i
    let i6 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i7 ← lift (UScalar.cast .U16 i6)
    let i8 ← ct.barrier core.marker.CopyU16 i7
    let i9 ← lift (i5 &&& i8)
    let g1 ← lift (g ^^^ i9)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 42:4-46:5 -/
@[rust_loop]
def gamgee256.gf.gf_carryless_mul_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp1 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee256.gf.gf_carryless_mul_loop0.body u tmp1 iter1
      g1)
    (iter, g)
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop body 2:
    Source: 'src/gamgee256/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop_body]
def gamgee256.gf.gf_carryless_mul_loop1_loop0.body
  (u : Array Std.U16 4#usize) (tmp3 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (g : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let tmp2 ← lift (core.num.U32.wrapping_sub tmp3 i)
    let i1 ← lift (core.num.U32.wrapping_sub 0#u32 tmp2)
    let i2 ← lift (tmp2 ||| i1)
    let i3 ← i2 >>> 31#i32
    let m ← lift (core.num.U32.wrapping_sub 1#u32 i3)
    let i4 ← Array.index_usize u j
    let i5 ← lift (core.num.U32.wrapping_sub 0#u32 m)
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← ct.barrier core.marker.CopyU16 i6
    let i8 ← lift (i4 &&& i7)
    let g1 ← lift (g ^^^ i8)
    ok (cont (iter1, g1))
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop 2:
    Source: 'src/gamgee256/../generic/gf.rs', lines 55:8-59:9 -/
@[rust_loop]
def gamgee256.gf.gf_carryless_mul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U16 4#usize)
  (g : Std.U16) (tmp3 : Std.U32) :
  Result Std.U16
  := do
  loop
    (fun (iter1, g1) => gamgee256.gf.gf_carryless_mul_loop1_loop0.body u tmp3
      iter1 g1)
    (iter, g)
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop body 1:
    Source: 'src/gamgee256/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop_body]
def gamgee256.gf.gf_carryless_mul_loop1.body
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (ControlFlow (Std.U16 × Std.U16 × Std.U16 × Std.U32) (Std.U16 ×
    Std.U16))
  := do
  if i < 8#u32
  then
    let i1 ← lift (UScalar.cast .U32 a)
    let i2 ← i1 >>> i
    let tmp3 ← lift (i2 &&& 3#u32)
    let g1 ←
      gamgee256.gf.gf_carryless_mul_loop1_loop0
        { start := 0#usize, «end» := 4#usize } u 0#u16 tmp3
    let i3 ← g1 <<< i
    let l1 ← lift (l ^^^ i3)
    let i4 ← 8#u32 - i
    let i5 ← g1 >>> i4
    let h1 ← lift (h ^^^ i5)
    let i6 ← i + 2#u32
    ok (cont (g1, l1, h1, i6))
  else ok (done (l, h))
/-- [gamgee::gamgee256::gf::gf_carryless_mul]: loop 1:
    Source: 'src/gamgee256/../generic/gf.rs', lines 52:4-63:5 -/
@[rust_loop]
def gamgee256.gf.gf_carryless_mul_loop1
  (a : Std.U8) (u : Array Std.U16 4#usize) (g : Std.U16) (l : Std.U16)
  (h : Std.U16) (i : Std.U32) :
  Result (Std.U16 × Std.U16)
  := do
  loop
    (fun (g1, l1, h1, i1) => gamgee256.gf.gf_carryless_mul_loop1.body a u g1 l1
      h1 i1)
    (g, l, h, i)
/-- [gamgee::gamgee256::gf::gf_carryless_mul]:
    Source: 'src/gamgee256/../generic/gf.rs', lines 34:0-70:1 -/
def gamgee256.gf.gf_carryless_mul
  (a : Std.U8) (b : Std.U8) : Result (Array Std.U8 2#usize) := do
  let i ← lift (b &&& 127#u8)
  let u1 ← lift (UScalar.cast .U16 i)
  let u2 ← u1 <<< 1#i32
  let u3 ← lift (u2 ^^^ u1)
  let i1 ← lift (a &&& 3#u8)
  let tmp1 ← lift (UScalar.cast .U32 i1)
  let g ←
    gamgee256.gf.gf_carryless_mul_loop0
      { start := 0#usize, «end» := 4#usize }
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) 0#u16 tmp1
  let (l, h) ←
    gamgee256.gf.gf_carryless_mul_loop1 a
      (Array.make 4#usize [ 0#u16, u1, u2, u3 ]) g g 0#u16 2#u32
  let i2 ← b >>> 7#i32
  let i3 ← lift (i2 &&& 1#u8)
  let i4 ← lift (UScalar.cast .U16 i3)
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i4)
  let i5 ← lift (UScalar.cast .U16 a)
  let i6 ← i5 <<< 7#i32
  let i7 ← lift (i6 &&& mask)
  let l1 ← lift (l ^^^ i7)
  let i8 ← lift (UScalar.cast .U16 a)
  let i9 ← i8 >>> 1#i32
  let i10 ← lift (i9 &&& mask)
  let h1 ← lift (h ^^^ i10)
  let i11 ← lift (UScalar.cast .U8 l1)
  let i12 ← lift (UScalar.cast .U8 h1)
  ok (Array.make 2#usize [ i11, i12 ])
/-- [gamgee::gamgee256::gf::GF_REDUCTION_TAPS]
    Source: 'src/gamgee256/../generic/gf.rs', lines 8:0-8:45 -/
@[global_simps, irreducible]
def gamgee256.gf.GF_REDUCTION_TAPS : Array Std.U8 3#usize :=
  Array.make 3#usize [ 4#u8, 3#u8, 1#u8 ]
/-- [gamgee::gamgee256::gf::GF_M]
    Source: 'src/gamgee256/../generic/gf.rs', lines 6:0-6:20 -/
@[global_simps, irreducible] def gamgee256.gf.GF_M : Std.U32 := 8#u32
/-- [gamgee::gamgee256::gf::gf_reduce]: loop body 1:
    Source: 'src/gamgee256/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop_body]
def gamgee256.gf.gf_reduce_loop0_loop0.body
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.U64 × Std.U8 × Std.Usize) Std.U16)
  := do
  if j >= 1#usize
  then
    let i ← j - 1#usize
    let z2 ← Array.index_usize gamgee256.gf.GF_REDUCTION_TAPS i
    let i1 ← z2 - z1
    let dist ← lift (UScalar.cast .U32 i1)
    let m1 ← m <<< dist
    let i2 ← lift (UScalar.cast .U64 x)
    let i3 ← lift (i2 ^^^ m1)
    let x1 ← lift (UScalar.cast .U16 i3)
    ok (cont (x1, m1, z2, i))
  else ok (done x)
/-- [gamgee::gamgee256::gf::gf_reduce]: loop 1:
    Source: 'src/gamgee256/../generic/gf.rs', lines 21:8-28:9 -/
@[rust_loop]
def gamgee256.gf.gf_reduce_loop0_loop0
  (x : Std.U16) (m : Std.U64) (z1 : Std.U8) (j : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (x1, m1, z11, j1) => gamgee256.gf.gf_reduce_loop0_loop0.body x1 m1 z11
      j1)
    (x, m, z1, j)
/-- [gamgee::gamgee256::gf::gf_reduce]: loop body 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop_body]
def gamgee256.gf.gf_reduce_loop0.body
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done x)
  | some _ =>
    let i ← x >>> gamgee256.gf.GF_M
    let m ← lift (UScalar.cast .U64 i)
    let i1 ← 1#u16 <<< gamgee256.gf.GF_M
    let i2 ← i1 - 1#u16
    let x1 ← lift (x &&& i2)
    let i3 ← lift (UScalar.cast .U16 m)
    let x2 ← lift (x1 ^^^ i3)
    let s ← lift (Array.to_slice gamgee256.gf.GF_REDUCTION_TAPS)
    let j := Slice.len s
    let x3 ← gamgee256.gf.gf_reduce_loop0_loop0 x2 m 0#u8 j
    ok (cont (iter1, x3))
/-- [gamgee::gamgee256::gf::gf_reduce]: loop 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 14:4-29:5 -/
@[rust_loop]
def gamgee256.gf.gf_reduce_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U16) : Result Std.U16 := do
  loop
    (fun (iter1, x1) => gamgee256.gf.gf_reduce_loop0.body iter1 x1)
    (iter, x)
/-- [gamgee::gamgee256::gf::gf_reduce]:
    Source: 'src/gamgee256/../generic/gf.rs', lines 13:0-31:1 -/
@[reducible]
def gamgee256.gf.gf_reduce (x : Std.U16) : Result Std.U16 := do
  gamgee256.gf.gf_reduce_loop0 { start := 0#i32, «end» := 2#i32 } x
/-- [gamgee::gamgee256::gf::gf_mul]:
    Source: 'src/gamgee256/../generic/gf.rs', lines 73:0-76:1 -/
def gamgee256.gf.gf_mul (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U8 a)
  let i1 ← lift (UScalar.cast .U8 b)
  let c ← gamgee256.gf.gf_carryless_mul i i1
  let i2 ← Array.index_usize c 0#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Array.index_usize c 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← i5 <<< 8#i32
  let i7 ← lift (i3 ^^^ i6)
  gamgee256.gf.gf_reduce i7
/-- [gamgee::gamgee256::reed_solomon::encode_shift]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.encode_shift_loop.body
  (gate_value : Std.U8) (generator : Array Std.U16 25#usize)
  (cdw_bytes : Array Std.U8 56#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 56#usize) × Std.Usize) (Array Std.U8
    56#usize))
  := do
  if k >= 1#usize
  then
    let i ← k - 1#usize
    let i1 ← Array.index_usize cdw_bytes i
    let i2 ← lift (UScalar.cast .U16 gate_value)
    let i3 ← Array.index_usize generator k
    let i4 ← gamgee256.gf.gf_mul i2 i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← lift (i1 ^^^ i5)
    let a ← Array.update cdw_bytes k i6
    ok (cont (a, i))
  else ok (done cdw_bytes)
/-- [gamgee::gamgee256::reed_solomon::encode_shift]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 32:4-35:5 -/
@[rust_loop]
def gamgee256.reed_solomon.encode_shift_loop
  (cdw_bytes : Array Std.U8 56#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 25#usize) (k : Std.Usize) :
  Result (Array Std.U8 56#usize)
  := do
  loop
    (fun (cdw_bytes1, k1) => gamgee256.reed_solomon.encode_shift_loop.body
      gate_value generator cdw_bytes1 k1)
    (cdw_bytes, k)
/-- [gamgee::gamgee256::reed_solomon::encode_shift]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 30:0-36:1 -/
def gamgee256.reed_solomon.encode_shift
  (cdw_bytes : Array Std.U8 56#usize) (gate_value : Std.U8)
  (generator : Array Std.U16 25#usize) :
  Result (Array Std.U8 56#usize)
  := do
  let i ← gamgee256.params.N1 - gamgee256.params.K
  let k ← i - 1#usize
  gamgee256.reed_solomon.encode_shift_loop cdw_bytes gate_value generator k
/-- [gamgee::gamgee256::reed_solomon::encode]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_solomon.encode_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    25#usize)) (Array Std.U16 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rs_generator_polynomial)
  | some c =>
    let i ← Array.index_usize gamgee256.params.RS_POLY_COEFS c
    let i1 ← lift (UScalar.cast .U16 i)
    let a ← Array.update rs_generator_polynomial c i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::encode]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 50:4-52:5
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_solomon.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rs_generator_polynomial : Array Std.U16 25#usize) :
  Result (Array Std.U16 25#usize)
  := do
  loop
    (fun (iter1, rs_generator_polynomial1) =>
      gamgee256.reed_solomon.encode_loop0.body iter1 rs_generator_polynomial1)
    (iter, rs_generator_polynomial)
/-- [gamgee::gamgee256::reed_solomon::encode]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_solomon.encode_loop1.body
  (msg : Array Std.U8 32#usize)
  (rs_generator_polynomial : Array Std.U16 25#usize)
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 56#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    56#usize)) (Array Std.U8 56#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← gamgee256.params.K - 1#usize
    let i2 ← i1 - i
    let i3 ← Array.index_usize msg i2
    let i4 ← gamgee256.params.N1 - gamgee256.params.K
    let i5 ← i4 - 1#usize
    let i6 ← Array.index_usize cdw_bytes i5
    let gate_value ← lift (i3 ^^^ i6)
    let cdw_bytes1 ←
      gamgee256.reed_solomon.encode_shift cdw_bytes gate_value
        rs_generator_polynomial
    let i7 ← lift (UScalar.cast .U16 gate_value)
    let i8 ← Array.index_usize rs_generator_polynomial 0#usize
    let i9 ← gamgee256.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a ← Array.update cdw_bytes1 0#usize i10
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::encode]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 55:4-60:5
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_solomon.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 32#usize)
  (rs_generator_polynomial : Array Std.U16 25#usize)
  (cdw_bytes : Array Std.U8 56#usize) :
  Result (Array Std.U8 56#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee256.reed_solomon.encode_loop1.body msg
      rs_generator_polynomial iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee256::reed_solomon::encode]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_solomon.encode_loop2.body
  (msg : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw_bytes : Array Std.U8 56#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    56#usize)) (Array Std.U8 56#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw_bytes)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← gamgee256.params.N1 - gamgee256.params.K
    let i3 ← i2 + i
    let a ← Array.update cdw_bytes i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::encode]: loop 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_solomon.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 32#usize)
  (cdw_bytes : Array Std.U8 56#usize) :
  Result (Array Std.U8 56#usize)
  := do
  loop
    (fun (iter1, cdw_bytes1) => gamgee256.reed_solomon.encode_loop2.body msg
      iter1 cdw_bytes1)
    (iter, cdw_bytes)
/-- [gamgee::gamgee256::reed_solomon::encode]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 48:0-66:1
    Visibility: public -/
def gamgee256.reed_solomon.encode
  (msg : Array Std.U8 32#usize) : Result (Array Std.U8 56#usize) := do
  let rs_generator_polynomial := Array.repeat 25#usize 0#u16
  let i ← gamgee256.params.G
  let rs_generator_polynomial1 ←
    gamgee256.reed_solomon.encode_loop0 { start := 0#usize, «end» := i }
      rs_generator_polynomial
  let cdw_bytes := Array.repeat 56#usize 0#u8
  let cdw_bytes1 ←
    gamgee256.reed_solomon.encode_loop1
      { start := 0#usize, «end» := gamgee256.params.K } msg
      rs_generator_polynomial1 cdw_bytes
  gamgee256.reed_solomon.encode_loop2
    { start := 0#usize, «end» := gamgee256.params.K } msg cdw_bytes1
/-- [gamgee::gamgee256::reed_muller::bit0mask]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 18:0-20:1 -/
def gamgee256.reed_muller.bit0mask (x : Std.U32) : Result Std.U32 := do
  let i ← lift (x &&& 1#u32)
  ok (core.num.U32.wrapping_sub 0#u32 i)
/-- [gamgee::gamgee256::reed_muller::encode_byte]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 32:0-51:1 -/
def gamgee256.reed_muller.encode_byte
  (message : Std.U32) : Result (Array Std.U32 4#usize) := do
  let word := Array.repeat 4#usize 0#u32
  let i ← message >>> 7#i32
  let first_word ← gamgee256.reed_muller.bit0mask i
  let i1 ← gamgee256.reed_muller.bit0mask message
  let i2 ← lift (i1 &&& 1431655765#u32)
  let first_word1 ← lift (first_word ^^^ i2)
  let i3 ← message >>> 1#i32
  let i4 ← gamgee256.reed_muller.bit0mask i3
  let i5 ← lift (i4 &&& 858993459#u32)
  let first_word2 ← lift (first_word1 ^^^ i5)
  let i6 ← message >>> 2#i32
  let i7 ← gamgee256.reed_muller.bit0mask i6
  let i8 ← lift (i7 &&& 252645135#u32)
  let first_word3 ← lift (first_word2 ^^^ i8)
  let i9 ← message >>> 3#i32
  let i10 ← gamgee256.reed_muller.bit0mask i9
  let i11 ← lift (i10 &&& 4278255360#u32)
  let first_word4 ← lift (first_word3 ^^^ i11)
  let i12 ← message >>> 4#i32
  let i13 ← gamgee256.reed_muller.bit0mask i12
  let i14 ← lift (i13 &&& 4294901760#u32)
  let first_word5 ← lift (first_word4 ^^^ i14)
  let word1 ← Array.update word 0#usize first_word5
  let i15 ← message >>> 5#i32
  let i16 ← gamgee256.reed_muller.bit0mask i15
  let first_word6 ← lift (first_word5 ^^^ i16)
  let word2 ← Array.update word1 1#usize first_word6
  let i17 ← message >>> 6#i32
  let i18 ← gamgee256.reed_muller.bit0mask i17
  let first_word7 ← lift (first_word6 ^^^ i18)
  let word3 ← Array.update word2 3#usize first_word7
  let i19 ← gamgee256.reed_muller.bit0mask i15
  let first_word8 ← lift (first_word7 ^^^ i19)
  Array.update word3 2#usize first_word8
/-- [gamgee::gamgee256::reed_muller::set_u32]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 26:0-29:1 -/
def gamgee256.reed_muller.set_u32
  (cdw : Array Std.U64 336#usize) (idx : Std.Usize) (v : Std.U32) :
  Result (Array Std.U64 336#usize)
  := do
  let i ← idx % 2#usize
  let shift ← 32#usize * i
  let i1 ← idx / 2#usize
  let i2 ← Array.index_usize cdw i1
  let i3 ← 4294967295#u64 <<< shift
  let i4 ← lift (~~~ i3)
  let i5 ← lift (i2 &&& i4)
  let i6 ← lift (UScalar.cast .U64 v)
  let i7 ← i6 <<< shift
  let i8 ← lift (i5 ||| i7)
  Array.update cdw i1 i8
/-- [gamgee::gamgee256::params::N2]
    Source: 'src/gamgee256/params.rs', lines 8:0-8:26
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.params.N2 : Std.Usize := 384#usize
/-- [gamgee::gamgee256::reed_muller::MULTIPLICITY]
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 12:0-12:45 -/
@[global_simps, irreducible]
def gamgee256.reed_muller.MULTIPLICITY : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee256.params.N2 128#usize
/-- [gamgee::gamgee256::reed_muller::encode]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.encode_loop0_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 336#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    336#usize)) (Array Std.U64 336#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some part =>
    let i ← pos + copy
    let i1 ← i * 4#usize
    let i2 ← i1 + part
    let i3 ← Array.index_usize word part
    let cdw1 ← gamgee256.reed_muller.set_u32 cdw i2 i3
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee256::reed_muller::encode]: loop 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 115:12-117:13
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.encode_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 336#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) (copy : Std.Usize) :
  Result (Array Std.U64 336#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee256.reed_muller.encode_loop0_loop0_loop0.body
      word pos copy iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee256::reed_muller::encode]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.encode_loop0_loop0.body
  (word : Array Std.U32 4#usize) (pos : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 336#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    336#usize)) (Array Std.U64 336#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some copy =>
    let cdw1 ←
      gamgee256.reed_muller.encode_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } cdw word pos copy
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee256::reed_muller::encode]: loop 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 114:8-118:9
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.encode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 336#usize)
  (word : Array Std.U32 4#usize) (pos : Std.Usize) :
  Result (Array Std.U64 336#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee256.reed_muller.encode_loop0_loop0.body word
      pos iter1 cdw1)
    (iter, cdw)
/-- [gamgee::gamgee256::reed_muller::encode]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.encode_loop0.body
  (msg : Array Std.U8 56#usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 336#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    336#usize)) (Array Std.U64 336#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cdw)
  | some i =>
    let i1 ← Array.index_usize msg i
    let i2 ← lift (UScalar.cast .U32 i1)
    let word ← gamgee256.reed_muller.encode_byte i2
    let i3 ← gamgee256.reed_muller.MULTIPLICITY
    let pos ← i * i3
    let cdw1 ←
      gamgee256.reed_muller.encode_loop0_loop0
        { start := 0#usize, «end» := i3 } cdw word pos
    ok (cont (iter1, cdw1))
/-- [gamgee::gamgee256::reed_muller::encode]: loop 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 111:4-119:5
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (msg : Array Std.U8 56#usize)
  (cdw : Array Std.U64 336#usize) :
  Result (Array Std.U64 336#usize)
  := do
  loop
    (fun (iter1, cdw1) => gamgee256.reed_muller.encode_loop0.body msg iter1
      cdw1)
    (iter, cdw)
/-- [gamgee::gamgee256::reed_muller::encode]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 109:0-121:1
    Visibility: public -/
def gamgee256.reed_muller.encode
  (msg : Array Std.U8 56#usize) : Result (Array Std.U64 336#usize) := do
  let cdw := Array.repeat 336#usize 0#u64
  gamgee256.reed_muller.encode_loop0
    { start := 0#usize, «end» := gamgee256.params.N1 } msg cdw
/-- [gamgee::gamgee256::code::encode]:
    Source: 'src/gamgee256/../generic/code.rs', lines 8:0-13:1
    Visibility: public -/
def gamgee256.code.encode
  (m : Array Std.U8 32#usize) : Result (Array Std.U64 336#usize) := do
  let rs ← gamgee256.reed_solomon.encode m
  let em ← gamgee256.reed_muller.encode rs
  let _ ← ct.zeroize_u8 rs
  ok em
/-- [gamgee::gamgee256::params::EVAL_ALPHA_POW]
    Source: 'src/gamgee256/params.rs', lines 70:0-103:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.EVAL_ALPHA_POW : Array (Array Std.U8 12#usize) 32#usize :=
  Array.make 32#usize [
    Array.make 12#usize [
      140#u8, 202#u8, 175#u8, 117#u8, 194#u8, 163#u8, 127#u8, 205#u8, 38#u8,
      53#u8, 162#u8, 243#u8
      ],
    Array.make 12#usize [
      141#u8, 203#u8, 232#u8, 116#u8, 58#u8, 29#u8, 131#u8, 204#u8, 102#u8,
      51#u8, 148#u8, 74#u8
      ],
    Array.make 12#usize [
      123#u8, 153#u8, 182#u8, 192#u8, 32#u8, 249#u8, 166#u8, 49#u8, 115#u8,
      108#u8, 18#u8, 7#u8
      ],
    Array.make 12#usize [
      41#u8, 45#u8, 137#u8, 61#u8, 47#u8, 219#u8, 103#u8, 38#u8, 161#u8, 57#u8,
      139#u8, 111#u8
      ],
    Array.make 12#usize [
      238#u8, 9#u8, 223#u8, 65#u8, 125#u8, 127#u8, 184#u8, 170#u8, 15#u8,
      141#u8, 119#u8, 137#u8
      ],
    Array.make 12#usize [
      90#u8, 244#u8, 130#u8, 86#u8, 97#u8, 158#u8, 20#u8, 164#u8, 36#u8,
      198#u8, 84#u8, 213#u8
      ],
    Array.make 12#usize [
      54#u8, 99#u8, 239#u8, 194#u8, 29#u8, 8#u8, 171#u8, 53#u8, 57#u8, 74#u8,
      232#u8, 64#u8
      ],
    Array.make 12#usize [
      18#u8, 31#u8, 213#u8, 78#u8, 16#u8, 59#u8, 235#u8, 255#u8, 140#u8, 27#u8,
      157#u8, 50#u8
      ],
    Array.make 12#usize [
      14#u8, 84#u8, 117#u8, 160#u8, 154#u8, 205#u8, 170#u8, 246#u8, 243#u8,
      197#u8, 218#u8, 96#u8
      ],
    Array.make 12#usize [
      243#u8, 67#u8, 156#u8, 174#u8, 179#u8, 209#u8, 247#u8, 162#u8, 139#u8,
      232#u8, 61#u8, 43#u8
      ],
    Array.make 12#usize [
      81#u8, 177#u8, 237#u8, 236#u8, 189#u8, 12#u8, 225#u8, 13#u8, 176#u8,
      188#u8, 93#u8, 80#u8
      ],
    Array.make 12#usize [
      198#u8, 37#u8, 64#u8, 125#u8, 131#u8, 171#u8, 114#u8, 141#u8, 99#u8,
      159#u8, 32#u8, 179#u8
      ],
    Array.make 12#usize [
      66#u8, 175#u8, 61#u8, 163#u8, 8#u8, 38#u8, 15#u8, 243#u8, 111#u8, 64#u8,
      43#u8, 120#u8
      ],
    Array.make 12#usize [
      62#u8, 35#u8, 195#u8, 105#u8, 77#u8, 52#u8, 180#u8, 134#u8, 182#u8,
      250#u8, 240#u8, 103#u8
      ],
    Array.make 12#usize [
      227#u8, 88#u8, 21#u8, 240#u8, 212#u8, 10#u8, 132#u8, 70#u8, 130#u8,
      58#u8, 73#u8, 68#u8
      ],
    Array.make 12#usize [
      168#u8, 182#u8, 50#u8, 249#u8, 211#u8, 115#u8, 242#u8, 7#u8, 117#u8,
      47#u8, 158#u8, 217#u8
      ],
    Array.make 12#usize [
      145#u8, 128#u8, 194#u8, 154#u8, 204#u8, 53#u8, 141#u8, 197#u8, 64#u8,
      97#u8, 77#u8, 102#u8
      ],
    Array.make 12#usize [
      134#u8, 142#u8, 210#u8, 206#u8, 4#u8, 46#u8, 14#u8, 101#u8, 21#u8, 16#u8,
      184#u8, 56#u8
      ],
    Array.make 12#usize [
      139#u8, 223#u8, 22#u8, 127#u8, 171#u8, 15#u8, 168#u8, 137#u8, 210#u8,
      179#u8, 83#u8, 85#u8
      ],
    Array.make 12#usize [
      121#u8, 157#u8, 96#u8, 208#u8, 106#u8, 199#u8, 207#u8, 42#u8, 174#u8,
      131#u8, 89#u8, 36#u8
      ],
    Array.make 12#usize [
      222#u8, 126#u8, 174#u8, 136#u8, 228#u8, 162#u8, 119#u8, 218#u8, 43#u8,
      77#u8, 6#u8, 242#u8
      ],
    Array.make 12#usize [
      74#u8, 239#u8, 47#u8, 8#u8, 102#u8, 57#u8, 99#u8, 64#u8, 29#u8, 211#u8,
      53#u8, 54#u8
      ],
    Array.make 12#usize [
      207#u8, 100#u8, 146#u8, 215#u8, 2#u8, 133#u8, 200#u8, 63#u8, 181#u8,
      4#u8, 17#u8, 139#u8
      ],
    Array.make 12#usize [
      69#u8, 186#u8, 43#u8, 169#u8, 216#u8, 41#u8, 35#u8, 183#u8, 127#u8,
      106#u8, 28#u8, 45#u8
      ],
    Array.make 12#usize [
      202#u8, 117#u8, 163#u8, 205#u8, 53#u8, 243#u8, 137#u8, 96#u8, 120#u8,
      102#u8, 242#u8, 67#u8
      ],
    Array.make 12#usize [
      70#u8, 191#u8, 187#u8, 184#u8, 114#u8, 168#u8, 126#u8, 173#u8, 59#u8,
      216#u8, 90#u8, 182#u8
      ],
    Array.make 12#usize [
      203#u8, 116#u8, 29#u8, 204#u8, 51#u8, 74#u8, 159#u8, 97#u8, 211#u8,
      114#u8, 145#u8, 239#u8
      ],
    Array.make 12#usize [
      176#u8, 237#u8, 80#u8, 12#u8, 1#u8, 176#u8, 237#u8, 80#u8, 12#u8, 1#u8,
      176#u8, 237#u8
      ],
    Array.make 12#usize [
      153#u8, 192#u8, 249#u8, 49#u8, 108#u8, 7#u8, 226#u8, 118#u8, 217#u8,
      151#u8, 31#u8, 21#u8
      ],
    Array.make 12#usize [
      119#u8, 201#u8, 181#u8, 112#u8, 151#u8, 252#u8, 86#u8, 220#u8, 52#u8,
      148#u8, 101#u8, 22#u8
      ],
    Array.make 12#usize [
      45#u8, 61#u8, 219#u8, 38#u8, 57#u8, 111#u8, 210#u8, 120#u8, 247#u8,
      54#u8, 223#u8, 146#u8
      ],
    Array.make 12#usize [
      27#u8, 94#u8, 179#u8, 228#u8, 148#u8, 232#u8, 32#u8, 77#u8, 53#u8,
      145#u8, 159#u8, 29#u8
      ]
    ]
/-- [gamgee::gamgee256::reed_solomon::T]
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 7:0-7:23 -/
@[global_simps, irreducible]
def gamgee256.reed_solomon.T : Result Std.Usize := gamgee256.params.DELTA
/-- [gamgee::gamgee256::reed_solomon::compute_z_polynomial]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_z_polynomial_loop0_loop0.body
  (syndromes : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    13#usize)) (Array Std.U16 13#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i1 ← j + 1#usize
    let sj1 ← Array.index_usize sigma i1
    let i2 ← i - 1#usize
    let i3 ← i2 - j
    let sj2 ← Array.index_usize syndromes i3
    let i4 ← gamgee256.gf.gf_mul sj1 sj2
    let i5 ← i + 1#usize
    let i6 ← Array.index_usize z i5
    let i7 ← lift (i6 ^^^ i4)
    let a ← Array.update z i5 i7
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::compute_z_polynomial]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 192:8-196:9 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_z_polynomial_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 24#usize)
  (sigma : Array Std.U16 13#usize) (z : Array Std.U16 13#usize) (i : Std.Usize)
  :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (iter1, z1) =>
      gamgee256.reed_solomon.compute_z_polynomial_loop0_loop0.body syndromes
      sigma i iter1 z1)
    (iter, z)
/-- [gamgee::gamgee256::reed_solomon::compute_z_polynomial]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_z_polynomial_loop0.body
  (syndromes : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize)
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    13#usize)) (Array Std.U16 13#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize syndromes i
    let i2 ← i + 1#usize
    let a ← Array.update z i2 i1
    let z1 ←
      gamgee256.reed_solomon.compute_z_polynomial_loop0_loop0
        { start := 0#usize, «end» := i } syndromes sigma a i
    let i3 ← i + 1#usize
    let i4 ← Array.index_usize sigma i3
    let i5 ← Array.index_usize z1 i3
    let i6 ← lift (i5 ^^^ i4)
    let a1 ← Array.update z1 i3 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee256::reed_solomon::compute_z_polynomial]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 190:4-198:5 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_z_polynomial_loop0
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 24#usize)
  (sigma : Array Std.U16 13#usize) (z : Array Std.U16 13#usize) :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (iter1, z1) => gamgee256.reed_solomon.compute_z_polynomial_loop0.body
      syndromes sigma iter1 z1)
    (iter, z)
/-- [gamgee::gamgee256::reed_solomon::compute_z_polynomial]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 187:0-200:1 -/
def gamgee256.reed_solomon.compute_z_polynomial
  (syndromes : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize) :
  Result (Array Std.U16 13#usize)
  := do
  let z := Array.repeat 13#usize 0#u16
  let a ← Array.update z 0#usize 1#u16
  let i ← gamgee256.reed_solomon.T
  gamgee256.reed_solomon.compute_z_polynomial_loop0
    { start := 0#usize, «end» := i } syndromes sigma a
/-- [gamgee::gamgee256::reed_solomon::is_zero]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 22:0-27:1 -/
def gamgee256.reed_solomon.is_zero (x : Std.U8) : Result Std.U8 := do
  let t ← lift (UScalar.cast .U16 x)
  let i ← lift (core.num.U16.wrapping_sub 0#u16 t)
  let t1 ← lift (t ||| i)
  let i1 ← t1 >>> 8#i32
  let i2 ← lift (i1 ^^^ 1#u16)
  let t2 ← lift (i2 &&& 1#u16)
  let i3 ← ct.barrier core.marker.CopyU16 t2
  ok (UScalar.cast .U8 i3)
/-- [gamgee::gamgee256::gf::gf_square]: loop body 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop_body]
def gamgee256.gf.gf_square_loop.body
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done s)
  | some i =>
    let b1 ← b <<< 1#i32
    let i1 ← 2#u32 * i
    let i2 ← 1#u32 <<< i1
    let i3 ← lift (b1 &&& i2)
    let s1 ← lift (s ^^^ i3)
    ok (cont (iter1, b1, s1))
/-- [gamgee::gamgee256::gf::gf_square]: loop 0:
    Source: 'src/gamgee256/../generic/gf.rs', lines 82:4-85:5 -/
@[rust_loop]
def gamgee256.gf.gf_square_loop
  (iter : core.ops.range.Range Std.U32) (b : Std.U32) (s : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, b1, s1) => gamgee256.gf.gf_square_loop.body iter1 b1 s1)
    (iter, b, s)
/-- [gamgee::gamgee256::gf::gf_square]:
    Source: 'src/gamgee256/../generic/gf.rs', lines 79:0-87:1 -/
def gamgee256.gf.gf_square (a : Std.U16) : Result Std.U16 := do
  let b ← lift (UScalar.cast .U32 a)
  let s ← lift (b &&& 1#u32)
  let s1 ←
    gamgee256.gf.gf_square_loop
      { start := 1#u32, «end» := gamgee256.gf.GF_M } b s
  let i ← lift (UScalar.cast .U16 s1)
  gamgee256.gf.gf_reduce i
/-- [gamgee::gamgee256::gf::gf_inverse]:
    Source: 'src/gamgee256/../generic/gf.rs', lines 90:0-102:1 -/
def gamgee256.gf.gf_inverse (a : Std.U16) : Result Std.U16 := do
  let inv ← gamgee256.gf.gf_square a
  let tmp1 ← gamgee256.gf.gf_mul inv a
  let inv1 ← gamgee256.gf.gf_square inv
  let tmp2 ← gamgee256.gf.gf_mul inv1 tmp1
  let tmp11 ← gamgee256.gf.gf_mul inv1 tmp2
  let inv2 ← gamgee256.gf.gf_mul tmp11 inv1
  let inv3 ← gamgee256.gf.gf_square inv2
  let inv4 ← gamgee256.gf.gf_square inv3
  let inv5 ← gamgee256.gf.gf_square inv4
  let inv6 ← gamgee256.gf.gf_mul inv5 tmp2
  gamgee256.gf.gf_square inv6
/-- [gamgee::gamgee256::reed_solomon::batch_inverse]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.batch_inverse_loop0.body
  (a : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  («prefix» : Array Std.U8 32#usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × Std.U8) ((Array Std.U8 32#usize) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («prefix», acc))
  | some i =>
    let i1 ← Array.index_usize a i
    let a_is_zero ← gamgee256.reed_solomon.is_zero i1
    let safe_a ← lift (i1 ||| a_is_zero)
    let a1 ← Array.update «prefix» i acc
    let i2 ← lift (UScalar.cast .U16 acc)
    let i3 ← lift (UScalar.cast .U16 safe_a)
    let i4 ← gamgee256.gf.gf_mul i2 i3
    let acc1 ← lift (UScalar.cast .U8 i4)
    ok (cont (iter1, a1, acc1))
/-- [gamgee::gamgee256::reed_solomon::batch_inverse]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 163:4-168:5 -/
@[rust_loop]
def gamgee256.reed_solomon.batch_inverse_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  («prefix» : Array Std.U8 32#usize) (acc : Std.U8) :
  Result ((Array Std.U8 32#usize) × Std.U8)
  := do
  loop
    (fun (iter1, prefix1, acc1) =>
      gamgee256.reed_solomon.batch_inverse_loop0.body a iter1 prefix1 acc1)
    (iter, «prefix», acc)
/-- [gamgee::gamgee256::reed_solomon::batch_inverse]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.batch_inverse_loop1.body
  (a : Array Std.U8 32#usize) («prefix» : Array Std.U8 32#usize)
  (inv_all : Std.U8) (inv : Array Std.U8 32#usize) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 32#usize) × Std.U8 × Std.Usize) (Array
    Std.U8 32#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize a i1
    let a_is_zero ← gamgee256.reed_solomon.is_zero i2
    let safe_a ← lift (i2 ||| a_is_zero)
    let i3 ← Array.index_usize «prefix» i1
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← lift (UScalar.cast .U16 suffix)
    let i6 ← gamgee256.gf.gf_mul i4 i5
    let prod_except_i ← lift (UScalar.cast .U8 i6)
    let i7 ← lift (UScalar.cast .U16 prod_except_i)
    let i8 ← lift (UScalar.cast .U16 inv_all)
    let i9 ← gamgee256.gf.gf_mul i7 i8
    let i10 ← lift (UScalar.cast .U8 i9)
    let a1 ← Array.update inv i1 i10
    let i11 ← lift (UScalar.cast .U16 suffix)
    let i12 ← lift (UScalar.cast .U16 safe_a)
    let i13 ← gamgee256.gf.gf_mul i11 i12
    let suffix1 ← lift (UScalar.cast .U8 i13)
    ok (cont (a1, suffix1, i1))
  else ok (done inv)
/-- [gamgee::gamgee256::reed_solomon::batch_inverse]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 173:4-181:5 -/
@[rust_loop]
def gamgee256.reed_solomon.batch_inverse_loop1
  (a : Array Std.U8 32#usize) (inv : Array Std.U8 32#usize)
  («prefix» : Array Std.U8 32#usize) (inv_all : Std.U8) (suffix : Std.U8)
  (i : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (inv1, suffix1, i1) => gamgee256.reed_solomon.batch_inverse_loop1.body
      a «prefix» inv_all inv1 suffix1 i1)
    (inv, suffix, i)
/-- [gamgee::gamgee256::reed_solomon::batch_inverse]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 158:0-184:1 -/
def gamgee256.reed_solomon.batch_inverse
  (a : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) := do
  let inv := Array.repeat 32#usize 0#u8
  let «prefix» := Array.repeat 32#usize 0#u8
  let (prefix1, acc) ←
    gamgee256.reed_solomon.batch_inverse_loop0
      { start := 0#usize, «end» := gamgee256.params.K } a «prefix» 1#u8
  let i ← lift (UScalar.cast .U16 acc)
  let i1 ← gamgee256.gf.gf_inverse i
  let inv_all ← lift (UScalar.cast .U8 i1)
  let inv1 ←
    gamgee256.reed_solomon.batch_inverse_loop1 a inv prefix1 inv_all 1#u8
      gamgee256.params.K
  let _ ← ct.zeroize_u8 prefix1
  ok inv1
/-- [gamgee::gamgee256::reed_solomon::evaluate_poly_at_powers]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.evaluate_poly_at_powers_loop.body
  (poly : Array Std.U16 13#usize) (beta_inv_pows : Array Std.U8 12#usize)
  (iter : core.ops.range.RangeInclusive Std.Usize) (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) × Std.U16)
    Std.U16)
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j - 1#usize
    let i1 ← Array.index_usize beta_inv_pows i
    let beta_j ← lift (UScalar.cast .U16 i1)
    let i2 ← Array.index_usize poly j
    let i3 ← gamgee256.gf.gf_mul i2 beta_j
    let out1 ← lift (out ^^^ i3)
    ok (cont (iter1, out1))
/-- [gamgee::gamgee256::reed_solomon::evaluate_poly_at_powers]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 140:4-143:5 -/
@[rust_loop]
def gamgee256.reed_solomon.evaluate_poly_at_powers_loop
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (poly : Array Std.U16 13#usize) (beta_inv_pows : Array Std.U8 12#usize)
  (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) =>
      gamgee256.reed_solomon.evaluate_poly_at_powers_loop.body poly
      beta_inv_pows iter1 out1)
    (iter, out)
/-- [gamgee::gamgee256::reed_solomon::evaluate_poly_at_powers]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 138:0-145:1 -/
def gamgee256.reed_solomon.evaluate_poly_at_powers
  (poly : Array Std.U16 13#usize) (beta_inv_pows : Array Std.U8 12#usize) :
  Result Std.U16
  := do
  let out ← Array.index_usize poly 0#usize
  let i ← gamgee256.reed_solomon.T
  let iter ← core.ops.range.RangeInclusive.new 1#usize i
  gamgee256.reed_solomon.evaluate_poly_at_powers_loop iter poly beta_inv_pows
    out
/-- [gamgee::gamgee256::reed_solomon::make_nonzero_mask]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 15:0-18:1 -/
def gamgee256.reed_solomon.make_nonzero_mask
  (x : Std.U16) : Result Std.U16 := do
  let i ← lift (core.num.U16.wrapping_sub 0#u16 x)
  let i1 ← lift (x ^^^ i)
  let i2 ← i1 >>> 15#i32
  let mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
  ct.barrier core.marker.CopyU16 mask
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.correct_errors_loop0.body
  (sigma : Array Std.U16 13#usize) (sigma_odd : Array Std.U16 13#usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 13#usize) × Std.Usize) (Array Std.U16
    13#usize))
  := do
  let i1 ← gamgee256.reed_solomon.T
  if i <= i1
  then
    let i2 ← Array.index_usize sigma i
    let a ← Array.update sigma_odd i i2
    let i3 ← i + 2#usize
    ok (cont (a, i3))
  else ok (done sigma_odd)
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 214:4-217:5 -/
@[rust_loop]
def gamgee256.reed_solomon.correct_errors_loop0
  (sigma : Array Std.U16 13#usize) (sigma_odd : Array Std.U16 13#usize)
  (i : Std.Usize) :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (sigma_odd1, i1) => gamgee256.reed_solomon.correct_errors_loop0.body
      sigma sigma_odd1 i1)
    (sigma_odd, i)
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.correct_errors_loop1.body
  (z : Array Std.U16 13#usize) (sigma_odd : Array Std.U16 13#usize)
  (iter : core.ops.range.Range Std.Usize)
  (numerator_array : Array Std.U8 32#usize)
  (denominator_array : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numerator_array, denominator_array))
  | some i =>
    let a ← Array.index_usize gamgee256.params.EVAL_ALPHA_POW i
    let i1 ← gamgee256.reed_solomon.evaluate_poly_at_powers z a
    let i2 ← lift (UScalar.cast .U8 i1)
    let a1 ← Array.update numerator_array i i2
    let i3 ← gamgee256.reed_solomon.evaluate_poly_at_powers sigma_odd a
    let i4 ← lift (UScalar.cast .U8 i3)
    let a2 ← Array.update denominator_array i i4
    ok (cont (iter1, a1, a2))
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 221:4-224:5 -/
@[rust_loop]
def gamgee256.reed_solomon.correct_errors_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U16 13#usize)
  (sigma_odd : Array Std.U16 13#usize)
  (numerator_array : Array Std.U8 32#usize)
  (denominator_array : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, numerator_array1, denominator_array1) =>
      gamgee256.reed_solomon.correct_errors_loop1.body z sigma_odd iter1
      numerator_array1 denominator_array1)
    (iter, numerator_array, denominator_array)
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.correct_errors_loop2.body
  (cdw_bytes : Array Std.U8 56#usize) (error_positions : Array Std.U8 32#usize)
  (numerator_array : Array Std.U8 32#usize)
  (denominator_array : Array Std.U8 32#usize)
  (inverse_denominator_array : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (message : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let i1 ← Array.index_usize error_positions i
    let i2 ← lift (UScalar.cast .U16 i1)
    let has_error ← gamgee256.reed_solomon.make_nonzero_mask i2
    let i3 ← Array.index_usize denominator_array i
    let i4 ← lift (UScalar.cast .U16 i3)
    let den_nonzero ← gamgee256.reed_solomon.make_nonzero_mask i4
    let valid ← lift (has_error &&& den_nonzero)
    let i5 ← Array.index_usize numerator_array i
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← Array.index_usize inverse_denominator_array i
    let i8 ← lift (UScalar.cast .U16 i7)
    let i9 ← gamgee256.gf.gf_mul i6 i8
    let mag ← lift (UScalar.cast .U8 i9)
    let i10 ← lift (UScalar.cast .U8 valid)
    let corr ← lift (i10 &&& mag)
    let i11 ← gamgee256.params.N1 - gamgee256.params.K
    let i12 ← i + i11
    let i13 ← Array.index_usize cdw_bytes i12
    let i14 ← lift (i13 ^^^ corr)
    let a ← Array.update message i i14
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::correct_errors]: loop 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 228:4-236:5 -/
@[rust_loop]
def gamgee256.reed_solomon.correct_errors_loop2
  (iter : core.ops.range.Range Std.Usize) (cdw_bytes : Array Std.U8 56#usize)
  (error_positions : Array Std.U8 32#usize) (message : Array Std.U8 32#usize)
  (numerator_array : Array Std.U8 32#usize)
  (denominator_array : Array Std.U8 32#usize)
  (inverse_denominator_array : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, message1) => gamgee256.reed_solomon.correct_errors_loop2.body
      cdw_bytes error_positions numerator_array denominator_array
      inverse_denominator_array iter1 message1)
    (iter, message)
/-- [gamgee::gamgee256::reed_solomon::correct_errors]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 203:0-244:1 -/
def gamgee256.reed_solomon.correct_errors
  (cdw_bytes : Array Std.U8 56#usize) (syndromes : Array Std.U16 24#usize)
  (sigma : Array Std.U16 13#usize) (error_positions : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let message := Array.repeat 32#usize 0#u8
  let z ← gamgee256.reed_solomon.compute_z_polynomial syndromes sigma
  let sigma_odd := Array.repeat 13#usize 0#u16
  let sigma_odd1 ←
    gamgee256.reed_solomon.correct_errors_loop0 sigma sigma_odd 1#usize
  let numerator_array := Array.repeat 32#usize 0#u8
  let denominator_array := Array.repeat 32#usize 0#u8
  let (numerator_array1, denominator_array1) ←
    gamgee256.reed_solomon.correct_errors_loop1
      { start := 0#usize, «end» := gamgee256.params.K } z sigma_odd1
      numerator_array denominator_array
  let inverse_denominator_array ←
    gamgee256.reed_solomon.batch_inverse denominator_array1
  let message1 ←
    gamgee256.reed_solomon.correct_errors_loop2
      { start := 0#usize, «end» := gamgee256.params.K } cdw_bytes
      error_positions message numerator_array1 denominator_array1
      inverse_denominator_array
  let _ ← ct.zeroize_u16 z
  let _ ← ct.zeroize_u16 sigma_odd1
  let _ ← ct.zeroize_u8 numerator_array1
  let _ ← ct.zeroize_u8 denominator_array1
  let _ ← ct.zeroize_u8 inverse_denominator_array
  ok message1
/-- [gamgee::gamgee256::reed_solomon::compute_error_positions]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_error_positions_loop.body
  (sigma : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (error_positions : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done error_positions)
  | some i =>
    let a ← Array.index_usize gamgee256.params.EVAL_ALPHA_POW i
    let val ← gamgee256.reed_solomon.evaluate_poly_at_powers sigma a
    let i1 ← lift (val &&& 255#u16)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← gamgee256.reed_solomon.is_zero i2
    let a1 ← Array.update error_positions i i3
    ok (cont (iter1, a1))
/-- [gamgee::gamgee256::reed_solomon::compute_error_positions]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 150:4-153:5 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_error_positions_loop
  (iter : core.ops.range.Range Std.Usize) (sigma : Array Std.U16 13#usize)
  (error_positions : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, error_positions1) =>
      gamgee256.reed_solomon.compute_error_positions_loop.body sigma iter1
      error_positions1)
    (iter, error_positions)
/-- [gamgee::gamgee256::reed_solomon::compute_error_positions]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 148:0-155:1 -/
def gamgee256.reed_solomon.compute_error_positions
  (sigma : Array Std.U16 13#usize) : Result (Array Std.U8 32#usize) := do
  let error_positions := Array.repeat 32#usize 0#u8
  gamgee256.reed_solomon.compute_error_positions_loop
    { start := 0#usize, «end» := gamgee256.params.K } sigma error_positions
/-- [gamgee::gamgee256::reed_solomon::sigma_update]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.sigma_update_loop.body
  (x_sigma_rho : Array Std.U16 13#usize) (d : Std.U16) (lim : Std.Usize)
  (sigma : Array Std.U16 13#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 13#usize) × Std.Usize) (Array Std.U16
    13#usize))
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize x_sigma_rho i
    let i2 ← gamgee256.gf.gf_mul d i1
    let i3 ← Array.index_usize sigma i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update sigma i i4
    let i5 ← i + 1#usize
    ok (cont (a, i5))
  else ok (done sigma)
/-- [gamgee::gamgee256::reed_solomon::sigma_update]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 41:4-44:5 -/
@[rust_loop]
def gamgee256.reed_solomon.sigma_update_loop
  (sigma : Array Std.U16 13#usize) (x_sigma_rho : Array Std.U16 13#usize)
  (d : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (sigma1, i1) => gamgee256.reed_solomon.sigma_update_loop.body
      x_sigma_rho d lim sigma1 i1)
    (sigma, i)
/-- [gamgee::gamgee256::reed_solomon::sigma_update]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 39:0-45:1 -/
@[reducible]
def gamgee256.reed_solomon.sigma_update
  (sigma : Array Std.U16 13#usize) (x_sigma_rho : Array Std.U16 13#usize)
  (d : Std.U16) (lim : Std.Usize) :
  Result (Array Std.U16 13#usize)
  := do
  gamgee256.reed_solomon.sigma_update_loop sigma x_sigma_rho d lim 1#usize
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
  (sigma_mu : Array Std.U16 13#usize) (promote_mask : Std.U16)
  (x_sigma_rho : Array Std.U16 13#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U16 13#usize) × Std.Usize) (Array Std.U16
    13#usize))
  := do
  if i >= 1#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize sigma_mu i1
    let i3 ← lift (promote_mask &&& i2)
    let i4 ← lift (~~~ promote_mask)
    let i5 ← Array.index_usize x_sigma_rho i1
    let i6 ← lift (i4 &&& i5)
    let i7 ← lift (i3 ^^^ i6)
    let a ← Array.update x_sigma_rho i i7
    ok (cont (a, i1))
  else ok (done x_sigma_rho)
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 113:8-116:9 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop0
  (x_sigma_rho : Array Std.U16 13#usize) (sigma_mu : Array Std.U16 13#usize)
  (promote_mask : Std.U16) (i : Std.Usize) :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (x_sigma_rho1, i1) =>
      gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop0.body
      sigma_mu promote_mask x_sigma_rho1 i1)
    (x_sigma_rho, i)
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
  (syndrome : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize)
  (mu : Std.U16) (lim : Std.Usize) (d_mu : Std.U16) (i : Std.Usize) :
  Result (ControlFlow (Std.U16 × Std.Usize) Std.U16)
  := do
  if i <= lim
  then
    let i1 ← Array.index_usize sigma i
    let i2 ← lift (UScalar.cast .Usize mu)
    let i3 ← i2 + 1#usize
    let i4 ← i3 - i
    let i5 ← Array.index_usize syndrome i4
    let i6 ← gamgee256.gf.gf_mul i1 i5
    let d_mu1 ← lift (d_mu ^^^ i6)
    let i7 ← i + 1#usize
    ok (cont (d_mu1, i7))
  else ok (done d_mu)
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop 2:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 126:12-129:13 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop1
  (syndrome : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize)
  (d_mu : Std.U16) (mu : Std.U16) (lim : Std.Usize) (i : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (d_mu1, i1) =>
      gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop1.body
      syndrome sigma mu lim d_mu1 i1)
    (d_mu, i)
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0.body
  (i : Std.Usize) (syndrome : Array Std.U16 24#usize)
  (iter : core.ops.range.Range Std.U16) (sigma : Array Std.U16 13#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 13#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Array Std.U16
    13#usize) × Std.U16 × (Array Std.U16 13#usize) × Std.U16 × Std.U16 ×
    Std.U16 × Std.U16) ((Array Std.U16 13#usize) × (Array Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (sigma, x_sigma_rho))
  | some mu =>
    let i1 ← lift (core.num.U16.wrapping_sub 0#u16 d_mu)
    let i2 ← i1 >>> 15#i32
    let d_nonzero_mask ← lift (core.num.U16.wrapping_sub 0#u16 i2)
    let i3 ← gamgee256.gf.gf_inverse d_rho
    let d_mu_over_d_rho ← gamgee256.gf.gf_mul d_mu i3
    let i4 ← lift (UScalar.cast .Usize mu)
    let i5 ← i4 + 1#usize
    let lim ←
      if i5 < i
      then do
           let i6 ← lift (UScalar.cast .Usize mu)
           i6 + 1#usize
      else ok i
    let sigma1 ←
      gamgee256.reed_solomon.sigma_update sigma x_sigma_rho d_mu_over_d_rho lim
    let i6 ← lift (core.num.U16.wrapping_sub mu rho)
    let deg_x_sigma_rho ← lift (core.num.U16.wrapping_add i6 deg_sigma_rho)
    let i7 ← lift (core.num.U16.wrapping_sub deg_sigma deg_x_sigma_rho)
    let i8 ← i7 >>> 15#i32
    let deg_would_grow_mask ← lift (core.num.U16.wrapping_sub 0#u16 i8)
    let i9 ← lift (d_nonzero_mask &&& deg_would_grow_mask)
    let promote_mask ← ct.barrier core.marker.CopyU16 i9
    let i10 ← lift (deg_x_sigma_rho ^^^ deg_sigma)
    let i11 ← lift (promote_mask &&& i10)
    let deg_sigma1 ← lift (deg_sigma ^^^ i11)
    let x_sigma_rho1 ←
      gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop0
        x_sigma_rho sigma promote_mask i
    let _ ← ct.zeroize_u16 sigma
    let i12 ← lift (deg_sigma ^^^ deg_sigma_rho)
    let i13 ← lift (promote_mask &&& i12)
    let deg_sigma_rho1 ← lift (deg_sigma_rho ^^^ i13)
    let i14 ← lift (mu ^^^ rho)
    let i15 ← lift (promote_mask &&& i14)
    let rho1 ← lift (rho ^^^ i15)
    let i16 ← lift (d_mu ^^^ d_rho)
    let i17 ← lift (promote_mask &&& i16)
    let d_rho1 ← lift (d_rho ^^^ i17)
    let i18 ← lift (UScalar.cast .Usize mu)
    let i19 ← i18 + 1#usize
    let i20 ← 2#usize * i
    if i19 < i20
    then
      let i21 ← lift (UScalar.cast .Usize mu)
      let i22 ← i21 + 1#usize
      let d_mu1 ← Array.index_usize syndrome i22
      let i23 ← lift (UScalar.cast .Usize mu)
      let i24 ← i23 + 1#usize
      let lim1 ←
        if i24 < i
        then do
             let i25 ← lift (UScalar.cast .Usize mu)
             i25 + 1#usize
        else ok i
      let d_mu2 ←
        gamgee256.reed_solomon.compute_error_locator_polynomial_loop0_loop1
          syndrome sigma1 d_mu1 mu lim1 1#usize
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu2))
    else
      ok (cont (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
        d_rho1, d_mu))
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 93:4-131:5 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_error_locator_polynomial_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.U16)
  (syndrome : Array Std.U16 24#usize) (sigma : Array Std.U16 13#usize)
  (deg_sigma : Std.U16) (x_sigma_rho : Array Std.U16 13#usize)
  (deg_sigma_rho : Std.U16) (rho : Std.U16) (d_rho : Std.U16) (d_mu : Std.U16)
  :
  Result ((Array Std.U16 13#usize) × (Array Std.U16 13#usize))
  := do
  loop
    (fun (iter1, sigma1, deg_sigma1, x_sigma_rho1, deg_sigma_rho1, rho1,
      d_rho1, d_mu1) =>
      gamgee256.reed_solomon.compute_error_locator_polynomial_loop0.body i
      syndrome iter1 sigma1 deg_sigma1 x_sigma_rho1 deg_sigma_rho1 rho1 d_rho1
      d_mu1)
    (iter, sigma, deg_sigma, x_sigma_rho, deg_sigma_rho, rho, d_rho, d_mu)
/-- [gamgee::gamgee256::reed_solomon::compute_error_locator_polynomial]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 82:0-135:1 -/
def gamgee256.reed_solomon.compute_error_locator_polynomial
  (syndrome : Array Std.U16 24#usize) : Result (Array Std.U16 13#usize) := do
  let sigma := Array.repeat 13#usize 0#u16
  let x_sigma_rho := Array.repeat 13#usize 0#u16
  let a ← Array.update x_sigma_rho 1#usize 1#u16
  let d_mu ← Array.index_usize syndrome 0#usize
  let a1 ← Array.update sigma 0#usize 1#u16
  let i ← gamgee256.reed_solomon.T
  let i1 ← 2#usize * i
  let i2 ← lift (UScalar.cast .U16 i1)
  let (sigma1, x_sigma_rho1) ←
    gamgee256.reed_solomon.compute_error_locator_polynomial_loop0 i
      { start := 0#u16, «end» := i2 } syndrome a1 0#u16 a 0#u16 65535#u16
      1#u16 d_mu
  let _ ← ct.zeroize_u16 x_sigma_rho1
  ok sigma1
/-- [gamgee::gamgee256::params::ALPHA_IJ_POW]
    Source: 'src/gamgee256/params.rs', lines 41:0-66:2
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.ALPHA_IJ_POW : Array (Array Std.U8 55#usize) 24#usize :=
  Array.make 24#usize [
    Array.make 55#usize [
      3#u8, 5#u8, 15#u8, 17#u8, 51#u8, 85#u8, 255#u8, 26#u8, 46#u8, 114#u8,
      150#u8, 161#u8, 248#u8, 19#u8, 53#u8, 95#u8, 225#u8, 56#u8, 72#u8,
      216#u8, 115#u8, 149#u8, 164#u8, 247#u8, 2#u8, 6#u8, 10#u8, 30#u8, 34#u8,
      102#u8, 170#u8, 229#u8, 52#u8, 92#u8, 228#u8, 55#u8, 89#u8, 235#u8,
      38#u8, 106#u8, 190#u8, 217#u8, 112#u8, 144#u8, 171#u8, 230#u8, 49#u8,
      83#u8, 245#u8, 4#u8, 12#u8, 20#u8, 60#u8, 68#u8, 204#u8
      ],
    Array.make 55#usize [
      5#u8, 17#u8, 85#u8, 26#u8, 114#u8, 161#u8, 19#u8, 95#u8, 56#u8, 216#u8,
      149#u8, 247#u8, 6#u8, 30#u8, 102#u8, 229#u8, 92#u8, 55#u8, 235#u8,
      106#u8, 217#u8, 144#u8, 230#u8, 83#u8, 4#u8, 20#u8, 68#u8, 79#u8, 104#u8,
      211#u8, 178#u8, 76#u8, 103#u8, 224#u8, 77#u8, 98#u8, 241#u8, 24#u8,
      120#u8, 131#u8, 185#u8, 107#u8, 220#u8, 129#u8, 179#u8, 73#u8, 118#u8,
      181#u8, 87#u8, 16#u8, 80#u8, 11#u8, 39#u8, 187#u8, 97#u8
      ],
    Array.make 55#usize [
      15#u8, 85#u8, 46#u8, 161#u8, 53#u8, 56#u8, 115#u8, 247#u8, 10#u8, 102#u8,
      52#u8, 55#u8, 38#u8, 217#u8, 171#u8, 83#u8, 12#u8, 68#u8, 209#u8, 211#u8,
      205#u8, 103#u8, 59#u8, 98#u8, 8#u8, 120#u8, 158#u8, 107#u8, 127#u8,
      179#u8, 219#u8, 181#u8, 249#u8, 80#u8, 29#u8, 187#u8, 163#u8, 43#u8,
      146#u8, 47#u8, 174#u8, 96#u8, 22#u8, 210#u8, 194#u8, 50#u8, 21#u8,
      195#u8, 61#u8, 64#u8, 237#u8, 156#u8, 117#u8, 213#u8, 239#u8
      ],
    Array.make 55#usize [
      17#u8, 26#u8, 161#u8, 95#u8, 216#u8, 247#u8, 30#u8, 229#u8, 55#u8,
      106#u8, 144#u8, 83#u8, 20#u8, 79#u8, 211#u8, 76#u8, 224#u8, 98#u8, 24#u8,
      131#u8, 107#u8, 129#u8, 73#u8, 181#u8, 16#u8, 11#u8, 187#u8, 254#u8,
      135#u8, 47#u8, 233#u8, 251#u8, 210#u8, 93#u8, 250#u8, 195#u8, 71#u8,
      91#u8, 156#u8, 159#u8, 172#u8, 130#u8, 122#u8, 155#u8, 232#u8, 234#u8,
      200#u8, 252#u8, 165#u8, 27#u8, 176#u8, 69#u8, 121#u8, 168#u8, 198#u8
      ],
    Array.make 55#usize [
      51#u8, 114#u8, 53#u8, 216#u8, 2#u8, 102#u8, 228#u8, 106#u8, 171#u8, 4#u8,
      204#u8, 211#u8, 212#u8, 77#u8, 8#u8, 131#u8, 189#u8, 179#u8, 154#u8,
      16#u8, 29#u8, 97#u8, 125#u8, 47#u8, 32#u8, 58#u8, 194#u8, 250#u8, 94#u8,
      64#u8, 116#u8, 159#u8, 239#u8, 188#u8, 128#u8, 232#u8, 37#u8, 197#u8,
      99#u8, 27#u8, 203#u8, 74#u8, 145#u8, 198#u8, 54#u8, 141#u8, 148#u8,
      57#u8, 151#u8, 108#u8, 1#u8, 51#u8, 114#u8, 53#u8, 216#u8
      ],
    Array.make 55#usize [
      85#u8, 161#u8, 56#u8, 247#u8, 102#u8, 55#u8, 217#u8, 83#u8, 68#u8,
      211#u8, 103#u8, 98#u8, 120#u8, 107#u8, 179#u8, 181#u8, 80#u8, 187#u8,
      43#u8, 47#u8, 96#u8, 210#u8, 50#u8, 195#u8, 64#u8, 156#u8, 213#u8,
      130#u8, 137#u8, 232#u8, 111#u8, 252#u8, 7#u8, 176#u8, 74#u8, 168#u8,
      243#u8, 41#u8, 133#u8, 57#u8, 162#u8, 199#u8, 15#u8, 46#u8, 53#u8,
      115#u8, 10#u8, 52#u8, 38#u8, 171#u8, 12#u8, 209#u8, 205#u8, 59#u8, 8#u8
      ],
    Array.make 55#usize [
      255#u8, 19#u8, 115#u8, 30#u8, 228#u8, 217#u8, 245#u8, 79#u8, 205#u8,
      77#u8, 40#u8, 107#u8, 206#u8, 87#u8, 29#u8, 254#u8, 236#u8, 96#u8,
      109#u8, 250#u8, 61#u8, 44#u8, 186#u8, 130#u8, 128#u8, 101#u8, 67#u8,
      165#u8, 153#u8, 74#u8, 227#u8, 18#u8, 140#u8, 13#u8, 151#u8, 199#u8,
      17#u8, 150#u8, 56#u8, 2#u8, 229#u8, 38#u8, 230#u8, 60#u8, 211#u8, 169#u8,
      241#u8, 158#u8, 129#u8, 154#u8, 80#u8, 214#u8, 135#u8, 174#u8, 58#u8
      ],
    Array.make 55#usize [
      26#u8, 95#u8, 247#u8, 229#u8, 106#u8, 83#u8, 79#u8, 76#u8, 98#u8, 131#u8,
      129#u8, 181#u8, 11#u8, 254#u8, 47#u8, 251#u8, 93#u8, 195#u8, 91#u8,
      159#u8, 130#u8, 155#u8, 234#u8, 252#u8, 27#u8, 69#u8, 168#u8, 18#u8,
      143#u8, 57#u8, 28#u8, 3#u8, 46#u8, 225#u8, 2#u8, 52#u8, 190#u8, 245#u8,
      209#u8, 212#u8, 166#u8, 158#u8, 152#u8, 196#u8, 29#u8, 25#u8, 113#u8,
      22#u8, 231#u8, 94#u8, 237#u8, 186#u8, 157#u8, 182#u8, 37#u8
      ],
    Array.make 55#usize [
      46#u8, 56#u8, 10#u8, 55#u8, 171#u8, 68#u8, 205#u8, 98#u8, 158#u8, 179#u8,
      249#u8, 187#u8, 146#u8, 96#u8, 194#u8, 195#u8, 237#u8, 213#u8, 223#u8,
      232#u8, 67#u8, 7#u8, 202#u8, 168#u8, 54#u8, 133#u8, 124#u8, 199#u8,
      85#u8, 53#u8, 247#u8, 52#u8, 217#u8, 12#u8, 211#u8, 59#u8, 120#u8,
      127#u8, 181#u8, 29#u8, 43#u8, 174#u8, 210#u8, 21#u8, 64#u8, 117#u8,
      130#u8, 182#u8, 111#u8, 99#u8, 176#u8, 139#u8, 243#u8, 140#u8, 57#u8
      ],
    Array.make 55#usize [
      114#u8, 216#u8, 102#u8, 106#u8, 4#u8, 211#u8, 77#u8, 131#u8, 179#u8,
      16#u8, 97#u8, 47#u8, 58#u8, 250#u8, 64#u8, 159#u8, 188#u8, 232#u8,
      197#u8, 27#u8, 74#u8, 198#u8, 141#u8, 57#u8, 108#u8, 51#u8, 53#u8, 2#u8,
      228#u8, 171#u8, 204#u8, 212#u8, 8#u8, 189#u8, 154#u8, 29#u8, 125#u8,
      32#u8, 194#u8, 94#u8, 116#u8, 239#u8, 128#u8, 37#u8, 99#u8, 203#u8,
      145#u8, 54#u8, 148#u8, 151#u8, 1#u8, 114#u8, 216#u8, 102#u8, 106#u8
      ],
    Array.make 55#usize [
      150#u8, 149#u8, 52#u8, 144#u8, 204#u8, 103#u8, 40#u8, 129#u8, 249#u8,
      97#u8, 113#u8, 210#u8, 65#u8, 44#u8, 239#u8, 155#u8, 177#u8, 7#u8,
      207#u8, 198#u8, 140#u8, 221#u8, 82#u8, 46#u8, 216#u8, 170#u8, 217#u8,
      60#u8, 76#u8, 8#u8, 220#u8, 196#u8, 187#u8, 236#u8, 58#u8, 21#u8, 91#u8,
      100#u8, 137#u8, 37#u8, 165#u8, 202#u8, 62#u8, 123#u8, 57#u8, 180#u8,
      255#u8, 56#u8, 34#u8, 106#u8, 12#u8, 178#u8, 166#u8, 107#u8, 154#u8
      ],
    Array.make 55#usize [
      161#u8, 247#u8, 55#u8, 83#u8, 211#u8, 98#u8, 107#u8, 181#u8, 187#u8,
      47#u8, 210#u8, 195#u8, 156#u8, 130#u8, 232#u8, 252#u8, 176#u8, 168#u8,
      41#u8, 57#u8, 199#u8, 46#u8, 115#u8, 52#u8, 171#u8, 209#u8, 59#u8,
      158#u8, 219#u8, 29#u8, 146#u8, 22#u8, 21#u8, 237#u8, 239#u8, 182#u8,
      67#u8, 45#u8, 139#u8, 54#u8, 242#u8, 36#u8, 85#u8, 56#u8, 102#u8, 217#u8,
      68#u8, 103#u8, 120#u8, 179#u8, 80#u8, 43#u8, 96#u8, 50#u8, 64#u8
      ],
    Array.make 55#usize [
      248#u8, 6#u8, 38#u8, 20#u8, 212#u8, 120#u8, 206#u8, 11#u8, 146#u8, 58#u8,
      65#u8, 156#u8, 157#u8, 101#u8, 99#u8, 69#u8, 81#u8, 133#u8, 253#u8,
      51#u8, 56#u8, 170#u8, 144#u8, 209#u8, 77#u8, 208#u8, 181#u8, 214#u8,
      147#u8, 194#u8, 71#u8, 186#u8, 137#u8, 177#u8, 27#u8, 139#u8, 90#u8,
      23#u8, 199#u8, 114#u8, 164#u8, 55#u8, 245#u8, 178#u8, 8#u8, 129#u8,
      48#u8, 43#u8, 160#u8, 250#u8, 237#u8, 42#u8, 88#u8, 252#u8, 203#u8
      ],
    Array.make 55#usize [
      19#u8, 30#u8, 217#u8, 79#u8, 77#u8, 107#u8, 87#u8, 254#u8, 96#u8, 250#u8,
      44#u8, 130#u8, 101#u8, 165#u8, 74#u8, 18#u8, 13#u8, 199#u8, 150#u8, 2#u8,
      38#u8, 60#u8, 169#u8, 158#u8, 154#u8, 214#u8, 174#u8, 231#u8, 192#u8,
      239#u8, 88#u8, 31#u8, 202#u8, 81#u8, 148#u8, 36#u8, 26#u8, 149#u8, 55#u8,
      4#u8, 76#u8, 120#u8, 73#u8, 39#u8, 47#u8, 183#u8, 71#u8, 213#u8, 155#u8,
      197#u8, 176#u8, 62#u8, 143#u8, 162#u8, 51#u8
      ],
    Array.make 55#usize [
      53#u8, 102#u8, 171#u8, 211#u8, 8#u8, 179#u8, 29#u8, 47#u8, 194#u8, 64#u8,
      239#u8, 232#u8, 99#u8, 74#u8, 54#u8, 57#u8, 1#u8, 53#u8, 102#u8, 171#u8,
      211#u8, 8#u8, 179#u8, 29#u8, 47#u8, 194#u8, 64#u8, 239#u8, 232#u8, 99#u8,
      74#u8, 54#u8, 57#u8, 1#u8, 53#u8, 102#u8, 171#u8, 211#u8, 8#u8, 179#u8,
      29#u8, 47#u8, 194#u8, 64#u8, 239#u8, 232#u8, 99#u8, 74#u8, 54#u8, 57#u8,
      1#u8, 53#u8, 102#u8, 171#u8, 211#u8
      ],
    Array.make 55#usize [
      95#u8, 229#u8, 83#u8, 76#u8, 131#u8, 181#u8, 254#u8, 251#u8, 195#u8,
      159#u8, 155#u8, 252#u8, 69#u8, 18#u8, 57#u8, 3#u8, 225#u8, 52#u8, 245#u8,
      212#u8, 158#u8, 196#u8, 25#u8, 22#u8, 94#u8, 186#u8, 182#u8, 31#u8,
      207#u8, 54#u8, 75#u8, 5#u8, 56#u8, 92#u8, 4#u8, 103#u8, 185#u8, 87#u8,
      43#u8, 58#u8, 226#u8, 213#u8, 193#u8, 33#u8, 74#u8, 90#u8, 221#u8, 15#u8,
      72#u8, 228#u8, 12#u8, 169#u8, 208#u8, 249#u8, 125#u8
      ],
    Array.make 55#usize [
      225#u8, 92#u8, 12#u8, 224#u8, 189#u8, 80#u8, 236#u8, 93#u8, 237#u8,
      188#u8, 177#u8, 176#u8, 81#u8, 13#u8, 1#u8, 225#u8, 92#u8, 12#u8, 224#u8,
      189#u8, 80#u8, 236#u8, 93#u8, 237#u8, 188#u8, 177#u8, 176#u8, 81#u8,
      13#u8, 1#u8, 225#u8, 92#u8, 12#u8, 224#u8, 189#u8, 80#u8, 236#u8, 93#u8,
      237#u8, 188#u8, 177#u8, 176#u8, 81#u8, 13#u8, 1#u8, 225#u8, 92#u8, 12#u8,
      224#u8, 189#u8, 80#u8, 236#u8, 93#u8, 237#u8, 188#u8
      ],
    Array.make 55#usize [
      56#u8, 55#u8, 68#u8, 98#u8, 179#u8, 187#u8, 96#u8, 195#u8, 213#u8,
      232#u8, 7#u8, 168#u8, 133#u8, 199#u8, 53#u8, 52#u8, 12#u8, 59#u8, 127#u8,
      29#u8, 174#u8, 21#u8, 117#u8, 182#u8, 99#u8, 139#u8, 140#u8, 36#u8,
      161#u8, 102#u8, 83#u8, 103#u8, 107#u8, 80#u8, 47#u8, 50#u8, 156#u8,
      137#u8, 252#u8, 74#u8, 41#u8, 162#u8, 46#u8, 10#u8, 171#u8, 205#u8,
      158#u8, 249#u8, 146#u8, 194#u8, 237#u8, 223#u8, 67#u8, 202#u8, 54#u8
      ],
    Array.make 55#usize [
      72#u8, 235#u8, 209#u8, 24#u8, 154#u8, 43#u8, 109#u8, 91#u8, 223#u8,
      197#u8, 207#u8, 41#u8, 253#u8, 150#u8, 102#u8, 245#u8, 224#u8, 127#u8,
      39#u8, 32#u8, 195#u8, 100#u8, 101#u8, 45#u8, 198#u8, 23#u8, 15#u8,
      149#u8, 190#u8, 211#u8, 136#u8, 87#u8, 146#u8, 93#u8, 116#u8, 137#u8,
      31#u8, 121#u8, 140#u8, 108#u8, 19#u8, 52#u8, 20#u8, 215#u8, 179#u8,
      214#u8, 251#u8, 61#u8, 42#u8, 37#u8, 176#u8, 14#u8, 221#u8, 85#u8, 2#u8
      ],
    Array.make 55#usize [
      216#u8, 106#u8, 211#u8, 131#u8, 16#u8, 47#u8, 250#u8, 159#u8, 232#u8,
      27#u8, 198#u8, 57#u8, 51#u8, 2#u8, 171#u8, 212#u8, 189#u8, 29#u8, 32#u8,
      94#u8, 239#u8, 37#u8, 203#u8, 54#u8, 151#u8, 114#u8, 102#u8, 4#u8, 77#u8,
      179#u8, 97#u8, 58#u8, 64#u8, 188#u8, 197#u8, 74#u8, 141#u8, 108#u8,
      53#u8, 228#u8, 204#u8, 8#u8, 154#u8, 125#u8, 194#u8, 116#u8, 128#u8,
      99#u8, 145#u8, 148#u8, 1#u8, 216#u8, 106#u8, 211#u8, 131#u8
      ],
    Array.make 55#usize [
      115#u8, 217#u8, 205#u8, 107#u8, 29#u8, 96#u8, 61#u8, 130#u8, 67#u8,
      74#u8, 140#u8, 199#u8, 56#u8, 38#u8, 211#u8, 158#u8, 80#u8, 174#u8,
      195#u8, 239#u8, 111#u8, 202#u8, 41#u8, 36#u8, 53#u8, 55#u8, 209#u8,
      120#u8, 249#u8, 47#u8, 21#u8, 213#u8, 175#u8, 176#u8, 54#u8, 162#u8,
      161#u8, 52#u8, 68#u8, 8#u8, 181#u8, 146#u8, 50#u8, 117#u8, 232#u8, 45#u8,
      243#u8, 124#u8, 46#u8, 102#u8, 12#u8, 98#u8, 219#u8, 43#u8, 194#u8
      ],
    Array.make 55#usize [
      149#u8, 144#u8, 103#u8, 129#u8, 97#u8, 210#u8, 44#u8, 155#u8, 7#u8,
      198#u8, 221#u8, 46#u8, 170#u8, 60#u8, 8#u8, 196#u8, 236#u8, 21#u8,
      100#u8, 37#u8, 202#u8, 123#u8, 180#u8, 56#u8, 106#u8, 178#u8, 107#u8,
      39#u8, 251#u8, 64#u8, 122#u8, 33#u8, 168#u8, 13#u8, 51#u8, 10#u8, 245#u8,
      215#u8, 219#u8, 125#u8, 231#u8, 117#u8, 35#u8, 153#u8, 54#u8, 253#u8,
      19#u8, 55#u8, 104#u8, 131#u8, 80#u8, 233#u8, 226#u8, 130#u8, 197#u8
      ],
    Array.make 55#usize [
      164#u8, 230#u8, 59#u8, 73#u8, 125#u8, 50#u8, 186#u8, 234#u8, 202#u8,
      141#u8, 82#u8, 115#u8, 144#u8, 169#u8, 179#u8, 25#u8, 93#u8, 117#u8,
      101#u8, 203#u8, 41#u8, 180#u8, 72#u8, 217#u8, 212#u8, 129#u8, 163#u8,
      183#u8, 191#u8, 232#u8, 153#u8, 90#u8, 36#u8, 225#u8, 106#u8, 205#u8,
      220#u8, 214#u8, 210#u8, 116#u8, 193#u8, 45#u8, 18#u8, 253#u8, 53#u8,
      235#u8, 110#u8, 107#u8, 105#u8, 58#u8, 237#u8, 155#u8, 9#u8, 243#u8,
      151#u8
      ],
    Array.make 55#usize [
      247#u8, 83#u8, 98#u8, 181#u8, 47#u8, 195#u8, 130#u8, 252#u8, 168#u8,
      57#u8, 46#u8, 52#u8, 209#u8, 158#u8, 29#u8, 22#u8, 237#u8, 182#u8, 45#u8,
      54#u8, 36#u8, 56#u8, 217#u8, 103#u8, 179#u8, 43#u8, 50#u8, 213#u8,
      111#u8, 74#u8, 133#u8, 15#u8, 10#u8, 12#u8, 8#u8, 249#u8, 174#u8, 61#u8,
      223#u8, 99#u8, 66#u8, 124#u8, 161#u8, 55#u8, 211#u8, 107#u8, 187#u8,
      210#u8, 156#u8, 232#u8, 176#u8, 41#u8, 199#u8, 115#u8, 171#u8
      ]
    ]
/-- [gamgee::gamgee256::reed_solomon::compute_syndromes]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_syndromes_loop0_loop0.body
  (cdw : Array Std.U8 56#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (syndromes : Array Std.U16 24#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    24#usize)) (Array Std.U16 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some j =>
    let i1 ← Array.index_usize cdw j
    let i2 ← lift (UScalar.cast .U16 i1)
    massert (i < 24#usize)
    let i3 ← j - 1#usize
    let a ← Array.index_usize gamgee256.params.ALPHA_IJ_POW i
    let i4 ← Array.index_usize a i3
    let i5 ← lift (UScalar.cast .U16 i4)
    let i6 ← gamgee256.gf.gf_mul i2 i5
    let i7 ← Array.index_usize syndromes i
    let i8 ← lift (i7 ^^^ i6)
    let a1 ← Array.update syndromes i i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee256::reed_solomon::compute_syndromes]: loop 1:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 72:8-74:9 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_syndromes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 56#usize)
  (syndromes : Array Std.U16 24#usize) (i : Std.Usize) :
  Result (Array Std.U16 24#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee256.reed_solomon.compute_syndromes_loop0_loop0.body cdw i iter1
      syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee256::reed_solomon::compute_syndromes]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop_body]
def gamgee256.reed_solomon.compute_syndromes_loop0.body
  (cdw : Array Std.U8 56#usize) (iter : core.ops.range.Range Std.Usize)
  (syndromes : Array Std.U16 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    24#usize)) (Array Std.U16 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done syndromes)
  | some i =>
    let syndromes1 ←
      gamgee256.reed_solomon.compute_syndromes_loop0_loop0
        { start := 1#usize, «end» := gamgee256.params.N1 } cdw syndromes i
    let i1 ← Array.index_usize cdw 0#usize
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← Array.index_usize syndromes1 i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update syndromes1 i i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_solomon::compute_syndromes]: loop 0:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 71:4-76:5 -/
@[rust_loop]
def gamgee256.reed_solomon.compute_syndromes_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U8 56#usize)
  (syndromes : Array Std.U16 24#usize) :
  Result (Array Std.U16 24#usize)
  := do
  loop
    (fun (iter1, syndromes1) =>
      gamgee256.reed_solomon.compute_syndromes_loop0.body cdw iter1 syndromes1)
    (iter, syndromes)
/-- [gamgee::gamgee256::reed_solomon::compute_syndromes]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 69:0-78:1 -/
def gamgee256.reed_solomon.compute_syndromes
  (cdw : Array Std.U8 56#usize) : Result (Array Std.U16 24#usize) := do
  let syndromes := Array.repeat 24#usize 0#u16
  let i ← gamgee256.reed_solomon.T
  let i1 ← 2#usize * i
  gamgee256.reed_solomon.compute_syndromes_loop0
    { start := 0#usize, «end» := i1 } cdw syndromes
/-- [gamgee::gamgee256::reed_solomon::decode]:
    Source: 'src/gamgee256/../generic/reed_solomon.rs', lines 247:0-257:1
    Visibility: public -/
def gamgee256.reed_solomon.decode
  (cdw : Array Std.U8 56#usize) : Result (Array Std.U8 32#usize) := do
  let syndromes ← gamgee256.reed_solomon.compute_syndromes cdw
  let sigma ←
    gamgee256.reed_solomon.compute_error_locator_polynomial syndromes
  let error_positions ← gamgee256.reed_solomon.compute_error_positions sigma
  let message ←
    gamgee256.reed_solomon.correct_errors cdw syndromes sigma error_positions
  let _ ← ct.zeroize_u16 syndromes
  let _ ← ct.zeroize_u16 sigma
  let _ ← ct.zeroize_u8 error_positions
  ok message
/-- [gamgee::gamgee256::reed_muller::find_peaks]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop_body]
def gamgee256.reed_muller.find_peaks_loop.body
  (transform : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.I32
    × Std.I32) (Std.I32 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (peak_value, peak_pos))
  | some i =>
    let i1 ← Array.index_usize transform i
    let t ← lift (IScalar.cast .I32 i1)
    let i2 ← lift (IScalar.cast_fromBool .I32 (t > 0#i32))
    let pos_mask ← -. i2
    let i3 ← lift (pos_mask &&& t)
    let i4 ← lift (~~~ pos_mask)
    let i5 ← lift (core.num.I32.wrapping_sub 0#i32 t)
    let i6 ← lift (i4 &&& i5)
    let absolute ← lift (i3 ||| i6)
    let i7 ← lift (core.num.I32.wrapping_sub peak_abs_value absolute)
    let gt ← i7 >>> 31#i32
    let i8 ← lift (gt &&& t)
    let i9 ← lift (~~~ gt)
    let i10 ← lift (i9 &&& peak_value)
    let peak_value1 ← lift (i8 ||| i10)
    let i11 ← lift (UScalar.hcast .I32 i)
    let i12 ← lift (gt &&& i11)
    let i13 ← lift (~~~ gt)
    let i14 ← lift (i13 &&& peak_pos)
    let peak_pos1 ← lift (i12 ||| i14)
    let i15 ← lift (gt &&& absolute)
    let i16 ← lift (~~~ gt)
    let i17 ← lift (i16 &&& peak_abs_value)
    let peak_abs_value1 ← lift (i15 ||| i17)
    ok (cont (iter1, peak_abs_value1, peak_value1, peak_pos1))
/-- [gamgee::gamgee256::reed_muller::find_peaks]: loop 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 95:4-104:5 -/
@[rust_loop]
def gamgee256.reed_muller.find_peaks_loop
  (iter : core.ops.range.Range Std.Usize) (transform : Array Std.I16 128#usize)
  (peak_abs_value : Std.I32) (peak_value : Std.I32) (peak_pos : Std.I32) :
  Result (Std.I32 × Std.I32)
  := do
  loop
    (fun (iter1, peak_abs_value1, peak_value1, peak_pos1) =>
      gamgee256.reed_muller.find_peaks_loop.body transform iter1
      peak_abs_value1 peak_value1 peak_pos1)
    (iter, peak_abs_value, peak_value, peak_pos)
/-- [gamgee::gamgee256::reed_muller::find_peaks]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 91:0-106:1 -/
def gamgee256.reed_muller.find_peaks
  (transform : Array Std.I16 128#usize) : Result Std.I32 := do
  let (peak_value, peak_pos) ←
    gamgee256.reed_muller.find_peaks_loop
      { start := 0#usize, «end» := 128#usize } transform 0#i32 0#i32 0#i32
  let i ← lift (IScalar.cast_fromBool .I32 (peak_value > 0#i32))
  let i1 ← 128#i32 * i
  ok (peak_pos ||| i1)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop_body]
def gamgee256.reed_muller.expand_and_sum_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies 0#usize
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← part * 32#usize
    let i5 ← i4 + bit
    let i6 ← lift (UScalar.hcast .I16 i3)
    let a1 ← Array.update dest i5 i6
    ok (cont (iter1, a1))
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 77:8-79:9 -/
@[rust_loop]
def gamgee256.reed_muller.expand_and_sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee256.reed_muller.expand_and_sum_loop0_loop0.body copies part iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop_body]
def gamgee256.reed_muller.expand_and_sum_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee256.reed_muller.expand_and_sum_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 76:4-80:5 -/
@[rust_loop]
def gamgee256.reed_muller.expand_and_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee256.reed_muller.expand_and_sum_loop0.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop body 4:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop_body]
def gamgee256.reed_muller.expand_and_sum_loop1_loop0_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some bit =>
    let a ← Array.index_usize copies c
    let i ← Array.index_usize a part
    let i1 ← lift (bit ^^^ 7#usize)
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.hcast .I16 i3)
    let i5 ← part * 32#usize
    let i6 ← i5 + bit
    let i7 ← Array.index_usize dest i6
    let i8 ← i7 + i4
    let a1 ← Array.update dest i6 i8
    ok (cont (iter1, a1))
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop 4:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 83:12-85:13 -/
@[rust_loop]
def gamgee256.reed_muller.expand_and_sum_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (part : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee256.reed_muller.expand_and_sum_loop1_loop0_loop0.body copies c part
      iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop body 3:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop_body]
def gamgee256.reed_muller.expand_and_sum_loop1_loop0.body
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some part =>
    let dest1 ←
      gamgee256.reed_muller.expand_and_sum_loop1_loop0_loop0
        { start := 0#usize, «end» := 32#usize } dest copies c part
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop 3:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 82:8-86:9 -/
@[rust_loop]
def gamgee256.reed_muller.expand_and_sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (c : Std.Usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) =>
      gamgee256.reed_muller.expand_and_sum_loop1_loop0.body copies c iter1
      dest1)
    (iter, dest)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop_body]
def gamgee256.reed_muller.expand_and_sum_loop1.body
  (copies : Array (Array Std.U32 4#usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dest)
  | some c =>
    let dest1 ←
      gamgee256.reed_muller.expand_and_sum_loop1_loop0
        { start := 0#usize, «end» := 4#usize } dest copies c
    ok (cont (iter1, dest1))
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]: loop 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 81:4-87:5 -/
@[rust_loop]
def gamgee256.reed_muller.expand_and_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, dest1) => gamgee256.reed_muller.expand_and_sum_loop1.body
      copies iter1 dest1)
    (iter, dest)
/-- [gamgee::gamgee256::reed_muller::expand_and_sum]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 75:0-88:1 -/
def gamgee256.reed_muller.expand_and_sum
  (dest : Array Std.I16 128#usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array Std.I16 128#usize)
  := do
  let dest1 ←
    gamgee256.reed_muller.expand_and_sum_loop0
      { start := 0#usize, «end» := 4#usize } dest copies
  let i ← gamgee256.reed_muller.MULTIPLICITY
  gamgee256.reed_muller.expand_and_sum_loop1 { start := 1#usize, «end» := i }
    dest1 copies
/-- [gamgee::gamgee256::reed_muller::butterfly]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop_body]
def gamgee256.reed_muller.butterfly_loop.body
  (p1 : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (p2 : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p2)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize p1 i1
    let i3 ← i1 + 1#usize
    let i4 ← Array.index_usize p1 i3
    let i5 ← i2 + i4
    let p21 ← Array.update p2 i i5
    let i6 ← Array.index_usize p1 i1
    let i7 ← i1 + 1#usize
    let i8 ← Array.index_usize p1 i7
    let i9 ← i6 - i8
    let i10 ← i + 64#usize
    let a ← Array.update p21 i10 i9
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::reed_muller::butterfly]: loop 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 67:4-70:5 -/
@[rust_loop]
def gamgee256.reed_muller.butterfly_loop
  (iter : core.ops.range.Range Std.Usize) (p1 : Array Std.I16 128#usize)
  (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, p21) => gamgee256.reed_muller.butterfly_loop.body p1 iter1
      p21)
    (iter, p2)
/-- [gamgee::gamgee256::reed_muller::butterfly]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 66:0-71:1 -/
@[reducible]
def gamgee256.reed_muller.butterfly
  (p1 : Array Std.I16 128#usize) (p2 : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  gamgee256.reed_muller.butterfly_loop
    { start := 0#usize, «end» := 64#usize } p1 p2
/-- [gamgee::gamgee256::reed_muller::hadamard]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 54:0-63:1 -/
def gamgee256.reed_muller.hadamard
  (src : Array Std.I16 128#usize) (dst : Array Std.I16 128#usize) :
  Result ((Array Std.I16 128#usize) × (Array Std.I16 128#usize))
  := do
  let dst1 ← gamgee256.reed_muller.butterfly src dst
  let src1 ← gamgee256.reed_muller.butterfly dst1 src
  let dst2 ← gamgee256.reed_muller.butterfly src1 dst1
  let src2 ← gamgee256.reed_muller.butterfly dst2 src1
  let dst3 ← gamgee256.reed_muller.butterfly src2 dst2
  let src3 ← gamgee256.reed_muller.butterfly dst3 src2
  let dst4 ← gamgee256.reed_muller.butterfly src3 dst3
  ok (src3, dst4)
/-- [gamgee::gamgee256::reed_muller::get_u32]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 22:0-24:1 -/
def gamgee256.reed_muller.get_u32
  (cdw : Array Std.U64 336#usize) (idx : Std.Usize) : Result Std.U32 := do
  let i ← idx / 2#usize
  let i1 ← Array.index_usize cdw i
  let i2 ← idx % 2#usize
  let i3 ← 32#usize * i2
  let i4 ← i1 >>> i3
  ok (UScalar.cast .U32 i4)
/-- [gamgee::gamgee256::reed_muller::decode]: loop body 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.decode_loop0_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 336#usize) (i1 : Std.Usize)
  (copy : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 3#usize)) (Array (Array Std.U32 4#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some part =>
    let i2 ← i1 * i
    let i3 ← i2 + copy
    let i4 ← i3 * 4#usize
    let i5 ← i4 + part
    let i6 ← gamgee256.reed_muller.get_u32 cdw i5
    let (a, index_mut_back) ← Array.index_mut_usize copies copy
    let a1 ← Array.update a part i6
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::reed_muller::decode]: loop 2:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 131:12-133:13
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.decode_loop0_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 336#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) (copy : Std.Usize) :
  Result (Array (Array Std.U32 4#usize) 3#usize)
  := do
  loop
    (fun (iter1, copies1) =>
      gamgee256.reed_muller.decode_loop0_loop0_loop0.body i cdw i1 copy iter1
      copies1)
    (iter, copies)
/-- [gamgee::gamgee256::reed_muller::decode]: loop body 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.decode_loop0_loop0.body
  (i : Std.Usize) (cdw : Array Std.U64 336#usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U32 4#usize) 3#usize)) (Array (Array Std.U32 4#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copies)
  | some copy =>
    let copies1 ←
      gamgee256.reed_muller.decode_loop0_loop0_loop0 i
        { start := 0#usize, «end» := 4#usize } cdw i1 copies copy
    ok (cont (iter1, copies1))
/-- [gamgee::gamgee256::reed_muller::decode]: loop 1:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 130:8-134:9
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.decode_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cdw : Array Std.U64 336#usize) (i1 : Std.Usize)
  (copies : Array (Array Std.U32 4#usize) 3#usize) :
  Result (Array (Array Std.U32 4#usize) 3#usize)
  := do
  loop
    (fun (iter1, copies1) => gamgee256.reed_muller.decode_loop0_loop0.body i
      cdw i1 iter1 copies1)
    (iter, copies)
/-- [gamgee::gamgee256::reed_muller::decode]: loop body 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.reed_muller.decode_loop0.body
  (cdw : Array Std.U64 336#usize) (iter : core.ops.range.Range Std.Usize)
  (msg : Array Std.U8 56#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    56#usize) × (Array Std.I16 128#usize) × (Array Std.I16 128#usize))
    ((Array Std.U8 56#usize) × (Array Std.I16 128#usize) × (Array Std.I16
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (msg, expanded, transform))
  | some i =>
    let a := Array.repeat 4#usize 0#u32
    let copies := Array.repeat 3#usize a
    let i1 ← gamgee256.reed_muller.MULTIPLICITY
    let copies1 ←
      gamgee256.reed_muller.decode_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } cdw i copies
    let expanded1 ← gamgee256.reed_muller.expand_and_sum expanded copies1
    let (expanded2, transform1) ←
      gamgee256.reed_muller.hadamard expanded1 transform
    let i2 ← lift (UScalar.hcast .I16 i1)
    let i3 ← 64#i16 * i2
    let i4 ← Array.index_usize transform1 0#usize
    let i5 ← i4 - i3
    let transform2 ← Array.update transform1 0#usize i5
    let i6 ← gamgee256.reed_muller.find_peaks transform2
    let i7 ← lift (IScalar.hcast .U8 i6)
    let a1 ← Array.update msg i i7
    let _ ← ct.zeroize_rows_u32 copies1
    ok (cont (iter1, a1, expanded2, transform2))
/-- [gamgee::gamgee256::reed_muller::decode]: loop 0:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 128:4-140:5
    Visibility: public -/
@[rust_loop]
def gamgee256.reed_muller.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (cdw : Array Std.U64 336#usize)
  (msg : Array Std.U8 56#usize) (expanded : Array Std.I16 128#usize)
  (transform : Array Std.I16 128#usize) :
  Result ((Array Std.U8 56#usize) × (Array Std.I16 128#usize) × (Array
    Std.I16 128#usize))
  := do
  loop
    (fun (iter1, msg1, expanded1, transform1) =>
      gamgee256.reed_muller.decode_loop0.body cdw iter1 msg1 expanded1
      transform1)
    (iter, msg, expanded, transform)
/-- [gamgee::gamgee256::reed_muller::decode]:
    Source: 'src/gamgee256/../generic/reed_muller.rs', lines 124:0-144:1
    Visibility: public -/
def gamgee256.reed_muller.decode
  (cdw : Array Std.U64 336#usize) : Result (Array Std.U8 56#usize) := do
  let msg := Array.repeat 56#usize 0#u8
  let expanded := Array.repeat 128#usize 0#i16
  let transform := Array.repeat 128#usize 0#i16
  let (msg1, expanded1, transform1) ←
    gamgee256.reed_muller.decode_loop0
      { start := 0#usize, «end» := gamgee256.params.N1 } cdw msg expanded
      transform
  let _ ← ct.zeroize_i16 expanded1
  let _ ← ct.zeroize_i16 transform1
  ok msg1
/-- [gamgee::gamgee256::code::decode]:
    Source: 'src/gamgee256/../generic/code.rs', lines 15:0-20:1
    Visibility: public -/
def gamgee256.code.decode
  (em : Array Std.U64 336#usize) : Result (Array Std.U8 32#usize) := do
  let rs ← gamgee256.reed_muller.decode em
  let m ← gamgee256.reed_solomon.decode rs
  let _ ← ct.zeroize_u8 rs
  ok m
/-- [gamgee::gamgee256::symmetric::G_DOMAIN]
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 8:0-8:23 -/
@[global_simps, irreducible] def gamgee256.symmetric.G_DOMAIN : Std.U8 := 0#u8
/-- [gamgee::gamgee256::symmetric::H_DOMAIN]
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 9:0-9:23 -/
@[global_simps, irreducible] def gamgee256.symmetric.H_DOMAIN : Std.U8 := 1#u8
/-- [gamgee::gamgee256::symmetric::I_DOMAIN]
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 10:0-10:23 -/
@[global_simps, irreducible] def gamgee256.symmetric.I_DOMAIN : Std.U8 := 2#u8
/-- [gamgee::gamgee256::symmetric::J_DOMAIN]
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 11:0-11:23 -/
@[global_simps, irreducible] def gamgee256.symmetric.J_DOMAIN : Std.U8 := 3#u8
/-- [gamgee::gamgee256::symmetric::G2_DOMAIN]
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 13:0-13:24 -/
@[global_simps, irreducible] def gamgee256.symmetric.G2_DOMAIN : Std.U8 := 5#u8
/-- [gamgee::gamgee256::symmetric::xof_init]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 16:0-19:1
    Visibility: public -/
def gamgee256.symmetric.xof_init
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ seed ]))
  hashHasherInst.shake256 s
/-- [gamgee::gamgee256::symmetric::xof_init_dom_sep]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 22:0-26:1
    Visibility: public -/
def gamgee256.symmetric.xof_init_dom_sep
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Slice Std.U8) (domain_separator : Std.U8) :
  Result Clause0_Xof
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ domain_separator ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ seed, s ]))
  hashHasherInst.shake256 s1
/-- [gamgee::gamgee256::params::THETA_BYTES]
    Source: 'src/gamgee256/params.rs', lines 24:0-24:34
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.THETA_BYTES : Std.Usize := 64#usize
/-- [gamgee::gamgee256::params::SHARED_SECRET_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 42:0-42:42
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.SHARED_SECRET_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee256::params::G_OUTPUT_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 44:0-44:68
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.G_OUTPUT_BYTES : Result Std.Usize :=
  gamgee256.params.SHARED_SECRET_BYTES + gamgee256.params.THETA_BYTES
/-- [gamgee::gamgee256::symmetric::hash_g]: loop body 0:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.symmetric.hash_g_loop0.body
  (first : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 96#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    96#usize)) (Array Std.U8 96#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize first i
    let a ← Array.update out i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::symmetric::hash_g]: loop 0:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 34:4-36:5
    Visibility: public -/
@[rust_loop]
def gamgee256.symmetric.hash_g_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 96#usize)
  (first : Array Std.U8 64#usize) :
  Result (Array Std.U8 96#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee256.symmetric.hash_g_loop0.body first iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee256::symmetric::hash_g]: loop body 1:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop_body]
def gamgee256.symmetric.hash_g_loop1.body
  (second : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 96#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    96#usize)) (Array Std.U8 96#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize second i
    let i2 ← 64#usize + i
    let a ← Array.update out i2 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::symmetric::hash_g]: loop 1:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 41:8-43:9
    Visibility: public -/
@[rust_loop]
def gamgee256.symmetric.hash_g_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 96#usize)
  (second : Array Std.U8 64#usize) :
  Result (Array Std.U8 96#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee256.symmetric.hash_g_loop1.body second iter1
      out1)
    (iter, out)
/-- [gamgee::gamgee256::symmetric::hash_g]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 30:0-47:1
    Visibility: public -/
def gamgee256.symmetric.hash_g
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (m : Array Std.U8 32#usize)
  (salt : Array Std.U8 32#usize) :
  Result (Array Std.U8 96#usize)
  := do
  let out := Array.repeat 96#usize 0#u8
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice m)
  let s2 ← lift (Array.to_slice salt)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee256.symmetric.G_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let first ← hashHasherInst.sha3_512 s4
  let out1 ←
    gamgee256.symmetric.hash_g_loop0 { start := 0#usize, «end» := 64#usize }
      out first
  let _ ← ct.zeroize_u8 first
  let i ← gamgee256.params.G_OUTPUT_BYTES
  if i > 64#usize
  then
    let s5 ← lift (Array.to_slice h_ek)
    let s6 ← lift (Array.to_slice m)
    let s7 ← lift (Array.to_slice salt)
    let s8 ←
      lift (Array.to_slice
        (Array.make 1#usize [ gamgee256.symmetric.G2_DOMAIN ]))
    let s9 ← lift (Array.to_slice (Array.make 4#usize [ s5, s6, s7, s8 ]))
    let second ← hashHasherInst.sha3_512 s9
    let i1 ← i - 64#usize
    let out2 ←
      gamgee256.symmetric.hash_g_loop1 { start := 0#usize, «end» := i1 } out1
        second
    let _ ← ct.zeroize_u8 second
    ok out2
  else ok out1
/-- [gamgee::gamgee256::symmetric::hash_h]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 52:0-55:1
    Visibility: public -/
def gamgee256.symmetric.hash_h
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 1327136#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice ek)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee256.symmetric.H_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_256 s2
/-- [gamgee::gamgee256::symmetric::hash_i]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 58:0-61:1
    Visibility: public -/
def gamgee256.symmetric.hash_i
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee256.symmetric.I_DOMAIN ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hashHasherInst.sha3_512 s2
/-- [gamgee::gamgee256::symmetric::hash_j]:
    Source: 'src/gamgee256/../generic/symmetric.rs', lines 65:0-68:1
    Visibility: public -/
def gamgee256.symmetric.hash_j
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (h_ek : Array Std.U8 32#usize) (sigma : Array Std.U8 32#usize)
  (c_kem : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice h_ek)
  let s1 ← lift (Array.to_slice sigma)
  let s2 ← lift (Array.to_slice c_kem)
  let s3 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee256.symmetric.J_DOMAIN ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  hashHasherInst.sha3_256 s4
/-- [gamgee::gamgee256::params::OMEGA_R]
    Source: 'src/gamgee256/params.rs', lines 12:0-12:31
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.OMEGA_R : Std.Usize := 130#usize
/-- [gamgee::gamgee256::params::OMEGA]
    Source: 'src/gamgee256/params.rs', lines 10:0-10:29
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.OMEGA : Std.Usize := 130#usize
/-- [gamgee::gamgee256::params::SAMPLE2_DRAW_BITS]
    Source: 'src/gamgee256/params.rs', lines 17:0-17:41
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.SAMPLE2_DRAW_BITS : Std.Usize := 288#usize
/-- [gamgee::gamgee256::vector::DRAW_BYTES]
    Source: 'src/gamgee256/../generic/vector.rs', lines 13:0-13:48 -/
@[global_simps, irreducible]
def gamgee256.vector.DRAW_BYTES : Result Std.Usize :=
  gamgee256.params.SAMPLE2_DRAW_BITS / 8#usize
/-- [gamgee::gamgee256::vector::FULL_LIMBS]
    Source: 'src/gamgee256/../generic/vector.rs', lines 18:0-18:41 -/
@[global_simps, irreducible]
def gamgee256.vector.FULL_LIMBS : Result Std.Usize := do
  let i ← gamgee256.vector.DRAW_BYTES
  i / 8#usize
/-- [gamgee::gamgee256::vector::HALF_LIMB]
    Source: 'src/gamgee256/../generic/vector.rs', lines 19:0-19:44 -/
@[global_simps, irreducible]
def gamgee256.vector.HALF_LIMB : Result Bool := do
  let i ← gamgee256.vector.DRAW_BYTES
  let i1 ← i % 8#usize
  ok (i1 = 4#usize)
/-- [gamgee::gamgee256::vector::is_equal]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 23:0-25:1 -/
def gamgee256.vector.is_equal
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  let i1 ← lift (core.num.U32.wrapping_sub v2 v1)
  let i2 ← lift (i ||| i1)
  let i3 ← i2 >>> 31#i32
  ok (1#u32 ^^^ i3)
/-- [gamgee::gamgee256::vector::is_less]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 29:0-31:1 -/
def gamgee256.vector.is_less
  (v1 : Std.U32) (v2 : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub v1 v2)
  i >>> 31#i32
/-- [gamgee::gamgee256::params::N]
    Source: 'src/gamgee256/params.rs', lines 4:0-4:27
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.params.N : Std.Usize := 82944#usize
/-- [gamgee::gamgee256::params::N_MU]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 33:0-33:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.N_MU : Result Std.U64 := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← lift (UScalar.cast .U64 gamgee256.params.N)
  i / i1
/-- [gamgee::gamgee256::vector::barrett_reduce]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 35:0-43:1 -/
def gamgee256.vector.barrett_reduce (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← gamgee256.params.N_MU
  let i2 ← i * i1
  let q ← i2 >>> 32#i32
  let i3 ← lift (UScalar.cast .U32 q)
  let i4 ← lift (UScalar.cast .U32 gamgee256.params.N)
  let i5 ← lift (core.num.U32.wrapping_mul i3 i4)
  let r ← lift (core.num.U32.wrapping_sub x i5)
  let i6 ← lift (UScalar.cast .U32 gamgee256.params.N)
  let i7 ← lift (core.num.U32.wrapping_sub r i6)
  let i8 ← i7 >>> 31#i32
  let reduce_flag ← lift (i8 ^^^ 1#u32)
  let mask ← lift (core.num.U32.wrapping_sub 0#u32 reduce_flag)
  let i9 ← lift (UScalar.cast .U32 gamgee256.params.N)
  let i10 ← lift (mask &&& i9)
  ok (core.num.U32.wrapping_sub r i10)
/-- [gamgee::gamgee256::params::REJECTION_THRESHOLD]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 35:0-35:74
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.REJECTION_THRESHOLD : Result Std.U32 := do
  let i ← 1#u32 <<< 24#i32
  let i1 ← lift (UScalar.cast .U32 gamgee256.params.N)
  let i2 ← i / i1
  let i3 ← lift (UScalar.cast .U32 gamgee256.params.N)
  i2 * i3
/-- [gamgee::gamgee256::vector::generate_random_support1]: loop body 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop_body]
def gamgee256.vector.generate_random_support1_loop0_loop0.body
  (support : Array Std.U32 130#usize) (candidate : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i ← Array.index_usize support k
    let i1 ← gamgee256.vector.is_equal i candidate
    let found1 ← lift (found ||| i1)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee256::vector::generate_random_support1]: loop 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 61:8-63:9 -/
@[rust_loop]
def gamgee256.vector.generate_random_support1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 130#usize)
  (candidate : Std.U32) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee256.vector.generate_random_support1_loop0_loop0.body support
      candidate iter1 found1)
    (iter, found)
/-- [gamgee::gamgee256::vector::generate_random_support1]: loop body 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop_body]
def gamgee256.vector.generate_random_support1_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (weight : Std.Usize) (xof : Clause0_Xof)
  (support : Array Std.U32 130#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (ControlFlow (Clause0_Xof × (Array Std.U32 130#usize) × (Array
    Std.U8 3#usize) × Std.Usize) (Clause0_Xof × (Array Std.U32 130#usize) ×
    (Array Std.U8 3#usize)))
  := do
  if i < weight
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rand_bytes)
    let (xof1, s1) ← hashHasherInst.read xof s
    let rand_bytes1 := to_slice_mut_back s1
    let i1 ← Array.index_usize rand_bytes1 0#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Array.index_usize rand_bytes1 1#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let i6 ← lift (i2 ||| i5)
    let i7 ← Array.index_usize rand_bytes1 2#usize
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< 16#i32
    let candidate ← lift (i6 ||| i9)
    let i10 ← gamgee256.params.REJECTION_THRESHOLD
    let accept ← gamgee256.vector.is_less candidate i10
    let candidate1 ← gamgee256.vector.barrett_reduce candidate
    let found ←
      gamgee256.vector.generate_random_support1_loop0_loop0
        { start := 0#usize, «end» := i } support candidate1 0#u32
    let i11 ← lift (found ^^^ 1#u32)
    let accept1 ← lift (accept &&& i11)
    let a ← Array.update support i candidate1
    let i12 ← lift (UScalar.cast .Usize accept1)
    let i13 ← i + i12
    ok (cont (xof1, a, rand_bytes1, i13))
  else ok (done (xof, support, rand_bytes))
/-- [gamgee::gamgee256::vector::generate_random_support1]: loop 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 52:4-68:5 -/
@[rust_loop]
def gamgee256.vector.generate_random_support1_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize)
  (support : Array Std.U32 130#usize) (rand_bytes : Array Std.U8 3#usize)
  (i : Std.Usize) :
  Result (Clause0_Xof × (Array Std.U32 130#usize) × (Array Std.U8 3#usize))
  := do
  loop
    (fun (xof1, support1, rand_bytes1, i1) =>
      gamgee256.vector.generate_random_support1_loop0.body hashHasherInst
      weight xof1 support1 rand_bytes1 i1)
    (xof, support, rand_bytes, i)
/-- [gamgee::gamgee256::vector::generate_random_support1]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 47:0-71:1 -/
def gamgee256.vector.generate_random_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 130#usize) × Clause0_Xof)
  := do
  let support := Array.repeat 130#usize 0#u32
  let rand_bytes := Array.repeat 3#usize 0#u8
  let (xof1, support1, rand_bytes1) ←
    gamgee256.vector.generate_random_support1_loop0 hashHasherInst xof weight
      support rand_bytes 0#usize
  let _ ← ct.zeroize_u8 rand_bytes1
  ok (support1, xof1)
/-- [gamgee::gamgee256::vector::scale_wide]: loop body 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop_body]
def gamgee256.vector.scale_wide_loop0_loop0.body
  (b : Array Std.U8 36#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    8#usize)) (Array Std.U8 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limb)
  | some l =>
    let i ← 8#usize * t
    let i1 ← i + l
    let i2 ← Array.index_usize b i1
    let a ← Array.update limb l i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::vector::scale_wide]: loop 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 85:8-87:9 -/
@[rust_loop]
def gamgee256.vector.scale_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 36#usize)
  (limb : Array Std.U8 8#usize) (t : Std.Usize) :
  Result (Array Std.U8 8#usize)
  := do
  loop
    (fun (iter1, limb1) => gamgee256.vector.scale_wide_loop0_loop0.body b t
      iter1 limb1)
    (iter, limb)
/-- [gamgee::gamgee256::vector::scale_wide]: loop body 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop_body]
def gamgee256.vector.scale_wide_loop0.body
  (b : Array Std.U8 36#usize) (r : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (carry : Std.U128)
  (limb : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × (Array
    Std.U8 8#usize)) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some t =>
    let limb1 ←
      gamgee256.vector.scale_wide_loop0_loop0
        { start := 0#usize, «end» := 8#usize } b limb t
    let i ← lift (core.num.U64.from_le_bytes limb1)
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 * r
    let i3 ← i2 + carry
    let carry1 ← i3 >>> 64#i32
    ok (cont (iter1, carry1, limb1))
/-- [gamgee::gamgee256::vector::scale_wide]: loop 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 84:4-89:5 -/
@[rust_loop]
def gamgee256.vector.scale_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 36#usize)
  (r : Std.U128) (carry : Std.U128) (limb : Array Std.U8 8#usize) :
  Result Std.U128
  := do
  loop
    (fun (iter1, carry1, limb1) => gamgee256.vector.scale_wide_loop0.body b r
      iter1 carry1 limb1)
    (iter, carry, limb)
/-- [gamgee::gamgee256::vector::scale_wide]: loop body 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop_body]
def gamgee256.vector.scale_wide_loop1.body
  (i : Std.Usize) (b : Array Std.U8 36#usize)
  (iter : core.ops.range.Range Std.Usize) (top : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    4#usize)) (Array Std.U8 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some l =>
    let i1 ← 8#usize * i
    let i2 ← i1 + l
    let i3 ← Array.index_usize b i2
    let a ← Array.update top l i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::vector::scale_wide]: loop 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 92:8-94:9 -/
@[rust_loop]
def gamgee256.vector.scale_wide_loop1
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.U8 36#usize) (top : Array Std.U8 4#usize) :
  Result (Array Std.U8 4#usize)
  := do
  loop
    (fun (iter1, top1) => gamgee256.vector.scale_wide_loop1.body i b iter1
      top1)
    (iter, top)
/-- [gamgee::gamgee256::vector::scale_wide]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 80:0-98:1 -/
def gamgee256.vector.scale_wide
  (b : Array Std.U8 36#usize) (range : Std.U32) : Result Std.U64 := do
  let r ← lift (UScalar.cast .U128 range)
  let limb := Array.repeat 8#usize 0#u8
  let i ← gamgee256.vector.FULL_LIMBS
  let carry ←
    gamgee256.vector.scale_wide_loop0 { start := 0#usize, «end» := i } b r
      0#u128 limb
  let b1 ← gamgee256.vector.HALF_LIMB
  if b1
  then
    let top := Array.repeat 4#usize 0#u8
    let top1 ←
      gamgee256.vector.scale_wide_loop1 i
        { start := 0#usize, «end» := 4#usize } b top
    let i1 ← lift (core.num.U32.from_le_bytes top1)
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i2 * r
    let i4 ← i3 + carry
    let carry1 ← i4 >>> 32#i32
    ok (UScalar.cast .U64 carry1)
  else ok (UScalar.cast .U64 carry)
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop body 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop_body]
def gamgee256.vector.support2_from_bytes_loop0_loop0.body
  (i : Std.Usize) (bytes : Slice Std.U8) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Array Std.U8 36#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    36#usize)) (Array Std.U8 36#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some l =>
    let i2 ← i * i1
    let i3 ← i2 + l
    let i4 ← Slice.index_usize bytes i3
    let a ← Array.update word l i4
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 108:8-110:9 -/
@[rust_loop]
def gamgee256.vector.support2_from_bytes_loop0_loop0
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (word : Array Std.U8 36#usize) (i1 : Std.Usize) :
  Result (Array Std.U8 36#usize)
  := do
  loop
    (fun (iter1, word1) =>
      gamgee256.vector.support2_from_bytes_loop0_loop0.body i bytes i1 iter1
      word1)
    (iter, word)
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop body 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop_body]
def gamgee256.vector.support2_from_bytes_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (support : Array Std.U32 130#usize) (word : Array Std.U8 36#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    130#usize) × (Array Std.U8 36#usize)) ((Array Std.U32 130#usize) × (Array
    Std.U8 36#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (support, word))
  | some i =>
    let i1 ← gamgee256.vector.DRAW_BYTES
    let word1 ←
      gamgee256.vector.support2_from_bytes_loop0_loop0 i1
        { start := 0#usize, «end» := i1 } bytes word i
    let scaled ←
      if gamgee256.params.SAMPLE2_DRAW_BITS = 32#usize
      then
        do
        let i2 ← Array.index_usize word1 0#usize
        let i3 ← Array.index_usize word1 1#usize
        let i4 ← Array.index_usize word1 2#usize
        let i5 ← Array.index_usize word1 3#usize
        let i6 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i2, i3, i4, i5 ]))
        let buff ← lift (UScalar.cast .U64 i6)
        let i7 ← gamgee256.params.N - i
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← buff * i8
        i9 >>> 32#i32
      else
        do
        let i2 ← gamgee256.params.N - i
        let i3 ← lift (UScalar.cast .U32 i2)
        gamgee256.vector.scale_wide word1 i3
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i2 + scaled
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← Array.update support i i4
    ok (cont (iter1, a, word1))
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 107:4-118:5 -/
@[rust_loop]
def gamgee256.vector.support2_from_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (support : Array Std.U32 130#usize) (word : Array Std.U8 36#usize) :
  Result ((Array Std.U32 130#usize) × (Array Std.U8 36#usize))
  := do
  loop
    (fun (iter1, support1, word1) =>
      gamgee256.vector.support2_from_bytes_loop0.body bytes iter1 support1
      word1)
    (iter, support, word)
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop body 3:
    Source: 'src/gamgee256/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop_body]
def gamgee256.vector.support2_from_bytes_loop1_loop0.body
  (support : Array Std.U32 130#usize) (iu : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i ← Array.index_usize support j
    let i1 ← Array.index_usize support iu
    let i2 ← gamgee256.vector.is_equal i i1
    let found1 ← lift (found ||| i2)
    ok (cont (iter1, found1))
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop 3:
    Source: 'src/gamgee256/../generic/vector.rs', lines 130:8-132:9 -/
@[rust_loop]
def gamgee256.vector.support2_from_bytes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 130#usize)
  (iu : Std.Usize) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) =>
      gamgee256.vector.support2_from_bytes_loop1_loop0.body support iu iter1
      found1)
    (iter, found)
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop body 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop_body]
def gamgee256.vector.support2_from_bytes_loop1.body
  (weight : Std.Usize) (support : Array Std.U32 130#usize) (i : Std.I32) :
  Result (ControlFlow ((Array Std.U32 130#usize) × Std.I32) (Array Std.U32
    130#usize))
  := do
  let i1 ← i - 1#i32
  if i > 0#i32
  then
    let iu ← lift (IScalar.hcast .Usize i1)
    let i2 ← iu + 1#usize
    let found ←
      gamgee256.vector.support2_from_bytes_loop1_loop0
        { start := i2, «end» := weight } support iu 0#u32
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 found)
    let mask ← ct.barrier core.marker.CopyU32 i3
    let i4 ← lift (UScalar.cast .U32 iu)
    let i5 ← lift (mask &&& i4)
    let i6 ← lift (~~~ mask)
    let i7 ← Array.index_usize support iu
    let i8 ← lift (i6 &&& i7)
    let i9 ← lift (i5 ^^^ i8)
    let a ← Array.update support iu i9
    ok (cont (a, i1))
  else ok (done support)
/-- [gamgee::gamgee256::vector::support2_from_bytes]: loop 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 122:4-135:5 -/
@[rust_loop]
def gamgee256.vector.support2_from_bytes_loop1
  (weight : Std.Usize) (support : Array Std.U32 130#usize) (i : Std.I32) :
  Result (Array Std.U32 130#usize)
  := do
  loop
    (fun (support1, i1) => gamgee256.vector.support2_from_bytes_loop1.body
      weight support1 i1)
    (support, i)
/-- [gamgee::gamgee256::vector::support2_from_bytes]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 103:0-137:1 -/
def gamgee256.vector.support2_from_bytes
  (bytes : Slice Std.U8) (weight : Std.Usize) :
  Result (Array Std.U32 130#usize)
  := do
  let support := Array.repeat 130#usize 0#u32
  let word := Array.repeat 36#usize 0#u8
  let (support1, word1) ←
    gamgee256.vector.support2_from_bytes_loop0
      { start := 0#usize, «end» := weight } bytes support word
  let _ ← ct.zeroize_u8 word1
  let i ← lift (UScalar.hcast .I32 weight)
  let i1 ← i - 1#i32
  gamgee256.vector.support2_from_bytes_loop1 weight support1 i1
/-- [gamgee::gamgee256::params::VEC_N_WORDS]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 28:0-28:46
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.VEC_N_WORDS : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee256.params.N 64#usize
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop body 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.vector.write_support_to_vector_loop0.body
  (support : Array Std.U32 130#usize) (iter : core.ops.range.Range Std.Usize)
  (index_tab : Array Std.U32 130#usize) (bit_tab : Array Std.U64 130#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    130#usize) × (Array Std.U64 130#usize)) ((Array Std.U32 130#usize) ×
    (Array Std.U64 130#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index_tab, bit_tab))
  | some i =>
    let i1 ← Array.index_usize support i
    let i2 ← i1 >>> 6#i32
    let a ← Array.update index_tab i i2
    let pos ← lift (i1 &&& 63#u32)
    let i3 ← 1#u64 <<< pos
    let a1 ← Array.update bit_tab i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 146:4-150:5
    Visibility: public -/
@[rust_loop]
def gamgee256.vector.write_support_to_vector_loop0
  (iter : core.ops.range.Range Std.Usize) (support : Array Std.U32 130#usize)
  (index_tab : Array Std.U32 130#usize) (bit_tab : Array Std.U64 130#usize) :
  Result ((Array Std.U32 130#usize) × (Array Std.U64 130#usize))
  := do
  loop
    (fun (iter1, index_tab1, bit_tab1) =>
      gamgee256.vector.write_support_to_vector_loop0.body support iter1
      index_tab1 bit_tab1)
    (iter, index_tab, bit_tab)
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop body 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop_body]
def gamgee256.vector.write_support_to_vector_loop1_loop0.body
  (index_tab : Array Std.U32 130#usize) (bit_tab : Array Std.U64 130#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (val : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some j =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize index_tab j
    let tmp ← lift (core.num.U32.wrapping_sub i1 i2)
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 tmp)
    let i4 ← lift (tmp ||| i3)
    let i5 ← i4 >>> 31#i32
    let val1 ← lift (1#u32 ^^^ i5)
    let i6 ← lift (UScalar.cast .U64 val1)
    let i7 ← lift (core.num.U64.wrapping_sub 0#u64 i6)
    let mask ← ct.barrier core.marker.CopyU64 i7
    let i8 ← Array.index_usize bit_tab j
    let i9 ← lift (i8 &&& mask)
    let val2 ← lift (val ||| i9)
    ok (cont (iter1, val2))
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop 2:
    Source: 'src/gamgee256/../generic/vector.rs', lines 154:8-159:9
    Visibility: public -/
@[rust_loop]
def gamgee256.vector.write_support_to_vector_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (index_tab : Array Std.U32 130#usize)
  (bit_tab : Array Std.U64 130#usize) (i : Std.Usize) (val : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, val1) =>
      gamgee256.vector.write_support_to_vector_loop1_loop0.body index_tab
      bit_tab i iter1 val1)
    (iter, val)
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop body 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.vector.write_support_to_vector_loop1.body
  (weight : Std.Usize) (index_tab : Array Std.U32 130#usize)
  (bit_tab : Array Std.U64 130#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U64 1296#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    1296#usize)) (Array Std.U64 1296#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let val ←
      gamgee256.vector.write_support_to_vector_loop1_loop0
        { start := 0#usize, «end» := weight } index_tab bit_tab i 0#u64
    let i1 ← Array.index_usize v i
    let i2 ← lift (i1 ||| val)
    let a ← Array.update v i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::vector::write_support_to_vector]: loop 1:
    Source: 'src/gamgee256/../generic/vector.rs', lines 152:4-161:5
    Visibility: public -/
@[rust_loop]
def gamgee256.vector.write_support_to_vector_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.Usize)
  (v : Array Std.U64 1296#usize) (index_tab : Array Std.U32 130#usize)
  (bit_tab : Array Std.U64 130#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee256.vector.write_support_to_vector_loop1.body
      weight index_tab bit_tab iter1 v1)
    (iter, v)
/-- [gamgee::gamgee256::vector::write_support_to_vector]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 141:0-165:1
    Visibility: public -/
def gamgee256.vector.write_support_to_vector
  (support : Array Std.U32 130#usize) (weight : Std.Usize) :
  Result (Array Std.U64 1296#usize)
  := do
  let v := Array.repeat 1296#usize 0#u64
  let index_tab := Array.repeat 130#usize 0#u32
  let bit_tab := Array.repeat 130#usize 0#u64
  let (index_tab1, bit_tab1) ←
    gamgee256.vector.write_support_to_vector_loop0
      { start := 0#usize, «end» := weight } support index_tab bit_tab
  let i ← gamgee256.params.VEC_N_WORDS
  let v1 ←
    gamgee256.vector.write_support_to_vector_loop1
      { start := 0#usize, «end» := i } weight v index_tab1 bit_tab1
  let _ ← ct.zeroize_u32 index_tab1
  let _ ← ct.zeroize_u64 bit_tab1
  ok v1
/-- [gamgee::gamgee256::vector::sample_support1]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 168:0-170:1
    Visibility: public -/
def gamgee256.vector.sample_support1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 130#usize) × Clause0_Xof)
  := do
  gamgee256.vector.generate_random_support1 hashHasherInst xof weight
/-- [gamgee::gamgee256::vector::sample_support2]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 173:0-179:1
    Visibility: public -/
def gamgee256.vector.sample_support2
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (xof : Clause0_Xof) (weight : Std.Usize) :
  Result ((Array Std.U32 130#usize) × Clause0_Xof)
  := do
  let bytes := Array.repeat 4680#usize 0#u8
  let i ← gamgee256.vector.DRAW_BYTES
  let i1 ← i * weight
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := i1 }
  let (xof1, s1) ← hashHasherInst.read xof s
  let bytes1 := index_mut_back s1
  let s2 ← lift (Array.to_slice bytes1)
  let support ← gamgee256.vector.support2_from_bytes s2 weight
  let _ ← ct.zeroize_u8 bytes1
  ok (support, xof1)
/-- [gamgee::gamgee256::vector::compare]: loop body 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.vector.compare_loop.body
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L)
  (iter : core.ops.range.Range Std.Usize) (r : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (UScalar.cast .U16 i3)
    let r1 ← lift (r ||| i4)
    ok (cont (iter1, r1))
/-- [gamgee::gamgee256::vector::compare]: loop 0:
    Source: 'src/gamgee256/../generic/vector.rs', lines 185:4-187:5
    Visibility: public -/
@[rust_loop]
def gamgee256.vector.compare_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 L)
  (b : Array Std.U8 L) (r : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, r1) => gamgee256.vector.compare_loop.body a b iter1 r1)
    (iter, r)
/-- [gamgee::gamgee256::vector::compare]:
    Source: 'src/gamgee256/../generic/vector.rs', lines 183:0-189:1
    Visibility: public -/
def gamgee256.vector.compare
  {L : Std.Usize} (a : Array Std.U8 L) (b : Array Std.U8 L) :
  Result Std.U8
  := do
  let r ←
    gamgee256.vector.compare_loop { start := 0#usize, «end» := L } a b
      256#u16
  let i ← lift (core.num.U16.wrapping_sub r 1#u16)
  let i1 ← i >>> 8#i32
  ok (UScalar.cast .U8 i1)
/-- [gamgee::gamgee256::dense::parity]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 25:0-34:1 -/
def gamgee256.dense.parity (x : Std.U64) : Result Std.U64 := do
  let i ← x >>> 32#i32
  let p ← lift (x ^^^ i)
  let i1 ← p >>> 16#i32
  let p1 ← lift (p ^^^ i1)
  let i2 ← p1 >>> 8#i32
  let p2 ← lift (p1 ^^^ i2)
  let i3 ← p2 >>> 4#i32
  let p3 ← lift (p2 ^^^ i3)
  let i4 ← p3 >>> 2#i32
  let p4 ← lift (p3 ^^^ i4)
  let i5 ← p4 >>> 1#i32
  let p5 ← lift (p4 ^^^ i5)
  ok (p5 &&& 1#u64)
/-- [gamgee::gamgee256::dense::parity_and]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.parity_and_loop.body
  (a : Array Std.U64 1296#usize) (b : Array Std.U64 1296#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some w =>
    let i ← Array.index_usize a w
    let i1 ← Array.index_usize b w
    let i2 ← lift (i &&& i1)
    let acc1 ← lift (acc ^^^ i2)
    ok (cont (iter1, acc1))
/-- [gamgee::gamgee256::dense::parity_and]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 40:4-42:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.parity_and_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 1296#usize)
  (b : Array Std.U64 1296#usize) (acc : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, acc1) => gamgee256.dense.parity_and_loop.body a b iter1 acc1)
    (iter, acc)
/-- [gamgee::gamgee256::dense::parity_and]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 38:0-44:1
    Visibility: public -/
def gamgee256.dense.parity_and
  (a : Array Std.U64 1296#usize) (b : Array Std.U64 1296#usize) :
  Result Std.U64
  := do
  let i ← gamgee256.params.VEC_N_WORDS
  let acc ←
    gamgee256.dense.parity_and_loop { start := 0#usize, «end» := i } a b
      0#u64
  gamgee256.dense.parity acc
/-- [gamgee::gamgee256::dense::xor_into]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop_body]
def gamgee256.dense.xor_into_loop.body
  (v : Array Std.U64 1296#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U64 1296#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    1296#usize)) (Array Std.U64 1296#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some w =>
    let i ← Array.index_usize v w
    let i1 ← Array.index_usize o w
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update o w i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::dense::xor_into]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 48:4-50:5 -/
@[rust_loop]
def gamgee256.dense.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U64 1296#usize)
  (v : Array Std.U64 1296#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  loop
    (fun (iter1, o1) => gamgee256.dense.xor_into_loop.body v iter1 o1)
    (iter, o)
/-- [gamgee::gamgee256::dense::xor_into]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 47:0-51:1 -/
def gamgee256.dense.xor_into
  (o : Array Std.U64 1296#usize) (v : Array Std.U64 1296#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  let i ← gamgee256.params.VEC_N_WORDS
  gamgee256.dense.xor_into_loop { start := 0#usize, «end» := i } o v
/-- [gamgee::gamgee256::dense::dense_rows]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.dense_rows_loop.body
  {R : Std.Usize} (supports : Array (Array Std.U32 130#usize) R)
  (weight : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Array (Array Std.U64 1296#usize) R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) R)) (Array (Array Std.U64 1296#usize) R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let a ← Array.index_usize supports i
    let a1 ← gamgee256.vector.write_support_to_vector a weight
    let a2 ← Array.update rows i a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::dense::dense_rows]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 57:4-59:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.dense_rows_loop
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (supports : Array (Array Std.U32 130#usize) R) (weight : Std.Usize)
  (rows : Array (Array Std.U64 1296#usize) R) :
  Result (Array (Array Std.U64 1296#usize) R)
  := do
  loop
    (fun (iter1, rows1) => gamgee256.dense.dense_rows_loop.body supports weight
      iter1 rows1)
    (iter, rows)
/-- [gamgee::gamgee256::dense::dense_rows]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 55:0-61:1
    Visibility: public -/
def gamgee256.dense.dense_rows
  {R : Std.Usize} (supports : Array (Array Std.U32 130#usize) R)
  (weight : Std.Usize) :
  Result (Array (Array Std.U64 1296#usize) R)
  := do
  let a := Array.repeat 1296#usize 0#u64
  let rows ←
    heap.filled R (core.clone.CloneArray 1296#usize core.clone.CloneU64) a
  gamgee256.dense.dense_rows_loop { start := 0#usize, «end» := R } supports
    weight rows
/-- [gamgee::gamgee256::gamgee::ROW_DOMAIN]
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 18:0-18:32
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.gamgee.ROW_DOMAIN : Std.U8 := 4#u8
/-- [gamgee::gamgee256::gamgee::expand_row_bytes]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 27:0-33:1
    Visibility: public -/
def gamgee256.gamgee.expand_row_bytes
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U8 10368#usize) :
  Result (Array Std.U8 10368#usize)
  := do
  let i1 ← lift (UScalar.cast .U32 i)
  let index ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice seed_ek)
  let s1 ← lift (Array.to_slice index)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ gamgee256.gamgee.ROW_DOMAIN ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let xof ← hashHasherInst.shake256 s3
  let _ ← ct.zeroize_u8 index
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← hashHasherInst.read xof s4
  ok (to_slice_mut_back s5)
/-- [gamgee::gamgee256::dense::key_row]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.key_row_loop0.body
  (x_i : Array Std.U64 1296#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 1296#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    1296#usize)) (Array Std.U64 1296#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize x_i w
    let a ← Array.update out w i
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::dense::key_row]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 70:4-72:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.key_row_loop0
  (iter : core.ops.range.Range Std.Usize) (x_i : Array Std.U64 1296#usize)
  (out : Array Std.U64 1296#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  loop
    (fun (iter1, out1) => gamgee256.dense.key_row_loop0.body x_i iter1 out1)
    (iter, out)
/-- [gamgee::gamgee256::dense::key_row]: loop body 1:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.key_row_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (y_i : Array Std.U32 130#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 1296#usize) (bytes : Array Std.U8 10368#usize)
  (row : Array Std.U64 1296#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    1296#usize) × (Array Std.U8 10368#usize) × (Array Std.U64 1296#usize))
    ((Array Std.U64 1296#usize) × (Array Std.U8 10368#usize) × (Array Std.U64
    1296#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bytes, row))
  | some t =>
    let i ← Array.index_usize y_i t
    let i1 ← lift (UScalar.cast .Usize i)
    let bytes1 ←
      gamgee256.gamgee.expand_row_bytes hashHasherInst seed_ek i1 bytes
    let row1 ← util.load_le_at row bytes1 0#usize
    let out1 ← gamgee256.dense.xor_into out row1
    ok (cont (iter1, out1, bytes1, row1))
/-- [gamgee::gamgee256::dense::key_row]: loop 1:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 73:4-77:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.key_row_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) (y_i : Array Std.U32 130#usize)
  (out : Array Std.U64 1296#usize) (bytes : Array Std.U8 10368#usize)
  (row : Array Std.U64 1296#usize) :
  Result ((Array Std.U64 1296#usize) × (Array Std.U8 10368#usize) × (Array
    Std.U64 1296#usize))
  := do
  loop
    (fun (iter1, out1, bytes1, row1) => gamgee256.dense.key_row_loop1.body
      hashHasherInst seed_ek y_i iter1 out1 bytes1 row1)
    (iter, out, bytes, row)
/-- [gamgee::gamgee256::dense::key_row]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 67:0-80:1
    Visibility: public -/
def gamgee256.dense.key_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x_i : Array Std.U64 1296#usize) (y_i : Array Std.U32 130#usize)
  (out : Array Std.U64 1296#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  let bytes := Array.repeat 10368#usize 0#u8
  let row := Array.repeat 1296#usize 0#u64
  let i ← gamgee256.params.VEC_N_WORDS
  let out1 ←
    gamgee256.dense.key_row_loop0 { start := 0#usize, «end» := i } x_i out
  let (out2, bytes1, row1) ←
    gamgee256.dense.key_row_loop1 hashHasherInst
      { start := 0#usize, «end» := gamgee256.params.OMEGA } seed_ek y_i out1
      bytes row
  let _ ← ct.zeroize_u8 bytes1
  let _ ← ct.zeroize_u64 row1
  ok out2
/-- [gamgee::gamgee256::params::A]
    Source: 'src/gamgee256/params.rs', lines 14:0-14:25
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.params.A : Std.Usize := 128#usize
/-- [gamgee::gamgee256::dense::key_rows]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.key_rows_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 1296#usize) 128#usize)
  (y : Array (Array Std.U32 130#usize) 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 128#usize)) (Array (Array Std.U64 1296#usize)
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let a ← Array.index_usize x i
    let a1 ← Array.index_usize y i
    let (a2, index_mut_back) ← Array.index_mut_usize s i
    let a3 ← gamgee256.dense.key_row hashHasherInst seed_ek a a1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee256::dense::key_rows]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 85:4-87:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.key_rows_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 1296#usize) 128#usize)
  (y : Array (Array Std.U32 130#usize) 128#usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize) :
  Result (Array (Array Std.U64 1296#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee256.dense.key_rows_loop.body hashHasherInst
      seed_ek x y iter1 s1)
    (iter, s)
/-- [gamgee::gamgee256::dense::key_rows]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 83:0-89:1
    Visibility: public -/
def gamgee256.dense.key_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (x : Array (Array Std.U64 1296#usize) 128#usize)
  (y : Array (Array Std.U32 130#usize) 128#usize) :
  Result (Array (Array Std.U64 1296#usize) 128#usize)
  := do
  let a := Array.repeat 1296#usize 0#u64
  let s ←
    heap.filled 128#usize (core.clone.CloneArray 1296#usize
      core.clone.CloneU64) a
  gamgee256.dense.key_rows_loop hashHasherInst
    { start := 0#usize, «end» := gamgee256.params.A } seed_ek x y s
/-- [gamgee::gamgee256::params::C]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 8:0-8:36
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.C : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee256.params.N2 gamgee256.params.A
/-- [gamgee::gamgee256::params::B]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 10:0-10:28
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.B : Result Std.Usize := do
  let i ← gamgee256.params.C
  gamgee256.params.N1 * i
/-- [gamgee::gamgee256::gamgee::expand_row]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 36:0-40:1
    Visibility: public -/
def gamgee256.gamgee.expand_row
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize) (i : Std.Usize)
  (out : Array Std.U64 1296#usize) :
  Result (Array Std.U64 1296#usize)
  := do
  let bytes := Array.repeat 10368#usize 0#u8
  let bytes1 ←
    gamgee256.gamgee.expand_row_bytes hashHasherInst seed_ek i bytes
  util.load_le_at out bytes1 0#usize
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop body 1:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.ciphertext_rows_loop0_loop0.body
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (row : Array Std.U64 1296#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 168#usize)) (Array (Array Std.U64 1296#usize)
    168#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let a ← Array.index_usize r2 j
    let i ← gamgee256.dense.parity_and a row
    let i1 ← l % 64#usize
    let i2 ← i <<< i1
    let i3 ← l / 64#usize
    let a1 ← Array.index_usize u j
    let i4 ← Array.index_usize a1 i3
    let i5 ← lift (i4 ||| i2)
    let (a2, index_mut_back) ← Array.index_mut_usize u j
    let a3 ← Array.update a2 i3 i5
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop 1:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 97:8-99:9
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.ciphertext_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (row : Array Std.U64 1296#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 1296#usize) 168#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee256.dense.ciphertext_rows_loop0_loop0.body r2 row
      l iter1 u1)
    (iter, u)
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.ciphertext_rows_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (row : Array Std.U64 1296#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 168#usize) × (Array Std.U64 1296#usize)) (Array (Array
    Std.U64 1296#usize) 168#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some l =>
    let row1 ← gamgee256.gamgee.expand_row hashHasherInst seed_ek l row
    let i ← gamgee256.params.B
    let u1 ←
      gamgee256.dense.ciphertext_rows_loop0_loop0
        { start := 0#usize, «end» := i } r2 u row1 l
    ok (cont (iter1, u1, row1))
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 95:4-100:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.ciphertext_rows_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (row : Array Std.U64 1296#usize) :
  Result (Array (Array Std.U64 1296#usize) 168#usize)
  := do
  loop
    (fun (iter1, u1, row1) => gamgee256.dense.ciphertext_rows_loop0.body
      hashHasherInst seed_ek r2 iter1 u1 row1)
    (iter, u, row)
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop body 2:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.ciphertext_rows_loop1.body
  (r1 : Array (Array Std.U64 1296#usize) 168#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 168#usize)) (Array (Array Std.U64 1296#usize)
    168#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let a1 ← Array.index_usize r1 j
    let a2 ← gamgee256.dense.xor_into a a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))
/-- [gamgee::gamgee256::dense::ciphertext_rows]: loop 2:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 101:4-103:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.ciphertext_rows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r1 : Array (Array Std.U64 1296#usize) 168#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (Array (Array Std.U64 1296#usize) 168#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee256.dense.ciphertext_rows_loop1.body r1 iter1 u1)
    (iter, u)
/-- [gamgee::gamgee256::dense::ciphertext_rows]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 92:0-105:1
    Visibility: public -/
def gamgee256.dense.ciphertext_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_ek : Array Std.U8 32#usize)
  (r1 : Array (Array Std.U64 1296#usize) 168#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (Array (Array Std.U64 1296#usize) 168#usize)
  := do
  let a := Array.repeat 1296#usize 0#u64
  let u ←
    heap.filled 168#usize (core.clone.CloneArray 1296#usize
      core.clone.CloneU64) a
  let row := Array.repeat 1296#usize 0#u64
  let u1 ←
    gamgee256.dense.ciphertext_rows_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee256.params.N } seed_ek r2 u row
  let i ← gamgee256.params.B
  gamgee256.dense.ciphertext_rows_loop1 { start := 0#usize, «end» := i } r1
    u1
/-- [gamgee::gamgee256::params::N1N2]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 6:0-6:32
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.N1N2 : Result Std.Usize :=
  gamgee256.params.N1 * gamgee256.params.N2
/-- [gamgee::gamgee256::gamgee::cell]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 44:0-48:1
    Visibility: public -/
def gamgee256.gamgee.cell
  (p : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let k ← p / gamgee256.params.N2
  let t ← p % gamgee256.params.N2
  let i ← t % gamgee256.params.A
  let i1 ← gamgee256.params.C
  let i2 ← k * i1
  let i3 ← t / gamgee256.params.A
  let i4 ← i2 + i3
  ok (i, i4)
/-- [gamgee::gamgee256::dense::masked_codeword]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.masked_codeword_loop.body
  (s : Array (Array Std.U64 1296#usize) 128#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 336#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    336#usize)) (Array Std.U64 336#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let (i, j) ← gamgee256.gamgee.cell p
    let a ← Array.index_usize s i
    let a1 ← Array.index_usize r2 j
    let i1 ← gamgee256.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize v i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update v i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::dense::masked_codeword]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 110:4-113:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.masked_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (v : Array Std.U64 336#usize) :
  Result (Array Std.U64 336#usize)
  := do
  loop
    (fun (iter1, v1) => gamgee256.dense.masked_codeword_loop.body s r2 iter1
      v1)
    (iter, v)
/-- [gamgee::gamgee256::dense::masked_codeword]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 108:0-115:1
    Visibility: public -/
def gamgee256.dense.masked_codeword
  (s : Array (Array Std.U64 1296#usize) 128#usize)
  (r2 : Array (Array Std.U64 1296#usize) 168#usize)
  (cw : Array Std.U64 336#usize) :
  Result (Array Std.U64 336#usize)
  := do
  let i ← gamgee256.params.N1N2
  gamgee256.dense.masked_codeword_loop { start := 0#usize, «end» := i } s r2
    cw
/-- [gamgee::gamgee256::dense::noisy_codeword]: loop body 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.dense.noisy_codeword_loop.body
  (y : Array (Array Std.U64 1296#usize) 128#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (iter : core.ops.range.Range Std.Usize) (noisy : Array Std.U64 336#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    336#usize)) (Array Std.U64 336#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done noisy)
  | some p =>
    let (i, j) ← gamgee256.gamgee.cell p
    let a ← Array.index_usize y i
    let a1 ← Array.index_usize u j
    let i1 ← gamgee256.dense.parity_and a a1
    let i2 ← p % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← p / 64#usize
    let i5 ← Array.index_usize noisy i4
    let i6 ← lift (i5 ^^^ i3)
    let a2 ← Array.update noisy i4 i6
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::dense::noisy_codeword]: loop 0:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 120:4-123:5
    Visibility: public -/
@[rust_loop]
def gamgee256.dense.noisy_codeword_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 1296#usize) 128#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (noisy : Array Std.U64 336#usize) :
  Result (Array Std.U64 336#usize)
  := do
  loop
    (fun (iter1, noisy1) => gamgee256.dense.noisy_codeword_loop.body y u iter1
      noisy1)
    (iter, noisy)
/-- [gamgee::gamgee256::dense::noisy_codeword]:
    Source: 'src/gamgee256/../scheme/dense.rs', lines 118:0-125:1
    Visibility: public -/
def gamgee256.dense.noisy_codeword
  (y : Array (Array Std.U64 1296#usize) 128#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize)
  (v : Array Std.U64 336#usize) :
  Result (Array Std.U64 336#usize)
  := do
  let i ← gamgee256.params.N1N2
  gamgee256.dense.noisy_codeword_loop { start := 0#usize, «end» := i } y u v
/-- [gamgee::gamgee256::gamgee::THETA_DOMAIN]
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 20:0-20:34
    Visibility: public -/
@[global_simps, irreducible] def gamgee256.gamgee.THETA_DOMAIN : Std.U8 := 6#u8
/-- [gamgee::gamgee256::params::VEC_N1N2_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 26:0-26:51
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.VEC_N1N2_BYTES : Result Std.Usize := do
  let i ← gamgee256.params.N1N2
  core.num.Usize.div_ceil i 8#usize
/-- [gamgee::gamgee256::params::VEC_N_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 24:0-24:45
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.VEC_N_BYTES : Result Std.Usize :=
  core.num.Usize.div_ceil gamgee256.params.N 8#usize
/-- [gamgee::gamgee256::gamgee::sample_key_secrets]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.sample_key_secrets_loop0.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 130#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 130#usize) 128#usize)) (Clause0_Xof × (Array (Array
    Std.U32 130#usize) 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xof, y))
  | some i =>
    let (a, xof1) ←
      gamgee256.vector.sample_support1 hashHasherInst xof
        gamgee256.params.OMEGA
    let a1 ← Array.update y i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee256::gamgee::sample_key_secrets]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 62:4-64:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.sample_key_secrets_loop0
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (y : Array (Array Std.U32 130#usize) 128#usize) :
  Result (Clause0_Xof × (Array (Array Std.U32 130#usize) 128#usize))
  := do
  loop
    (fun (iter1, xof1, y1) => gamgee256.gamgee.sample_key_secrets_loop0.body
      hashHasherInst iter1 xof1 y1)
    (iter, xof, y)
/-- [gamgee::gamgee256::gamgee::sample_key_secrets]: loop body 1:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.sample_key_secrets_loop1.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 130#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 130#usize) 128#usize)) (Array (Array Std.U32
    130#usize) 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (a, xof1) ←
      gamgee256.vector.sample_support1 hashHasherInst xof
        gamgee256.params.OMEGA
    let a1 ← Array.update x i a
    ok (cont (iter1, xof1, a1))
/-- [gamgee::gamgee256::gamgee::sample_key_secrets]: loop 1:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 67:4-69:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.sample_key_secrets_loop1
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (x : Array (Array Std.U32 130#usize) 128#usize) :
  Result (Array (Array Std.U32 130#usize) 128#usize)
  := do
  loop
    (fun (iter1, xof1, x1) => gamgee256.gamgee.sample_key_secrets_loop1.body
      hashHasherInst iter1 xof1 x1)
    (iter, xof, x)
/-- [gamgee::gamgee256::gamgee::sample_key_secrets]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 59:0-71:1
    Visibility: public -/
def gamgee256.gamgee.sample_key_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_dk : Array Std.U8 32#usize) (with_x : Bool) :
  Result gamgee256.gamgee.KeySecrets
  := do
  let s ← lift (Array.to_slice seed_dk)
  let xof ← gamgee256.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 130#usize 0#u32
  let y ←
    heap.filled 128#usize (core.clone.CloneArray 130#usize core.clone.CloneU32)
      a
  let (xof1, y1) ←
    gamgee256.gamgee.sample_key_secrets_loop0 hashHasherInst
      { start := 0#usize, «end» := gamgee256.params.A } xof y
  let x_rows ← if with_x
                 then ok gamgee256.params.A
                 else ok 0#usize
  let a1 := Array.repeat 130#usize 0#u32
  let x ←
    heap.filled 128#usize (core.clone.CloneArray 130#usize core.clone.CloneU32)
      a1
  let x1 ←
    gamgee256.gamgee.sample_key_secrets_loop1 hashHasherInst
      { start := 0#usize, «end» := x_rows } xof1 x
  ok { y := y1, x := x1 }
/-- [gamgee::gamgee256::params::SEED_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 21:0-21:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.SEED_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee256::gamgee::sample_encrypt_secrets]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.sample_encrypt_secrets_loop.body
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 130#usize) 168#usize)
  (r1 : Array (Array Std.U32 130#usize) 168#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Xof ×
    (Array (Array Std.U32 130#usize) 168#usize) × (Array (Array Std.U32
    130#usize) 168#usize)) ((Array (Array Std.U32 130#usize) 168#usize) ×
    (Array (Array Std.U32 130#usize) 168#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r2, r1))
  | some j =>
    let (a, xof1) ←
      gamgee256.vector.sample_support2 hashHasherInst xof
        gamgee256.params.OMEGA_R
    let a1 ← Array.update r2 j a
    let (a2, xof2) ←
      gamgee256.vector.sample_support2 hashHasherInst xof1
        gamgee256.params.OMEGA_R
    let a3 ← Array.update r1 j a2
    ok (cont (iter1, xof2, a1, a3))
/-- [gamgee::gamgee256::gamgee::sample_encrypt_secrets]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 87:4-90:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.sample_encrypt_secrets_loop
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (iter : core.ops.range.Range Std.Usize) (xof : Clause0_Xof)
  (r2 : Array (Array Std.U32 130#usize) 168#usize)
  (r1 : Array (Array Std.U32 130#usize) 168#usize) :
  Result ((Array (Array Std.U32 130#usize) 168#usize) × (Array (Array Std.U32
    130#usize) 168#usize))
  := do
  loop
    (fun (iter1, xof1, r21, r11) =>
      gamgee256.gamgee.sample_encrypt_secrets_loop.body hashHasherInst iter1
      xof1 r21 r11)
    (iter, xof, r2, r1)
/-- [gamgee::gamgee256::gamgee::sample_encrypt_secrets]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 77:0-92:1
    Visibility: public -/
def gamgee256.gamgee.sample_encrypt_secrets
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (theta : Array Std.U8 64#usize) :
  Result ((Array (Array Std.U32 130#usize) 168#usize) × (Array (Array Std.U32
    130#usize) 168#usize))
  := do
  let xof ←
    if gamgee256.params.THETA_BYTES = gamgee256.params.SEED_BYTES
    then
      do
      let s ← lift (Array.to_slice theta)
      gamgee256.symmetric.xof_init_dom_sep hashHasherInst s
        gamgee256.gamgee.THETA_DOMAIN
    else
      do
      let s ← lift (Array.to_slice theta)
      gamgee256.symmetric.xof_init hashHasherInst s
  let a := Array.repeat 130#usize 0#u32
  let r2 ←
    heap.filled 168#usize (core.clone.CloneArray 130#usize core.clone.CloneU32)
      a
  let a1 := Array.repeat 130#usize 0#u32
  let r1 ←
    heap.filled 168#usize (core.clone.CloneArray 130#usize core.clone.CloneU32)
      a1
  let i ← gamgee256.params.B
  gamgee256.gamgee.sample_encrypt_secrets_loop hashHasherInst
    { start := 0#usize, «end» := i } xof r2 r1
/-- [gamgee::gamgee256::gamgee::key_rows_from_ek]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.key_rows_from_ek_loop.body
  (ek : Array Std.U8 1327136#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 128#usize)) (Array (Array Std.U64 1296#usize)
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize s i
    let i1 ← gamgee256.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee256.params.SEED_BYTES + i2
    let a1 ← util.load_le_at a ek i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::gamgee::key_rows_from_ek]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 97:4-99:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.key_rows_from_ek_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 1327136#usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize) :
  Result (Array (Array Std.U64 1296#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => gamgee256.gamgee.key_rows_from_ek_loop.body ek iter1
      s1)
    (iter, s)
/-- [gamgee::gamgee256::gamgee::key_rows_from_ek]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 95:0-101:1
    Visibility: public -/
def gamgee256.gamgee.key_rows_from_ek
  (ek : Array Std.U8 1327136#usize) :
  Result (Array (Array Std.U64 1296#usize) 128#usize)
  := do
  let a := Array.repeat 1296#usize 0#u64
  let s ←
    heap.filled 128#usize (core.clone.CloneArray 1296#usize
      core.clone.CloneU64) a
  gamgee256.gamgee.key_rows_from_ek_loop
    { start := 0#usize, «end» := gamgee256.params.A } ek s
/-- [gamgee::gamgee256::gamgee::parse_ciphertext]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.parse_ciphertext_loop.body
  (c : Array Std.U8 1744544#usize) (iter : core.ops.range.Range Std.Usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U64 1296#usize) 168#usize)) (Array (Array Std.U64 1296#usize)
    168#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let (a, index_mut_back) ← Array.index_mut_usize u j
    let i ← gamgee256.params.VEC_N_BYTES
    let i1 ← j * i
    let a1 ← util.load_le_at a c i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))
/-- [gamgee::gamgee256::gamgee::parse_ciphertext]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 107:4-109:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.parse_ciphertext_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 1744544#usize)
  (u : Array (Array Std.U64 1296#usize) 168#usize) :
  Result (Array (Array Std.U64 1296#usize) 168#usize)
  := do
  loop
    (fun (iter1, u1) => gamgee256.gamgee.parse_ciphertext_loop.body c iter1 u1)
    (iter, u)
/-- [gamgee::gamgee256::gamgee::parse_ciphertext]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 105:0-113:1
    Visibility: public -/
def gamgee256.gamgee.parse_ciphertext
  (c : Array Std.U8 1744544#usize) :
  Result ((Array (Array Std.U64 1296#usize) 168#usize) × (Array Std.U64
    336#usize))
  := do
  let a := Array.repeat 1296#usize 0#u64
  let u ←
    heap.filled 168#usize (core.clone.CloneArray 1296#usize
      core.clone.CloneU64) a
  let i ← gamgee256.params.B
  let u1 ←
    gamgee256.gamgee.parse_ciphertext_loop { start := 0#usize, «end» := i } c
      u
  let v := Array.repeat 336#usize 0#u64
  let i1 ← gamgee256.params.VEC_N_BYTES
  let i2 ← i * i1
  let v1 ← util.load_le_at v c i2
  ok (u1, v1)
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.pke_keygen_loop0.body
  (keypair_seed : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seed_dk, seed_ek))
  | some i =>
    let i1 ← Array.index_usize keypair_seed i
    let a ← Array.update seed_dk i i1
    let i2 ← gamgee256.params.SEED_BYTES + i
    let i3 ← Array.index_usize keypair_seed i2
    let a1 ← Array.update seed_ek i i3
    ok (cont (iter1, a, a1))
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 121:4-124:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.pke_keygen_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keypair_seed : Array Std.U8 64#usize) (seed_dk : Array Std.U8 32#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seed_dk1, seed_ek1) => gamgee256.gamgee.pke_keygen_loop0.body
      keypair_seed iter1 seed_dk1 seed_ek1)
    (iter, seed_dk, seed_ek)
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop body 1:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.pke_keygen_loop1.body
  (seed_ek : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (ek : Array Std.U8 1327136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1327136#usize)) (Array Std.U8 1327136#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← Array.index_usize seed_ek i
    let a ← Array.update ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop 1:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 134:4-136:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.pke_keygen_loop1
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 1327136#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 1327136#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee256.gamgee.pke_keygen_loop1.body seed_ek iter1
      ek1)
    (iter, ek)
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop body 2:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.pke_keygen_loop2.body
  (s : Array (Array Std.U64 1296#usize) 128#usize)
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 1327136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1327136#usize)) (Array Std.U8 1327136#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ek)
  | some i =>
    let i1 ← gamgee256.params.VEC_N_BYTES
    let i2 ← i * i1
    let i3 ← gamgee256.params.SEED_BYTES + i2
    let a ← Array.index_usize s i
    let ek1 ← util.store_le_at ek i3 a
    ok (cont (iter1, ek1))
/-- [gamgee::gamgee256::gamgee::pke_keygen]: loop 2:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 137:4-139:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.pke_keygen_loop2
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 1327136#usize)
  (s : Array (Array Std.U64 1296#usize) 128#usize) :
  Result (Array Std.U8 1327136#usize)
  := do
  loop
    (fun (iter1, ek1) => gamgee256.gamgee.pke_keygen_loop2.body s iter1 ek1)
    (iter, ek)
/-- [gamgee::gamgee256::gamgee::pke_keygen]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 117:0-141:1
    Visibility: public -/
def gamgee256.gamgee.pke_keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_pke : Array Std.U8 32#usize)
  (ek : Array Std.U8 1327136#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 1327136#usize))
  := do
  let keypair_seed ← gamgee256.symmetric.hash_i hashHasherInst seed_pke
  let seed_dk := Array.repeat 32#usize 0#u8
  let seed_ek := Array.repeat 32#usize 0#u8
  let (seed_dk1, seed_ek1) ←
    gamgee256.gamgee.pke_keygen_loop0
      { start := 0#usize, «end» := gamgee256.params.SEED_BYTES } keypair_seed
      seed_dk seed_ek
  let _ ← ct.zeroize_u8 keypair_seed
  let secrets ←
    gamgee256.gamgee.sample_key_secrets hashHasherInst seed_dk1 true
  let x ← gamgee256.dense.dense_rows secrets.x gamgee256.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.x
  let s ← gamgee256.dense.key_rows hashHasherInst seed_ek1 x secrets.y
  let _ ← ct.zeroize_rows_u32 secrets.y
  let _ ← ct.zeroize_rows_u64 x
  let ek1 ←
    gamgee256.gamgee.pke_keygen_loop1
      { start := 0#usize, «end» := gamgee256.params.SEED_BYTES } ek seed_ek1
  let ek2 ←
    gamgee256.gamgee.pke_keygen_loop2
      { start := 0#usize, «end» := gamgee256.params.A } ek1 s
  ok (seed_dk1, ek2)
/-- [gamgee::gamgee256::gamgee::pke_encrypt_rows]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.pke_encrypt_rows_loop.body
  (ek : Array Std.U8 1327136#usize) (iter : core.ops.range.Range Std.Usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seed_ek)
  | some i =>
    let i1 ← Array.index_usize ek i
    let a ← Array.update seed_ek i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::gamgee::pke_encrypt_rows]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 152:4-154:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.pke_encrypt_rows_loop
  (iter : core.ops.range.Range Std.Usize) (ek : Array Std.U8 1327136#usize)
  (seed_ek : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, seed_ek1) => gamgee256.gamgee.pke_encrypt_rows_loop.body ek
      iter1 seed_ek1)
    (iter, seed_ek)
/-- [gamgee::gamgee256::gamgee::pke_encrypt_rows]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 150:0-168:1
    Visibility: public -/
def gamgee256.gamgee.pke_encrypt_rows
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 1327136#usize) (m : Array Std.U8 32#usize)
  (theta : Array Std.U8 64#usize) :
  Result gamgee256.gamgee.Encryption
  := do
  let seed_ek := Array.repeat 32#usize 0#u8
  let seed_ek1 ←
    gamgee256.gamgee.pke_encrypt_rows_loop
      { start := 0#usize, «end» := gamgee256.params.SEED_BYTES } ek seed_ek
  let s ← gamgee256.gamgee.key_rows_from_ek ek
  let (r2_supports, r1_supports) ←
    gamgee256.gamgee.sample_encrypt_secrets hashHasherInst theta
  let r2 ← gamgee256.dense.dense_rows r2_supports gamgee256.params.OMEGA_R
  let r1 ← gamgee256.dense.dense_rows r1_supports gamgee256.params.OMEGA_R
  let _ ← ct.zeroize_rows_u32 r2_supports
  let _ ← ct.zeroize_rows_u32 r1_supports
  let u ← gamgee256.dense.ciphertext_rows hashHasherInst seed_ek1 r1 r2
  let cw ← gamgee256.code.encode m
  let v ← gamgee256.dense.masked_codeword s r2 cw
  let _ ← ct.zeroize_rows_u64 r2
  let _ ← ct.zeroize_rows_u64 r1
  let _ ← ct.zeroize_u64 cw
  ok { u, v }
/-- [gamgee::gamgee256::gamgee::pke_encrypt]: loop body 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.gamgee.pke_encrypt_loop.body
  (e : gamgee256.gamgee.Encryption) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 1744544#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1744544#usize)) ((Array Std.U8 1744544#usize) ×
    gamgee256.gamgee.Encryption))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, e))
  | some j =>
    let i ← gamgee256.params.VEC_N_BYTES
    let i1 ← j * i
    let a ← Array.index_usize e.u j
    let c1 ← util.store_le_at c i1 a
    ok (cont (iter1, c1))
/-- [gamgee::gamgee256::gamgee::pke_encrypt]: loop 0:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 179:4-181:5
    Visibility: public -/
@[rust_loop]
def gamgee256.gamgee.pke_encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U8 1744544#usize)
  (e : gamgee256.gamgee.Encryption) :
  Result ((Array Std.U8 1744544#usize) × gamgee256.gamgee.Encryption)
  := do
  loop
    (fun (iter1, c1) => gamgee256.gamgee.pke_encrypt_loop.body e iter1 c1)
    (iter, c)
/-- [gamgee::gamgee256::gamgee::pke_encrypt]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 172:0-185:1
    Visibility: public -/
def gamgee256.gamgee.pke_encrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 1327136#usize) (m : Array Std.U8 32#usize)
  (theta : Array Std.U8 64#usize) (c : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 1744544#usize)
  := do
  let e ← gamgee256.gamgee.pke_encrypt_rows hashHasherInst ek m theta
  let i ← gamgee256.params.B
  let (c1, e1) ←
    gamgee256.gamgee.pke_encrypt_loop { start := 0#usize, «end» := i } c e
  let i1 ← gamgee256.params.VEC_N_BYTES
  let i2 ← i * i1
  let c2 ← util.store_le_at c1 i2 e1.v
  let _ ← ct.zeroize_rows_u64 e1.u
  let _ ← ct.zeroize_u64 e1.v
  ok c2
/-- [gamgee::gamgee256::gamgee::pke_decrypt_noisy]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 188:0-196:1
    Visibility: public -/
def gamgee256.gamgee.pke_decrypt_noisy
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 1744544#usize) :
  Result (Array Std.U64 336#usize)
  := do
  let secrets ← gamgee256.gamgee.sample_key_secrets hashHasherInst dk false
  let y ← gamgee256.dense.dense_rows secrets.y gamgee256.params.OMEGA
  let _ ← ct.zeroize_rows_u32 secrets.y
  let (u, v) ← gamgee256.gamgee.parse_ciphertext c
  let noisy ← gamgee256.dense.noisy_codeword y u v
  let _ ← ct.zeroize_rows_u64 y
  ok noisy
/-- [gamgee::gamgee256::gamgee::pke_decrypt]:
    Source: 'src/gamgee256/../scheme/gamgee.rs', lines 199:0-204:1
    Visibility: public -/
def gamgee256.gamgee.pke_decrypt
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize) (c : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let noisy ← gamgee256.gamgee.pke_decrypt_noisy hashHasherInst dk c
  let m ← gamgee256.code.decode noisy
  let _ ← ct.zeroize_u64 noisy
  ok m
/-- [gamgee::gamgee256::params::SALT_BYTES]
    Source: 'src/gamgee256/params.rs', lines 22:0-22:33
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.SALT_BYTES : Std.Usize := 32#usize
/-- [gamgee::gamgee256::params::CIPHERTEXT_BYTES]
    Source: 'src/gamgee256/../scheme/gamgee_params_derived.rs', lines 41:0-41:82
    Visibility: public -/
@[global_simps, irreducible]
def gamgee256.params.CIPHERTEXT_BYTES : Result Std.Usize := do
  let i ← gamgee256.params.B
  let i1 ← gamgee256.params.VEC_N_BYTES
  let i2 ← i * i1
  let i3 ← gamgee256.params.VEC_N1N2_BYTES
  let i4 ← i2 + i3
  i4 + gamgee256.params.SALT_BYTES
/-- [gamgee::gamgee256::kem::SALT_AT]
    Source: 'src/gamgee256/../scheme/kem.rs', lines 15:0-15:53 -/
@[global_simps, irreducible]
def gamgee256.kem.SALT_AT : Result Std.Usize := do
  let i ← gamgee256.params.CIPHERTEXT_BYTES
  i - gamgee256.params.SALT_BYTES
/-- [gamgee::gamgee256::kem::keygen]:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 19:0-29:1
    Visibility: public -/
def gamgee256.kem.keygen
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (seed_kem : Array Std.U8 32#usize) :
  Result ((Array Std.U8 1327136#usize) × (Array Std.U8 32#usize))
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice seed_kem)
  let i ← lift (UScalar.cast .U8 gamgee256.params.K)
  let xof ← gamgee256.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (_, s2) ← hashHasherInst.read xof s1
  let ek ← heap.zeroed 1327136#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek1) ← gamgee256.gamgee.pke_keygen hashHasherInst seed_pke1 ek
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  ok (ek1, seed_kem)
/-- [gamgee::gamgee256::kem::encaps_derand]: loop body 0:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.encaps_derand_loop0.body
  (k_theta : Array Std.U8 96#usize) (iter : core.ops.range.Range Std.Usize)
  (theta : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta)
  | some i =>
    let i1 ← gamgee256.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta i1
    let a ← Array.update theta i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::encaps_derand]: loop 0:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 41:4-43:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.encaps_derand_loop0
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 96#usize)
  (theta : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, theta1) => gamgee256.kem.encaps_derand_loop0.body k_theta
      iter1 theta1)
    (iter, theta)
/-- [gamgee::gamgee256::kem::encaps_derand]: loop body 1:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.encaps_derand_loop1.body
  (salt : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U8 1744544#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1744544#usize)) (Array Std.U8 1744544#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee256.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::encaps_derand]: loop 1:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 46:4-48:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.encaps_derand_loop1
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 32#usize)
  (c : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 1744544#usize)
  := do
  loop
    (fun (iter1, c1) => gamgee256.kem.encaps_derand_loop1.body salt iter1 c1)
    (iter, c)
/-- [gamgee::gamgee256::kem::encaps_derand]: loop body 2:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.encaps_derand_loop2.body
  (k_theta : Array Std.U8 96#usize) (iter : core.ops.range.Range Std.Usize)
  (k : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let i1 ← Array.index_usize k_theta i
    let a ← Array.update k i i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::encaps_derand]: loop 2:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 51:4-53:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.encaps_derand_loop2
  (iter : core.ops.range.Range Std.Usize) (k_theta : Array Std.U8 96#usize)
  (k : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k1) => gamgee256.kem.encaps_derand_loop2.body k_theta iter1
      k1)
    (iter, k)
/-- [gamgee::gamgee256::kem::encaps_derand]:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 33:0-57:1
    Visibility: public -/
def gamgee256.kem.encaps_derand
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (ek : Array Std.U8 1327136#usize) (m : Array Std.U8 32#usize)
  (salt : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 1744544#usize))
  := do
  let h_ek ← gamgee256.symmetric.hash_h hashHasherInst ek
  let k_theta ← gamgee256.symmetric.hash_g hashHasherInst h_ek m salt
  let theta := Array.repeat 64#usize 0#u8
  let theta1 ←
    gamgee256.kem.encaps_derand_loop0
      { start := 0#usize, «end» := gamgee256.params.THETA_BYTES } k_theta
      theta
  let c ← heap.zeroed 1744544#usize
  let c1 ← gamgee256.gamgee.pke_encrypt hashHasherInst ek m theta1 c
  let a ←
    gamgee256.kem.encaps_derand_loop1
      { start := 0#usize, «end» := gamgee256.params.SALT_BYTES } salt c1
  let k := Array.repeat 32#usize 0#u8
  let k1 ←
    gamgee256.kem.encaps_derand_loop2
      { start := 0#usize, «end» := gamgee256.params.SHARED_SECRET_BYTES }
      k_theta k
  let _ ← ct.zeroize_u8 k_theta
  let _ ← ct.zeroize_u8 theta1
  ok (k1, a)
/-- [gamgee::gamgee256::kem::decaps]: loop body 0:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.decaps_loop0.body
  (c_kem : Array Std.U8 1744544#usize) (iter : core.ops.range.Range Std.Usize)
  (salt : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done salt)
  | some i =>
    let i1 ← gamgee256.kem.SALT_AT
    let i2 ← i1 + i
    let i3 ← Array.index_usize c_kem i2
    let a ← Array.update salt i i3
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::decaps]: loop 0:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 72:4-74:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.decaps_loop0
  (iter : core.ops.range.Range Std.Usize) (c_kem : Array Std.U8 1744544#usize)
  (salt : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, salt1) => gamgee256.kem.decaps_loop0.body c_kem iter1 salt1)
    (iter, salt)
/-- [gamgee::gamgee256::kem::decaps]: loop body 1:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.decaps_loop1.body
  (k_theta_prime : Array Std.U8 96#usize)
  (iter : core.ops.range.Range Std.Usize) (theta_prime : Array Std.U8 64#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done theta_prime)
  | some i =>
    let i1 ← gamgee256.params.SHARED_SECRET_BYTES + i
    let i2 ← Array.index_usize k_theta_prime i1
    let a ← Array.update theta_prime i i2
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::decaps]: loop 1:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 81:4-83:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.decaps_loop1
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 96#usize) (theta_prime : Array Std.U8 64#usize)
  :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, theta_prime1) => gamgee256.kem.decaps_loop1.body k_theta_prime
      iter1 theta_prime1)
    (iter, theta_prime)
/-- [gamgee::gamgee256::kem::decaps]: loop body 2:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.decaps_loop2.body
  (salt : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (c_prime : Array Std.U8 1744544#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1744544#usize)) (Array Std.U8 1744544#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c_prime)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← gamgee256.kem.SALT_AT
    let i3 ← i2 + i
    let a ← Array.update c_prime i3 i1
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::decaps]: loop 2:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 86:4-88:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.decaps_loop2
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 32#usize)
  (c_prime : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 1744544#usize)
  := do
  loop
    (fun (iter1, c_prime1) => gamgee256.kem.decaps_loop2.body salt iter1
      c_prime1)
    (iter, c_prime)
/-- [gamgee::gamgee256::kem::decaps]: loop body 3:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop_body]
def gamgee256.kem.decaps_loop3.body
  (k_theta_prime : Array Std.U8 96#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (k_prime : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k_prime)
  | some i =>
    let i1 ← Array.index_usize k_theta_prime i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Array.index_usize k_bar i
    let i4 ← lift (~~~ mask)
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (i2 ^^^ i5)
    let a ← Array.update k_prime i i6
    ok (cont (iter1, a))
/-- [gamgee::gamgee256::kem::decaps]: loop 3:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 95:4-97:5
    Visibility: public -/
@[rust_loop]
def gamgee256.kem.decaps_loop3
  (iter : core.ops.range.Range Std.Usize)
  (k_theta_prime : Array Std.U8 96#usize) (k_bar : Array Std.U8 32#usize)
  (mask : Std.U8) (k_prime : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, k_prime1) => gamgee256.kem.decaps_loop3.body k_theta_prime
      k_bar mask iter1 k_prime1)
    (iter, k_prime)
/-- [gamgee::gamgee256::kem::decaps]:
    Source: 'src/gamgee256/../scheme/kem.rs', lines 62:0-108:1
    Visibility: public -/
def gamgee256.kem.decaps
  {H : Type _} {Clause0_Xof : Type _} (hashHasherInst : hash.Hasher H
  Clause0_Xof) (dk : Array Std.U8 32#usize)
  (c_kem : Array Std.U8 1744544#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let seed_pke := Array.repeat 32#usize 0#u8
  let sigma := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice dk)
  let i ← lift (UScalar.cast .U8 gamgee256.params.K)
  let xof ← gamgee256.symmetric.xof_init_dom_sep hashHasherInst s i
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seed_pke)
  let (xof1, s2) ← hashHasherInst.read xof s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut sigma)
  let (_, s4) ← hashHasherInst.read xof1 s3
  let ek_pke ← heap.zeroed 1327136#usize
  let seed_pke1 := to_slice_mut_back s2
  let (dk_pke, ek_pke1) ←
    gamgee256.gamgee.pke_keygen hashHasherInst seed_pke1 ek_pke
  let salt := Array.repeat 32#usize 0#u8
  let sigma1 := to_slice_mut_back1 s4
  let salt1 ←
    gamgee256.kem.decaps_loop0
      { start := 0#usize, «end» := gamgee256.params.SALT_BYTES } c_kem salt
  let m_prime ← gamgee256.gamgee.pke_decrypt hashHasherInst dk_pke c_kem
  let h_ek ← gamgee256.symmetric.hash_h hashHasherInst ek_pke1
  let k_theta_prime ←
    gamgee256.symmetric.hash_g hashHasherInst h_ek m_prime salt1
  let theta_prime := Array.repeat 64#usize 0#u8
  let theta_prime1 ←
    gamgee256.kem.decaps_loop1
      { start := 0#usize, «end» := gamgee256.params.THETA_BYTES }
      k_theta_prime theta_prime
  let c_prime ← heap.zeroed 1744544#usize
  let c_prime1 ←
    gamgee256.gamgee.pke_encrypt hashHasherInst ek_pke1 m_prime theta_prime1
      c_prime
  let c_prime2 ←
    gamgee256.kem.decaps_loop2
      { start := 0#usize, «end» := gamgee256.params.SALT_BYTES } salt1
      c_prime1
  let k_bar ← gamgee256.symmetric.hash_j hashHasherInst h_ek sigma1 c_kem
  let i1 ← gamgee256.vector.compare c_kem c_prime2
  let i2 ← lift (core.num.U8.wrapping_sub i1 1#u8)
  let mask ← ct.barrier core.marker.CopyU8 i2
  let k_prime := Array.repeat 32#usize 0#u8
  let k_prime1 ←
    gamgee256.kem.decaps_loop3
      { start := 0#usize, «end» := gamgee256.params.SHARED_SECRET_BYTES }
      k_theta_prime k_bar mask k_prime
  let _ ← ct.zeroize_u8 seed_pke1
  let _ ← ct.zeroize_u8 dk_pke
  let _ ← ct.zeroize_u8 sigma1
  let _ ← ct.zeroize_u8 m_prime
  let _ ← ct.zeroize_u8 k_theta_prime
  let _ ← ct.zeroize_u8 theta_prime1
  let _ ← ct.zeroize_u8 k_bar
  let _ ← ct.zeroize_u8 c_prime2
  ok k_prime1
end gamgee
end
end
end
