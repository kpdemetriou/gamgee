module
public import Aeneas
public import GamgeeRustProof.SpecM
import all GamgeeRustProof.SpecM
public import GamgeeProof.DenseM
import all GamgeeProof.DenseM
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
private instance instInhabitedResultExt {α:Type _}:Inhabited (Result α):=⟨fail .panic⟩
@[rust_fun "core::panicking::panic_bounds_check"]
def bNy.bNz.bNA (_ _:Std.Usize):Result Never:=fail .panic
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
@[global_simps,irreducible] def gamgee128.params.bFM:Std.U16:=283#u16
@[global_simps,irreducible]
def gamgee128.gf.bNC:Result Unit:=
 massert (gamgee128.params.bFM=283#u16)
@[global_simps,irreducible]
def gamgee128.params.bFL:Std.Usize:=255#usize
@[global_simps,irreducible]
def gamgee128.reed_solomon.bNO:Result Unit:=do
 let i←gamgee128.params.N1-gamgee128.params.K
 let ab←gamgee128.params.G
 let aa←ab-1#usize
 massert ((¬(i=aa))||(gamgee128.params.bFL=255#usize))
 massert (i=aa)
 ok ()
@[global_simps,irreducible]
def gamgee128.symmetric.bNQ:Result Unit:=do
 let i←gamgee128.params.G_OUTPUT_BYTES
 massert (i>=64#usize)
 massert (i<=128#usize)
 massert (gamgee128.params.SHARED_SECRET_BYTES=32#usize)
@[global_simps,irreducible]
def gamgee128.vector.bNR:Result Unit:=
 massert (gamgee128.params.OMEGA<=gamgee128.params.OMEGA_R)
@[global_simps,irreducible]
def gamgee128.vector.bNS:Result Unit:=do
 massert ((gamgee128.params.SAMPLE2_DRAW_BITS=32#usize)||
  ((gamgee128.params.SAMPLE2_DRAW_BITS=128#usize)||
  ((gamgee128.params.SAMPLE2_DRAW_BITS=224#usize)||
  (gamgee128.params.SAMPLE2_DRAW_BITS=288#usize))))
 if gamgee128.params.SAMPLE2_DRAW_BITS=32#usize
 then ok ()
 else
  if gamgee128.params.SAMPLE2_DRAW_BITS=128#usize
  then ok ()
  else
   if gamgee128.params.SAMPLE2_DRAW_BITS=224#usize
   then ok ()
   else ok ()
@[global_simps,irreducible]
def gamgee128.params.bFO:Result Std.Usize:=do
 let i←gamgee128.params.N1N2
 core.num.Usize.div_ceil i 64#usize
@[global_simps,irreducible]
def gamgee128.gamgee.bNB:Result Unit:=do
 let i←gamgee128.params.VEC_N_WORDS
 let aa←8#usize*i
 let ab←gamgee128.params.VEC_N_BYTES
 massert (ab=aa)
 let af←gamgee128.params.bFO
 let ag←8#usize*af
 let ah←gamgee128.params.VEC_N1N2_BYTES
 massert (ah=ag)
 ok ()
@[global_simps,irreducible]
def gamgee128.params.bFN:Result Std.Usize:=do
 let i←gamgee128.params.VEC_N_BYTES
 let aa←gamgee128.params.A*i
 gamgee128.params.SEED_BYTES+aa
@[global_simps,irreducible]
def gamgee128.params.bND:Std.Usize:=
 gamgee128.params.SEED_BYTES
@[global_simps, irreducible]
def gamgee128.params.bNI : Result Unit := do
 let i ← gamgee128.params.N % 64#usize
 massert (i = 0#usize)
 let aa ← 1#usize <<< 24#i32
 massert (gamgee128.params.N < aa)
 ok ()
@[global_simps,irreducible]
def gamgee128.params.bNJ:Result Unit:=do
 let i←gamgee128.params.N2%128#usize
 massert ((¬(i=0#usize))||(gamgee128.params.N1<=255#usize))
 massert (i=0#usize)
 massert (gamgee128.params.N1>gamgee128.params.K)
 let aa←gamgee128.params.N1-gamgee128.params.K
 let ab←aa%2#usize
 massert (ab=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee128.params.bNK:Result Unit:=do
 let i←gamgee128.params.C
 let aa←gamgee128.params.A*i
 massert (aa>=gamgee128.params.N2)
 let ab←gamgee128.params.N1N2
 let af←ab%64#usize
 massert (af=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee128.params.bNL:Result Unit:=do
 massert (gamgee128.params.OMEGA<=gamgee128.params.OMEGA_R)
 massert (gamgee128.params.OMEGA_R<=gamgee128.params.N)
@[global_simps,irreducible]
def gamgee128.params.bNM:Result Unit:=do
 massert ((gamgee128.params.THETA_BYTES=32#usize)||
  (gamgee128.params.THETA_BYTES=64#usize))
 if gamgee128.params.THETA_BYTES=32#usize
 then ok ()
 else ok ()
@[global_simps,irreducible]
def gamgee128.params.bNE:Result Unit:=do
 let i←gamgee128.params.C
 massert (i=3#usize)
 let aa←gamgee128.params.B
 massert (aa=90#usize)
 let ab←gamgee128.params.N1N2
 massert (ab=7680#usize)
 let af←gamgee128.params.DELTA
 massert (af=7#usize)
@[global_simps,irreducible]
def gamgee128.params.bNF:Result Unit:=do
 let i←gamgee128.params.REJECTION_THRESHOLD
 massert (i=16774016#u32)
 let aa←gamgee128.params.N_MU
 massert (aa=173857#u64)
@[global_simps,irreducible]
def gamgee128.params.bNG:Result Unit:=do
 let i←gamgee128.params.bFN
 massert (i=265600#usize)
 let aa←gamgee128.params.CIPHERTEXT_BYTES
 massert (aa=278896#usize)
@[global_simps,irreducible]
def gamgee128.params.bNH:Result Unit:=do
 let i←gamgee128.params.B
 let aa←gamgee128.params.VEC_N_BYTES
 let ab←i*aa
 massert (ab=277920#usize)
 let af←gamgee128.params.VEC_N1N2_BYTES
 massert (af=960#usize)
@[global_simps,irreducible] def gamgee192.params.bHw:Std.U16:=283#u16
@[global_simps,irreducible]
def gamgee192.gf.bNV:Result Unit:=
 massert (gamgee192.params.bHw=283#u16)
@[global_simps,irreducible]
def gamgee192.params.bHv:Std.Usize:=255#usize
@[global_simps,irreducible]
def gamgee192.reed_solomon.bN6:Result Unit:=do
 let i←gamgee192.params.N1-gamgee192.params.K
 let ab←gamgee192.params.G
 let aa←ab-1#usize
 massert ((¬(i=aa))||(gamgee192.params.bHv=255#usize))
 massert (i=aa)
 ok ()
@[global_simps,irreducible]
def gamgee192.symmetric.bN8:Result Unit:=do
 let i←gamgee192.params.G_OUTPUT_BYTES
 massert (i>=64#usize)
 massert (i<=128#usize)
 massert (gamgee192.params.SHARED_SECRET_BYTES=32#usize)
@[global_simps,irreducible]
def gamgee192.vector.bN9:Result Unit:=
 massert (gamgee192.params.OMEGA<=gamgee192.params.OMEGA_R)
@[global_simps,irreducible]
def gamgee192.vector.bN_:Result Unit:=do
 massert ((gamgee192.params.SAMPLE2_DRAW_BITS=32#usize)||
  ((gamgee192.params.SAMPLE2_DRAW_BITS=128#usize)||
  ((gamgee192.params.SAMPLE2_DRAW_BITS=224#usize)||
  (gamgee192.params.SAMPLE2_DRAW_BITS=288#usize))))
 if gamgee192.params.SAMPLE2_DRAW_BITS=32#usize
 then ok ()
 else
  if gamgee192.params.SAMPLE2_DRAW_BITS=128#usize
  then ok ()
  else
   if gamgee192.params.SAMPLE2_DRAW_BITS=224#usize
   then ok ()
   else ok ()
@[global_simps,irreducible]
def gamgee192.params.bHy:Result Std.Usize:=do
 let i←gamgee192.params.N1N2
 core.num.Usize.div_ceil i 64#usize
@[global_simps,irreducible]
def gamgee192.gamgee.bNU:Result Unit:=do
 let i←gamgee192.params.VEC_N_WORDS
 let aa←8#usize*i
 let ab←gamgee192.params.VEC_N_BYTES
 massert (ab=aa)
 let af←gamgee192.params.bHy
 let ag←8#usize*af
 let ah←gamgee192.params.VEC_N1N2_BYTES
 massert (ah=ag)
 ok ()
@[global_simps,irreducible]
def gamgee192.params.bHx:Result Std.Usize:=do
 let i←gamgee192.params.VEC_N_BYTES
 let aa←gamgee192.params.A*i
 gamgee192.params.SEED_BYTES+aa
@[global_simps,irreducible]
def gamgee192.params.bNW:Std.Usize:=
 gamgee192.params.SEED_BYTES
@[global_simps, irreducible]
def gamgee192.params.bN0 : Result Unit := do
 let i ← gamgee192.params.N % 64#usize
 massert (i = 0#usize)
 let aa ← 1#usize <<< 24#i32
 massert (gamgee192.params.N < aa)
 ok ()
@[global_simps,irreducible]
def gamgee192.params.bN1:Result Unit:=do
 let i←gamgee192.params.N2%128#usize
 massert ((¬(i=0#usize))||(gamgee192.params.N1<=255#usize))
 massert (i=0#usize)
 massert (gamgee192.params.N1>gamgee192.params.K)
 let aa←gamgee192.params.N1-gamgee192.params.K
 let ab←aa%2#usize
 massert (ab=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee192.params.bN2:Result Unit:=do
 let i←gamgee192.params.C
 let aa←gamgee192.params.A*i
 massert (aa>=gamgee192.params.N2)
 let ab←gamgee192.params.N1N2
 let af←ab%64#usize
 massert (af=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee192.params.bN3:Result Unit:=do
 massert (gamgee192.params.OMEGA<=gamgee192.params.OMEGA_R)
 massert (gamgee192.params.OMEGA_R<=gamgee192.params.N)
@[global_simps,irreducible]
def gamgee192.params.bN4:Result Unit:=do
 massert ((gamgee192.params.THETA_BYTES=32#usize)||
  (gamgee192.params.THETA_BYTES=64#usize))
 if gamgee192.params.THETA_BYTES=32#usize
 then ok ()
 else ok ()
@[global_simps,irreducible]
def gamgee192.params.bNX:Result Unit:=do
 let i←gamgee192.params.C
 massert (i=3#usize)
 let aa←gamgee192.params.B
 massert (aa=120#usize)
 let ab←gamgee192.params.N1N2
 massert (ab=15360#usize)
 let af←gamgee192.params.DELTA
 massert (af=8#usize)
@[global_simps,irreducible]
def gamgee192.params.bNY:Result Unit:=do
 let i←gamgee192.params.REJECTION_THRESHOLD
 massert (i=16760832#u32)
 let aa←gamgee192.params.N_MU
 massert (aa=87381#u64)
@[global_simps,irreducible]
def gamgee192.params.bNZ:Result Unit:=do
 let i←gamgee192.params.bHx
 massert (i=786464#usize)
 let aa←gamgee192.params.CIPHERTEXT_BYTES
 massert (aa=739224#usize)
@[global_simps,irreducible] def gamgee256.params.bJm:Std.U16:=283#u16
@[global_simps,irreducible]
def gamgee256.gf.bOc:Result Unit:=
 massert (gamgee256.params.bJm=283#u16)
@[global_simps,irreducible]
def gamgee256.params.bJl:Std.Usize:=255#usize
@[global_simps,irreducible]
def gamgee256.reed_solomon.bOo:Result Unit:=do
 let i←gamgee256.params.N1-gamgee256.params.K
 let ab←gamgee256.params.G
 let aa←ab-1#usize
 massert ((¬(i=aa))||(gamgee256.params.bJl=255#usize))
 massert (i=aa)
 ok ()
@[global_simps,irreducible]
def gamgee256.symmetric.bOq:Result Unit:=do
 let i←gamgee256.params.G_OUTPUT_BYTES
 massert (i>=64#usize)
 massert (i<=128#usize)
 massert (gamgee256.params.SHARED_SECRET_BYTES=32#usize)
@[global_simps,irreducible]
def gamgee256.vector.bOr:Result Unit:=
 massert (gamgee256.params.OMEGA<=gamgee256.params.OMEGA_R)
@[global_simps,irreducible]
def gamgee256.vector.bOs:Result Unit:=do
 massert ((gamgee256.params.SAMPLE2_DRAW_BITS=32#usize)||
  ((gamgee256.params.SAMPLE2_DRAW_BITS=128#usize)||
  ((gamgee256.params.SAMPLE2_DRAW_BITS=224#usize)||
  (gamgee256.params.SAMPLE2_DRAW_BITS=288#usize))))
 if gamgee256.params.SAMPLE2_DRAW_BITS=32#usize
 then ok ()
 else
  if gamgee256.params.SAMPLE2_DRAW_BITS=128#usize
  then ok ()
  else
   if gamgee256.params.SAMPLE2_DRAW_BITS=224#usize
   then ok ()
   else ok ()
@[global_simps,irreducible]
def gamgee256.params.bJo:Result Std.Usize:=do
 let i←gamgee256.params.N1N2
 core.num.Usize.div_ceil i 64#usize
@[global_simps,irreducible]
def gamgee256.gamgee.bOb:Result Unit:=do
 let i←gamgee256.params.VEC_N_WORDS
 let aa←8#usize*i
 let ab←gamgee256.params.VEC_N_BYTES
 massert (ab=aa)
 let af←gamgee256.params.bJo
 let ag←8#usize*af
 let ah←gamgee256.params.VEC_N1N2_BYTES
 massert (ah=ag)
 ok ()
@[global_simps,irreducible]
def gamgee256.params.bJn:Result Std.Usize:=do
 let i←gamgee256.params.VEC_N_BYTES
 let aa←gamgee256.params.A*i
 gamgee256.params.SEED_BYTES+aa
@[global_simps,irreducible]
def gamgee256.params.bOd:Std.Usize:=
 gamgee256.params.SEED_BYTES
@[global_simps, irreducible]
def gamgee256.params.bOi : Result Unit := do
 let i ← gamgee256.params.N % 64#usize
 massert (i = 0#usize)
 let aa ← 1#usize <<< 24#i32
 massert (gamgee256.params.N < aa)
 ok ()
@[global_simps,irreducible]
def gamgee256.params.bOj:Result Unit:=do
 let i←gamgee256.params.N2%128#usize
 massert ((¬(i=0#usize))||(gamgee256.params.N1<=255#usize))
 massert (i=0#usize)
 massert (gamgee256.params.N1>gamgee256.params.K)
 let aa←gamgee256.params.N1-gamgee256.params.K
 let ab←aa%2#usize
 massert (ab=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee256.params.bOk:Result Unit:=do
 let i←gamgee256.params.C
 let aa←gamgee256.params.A*i
 massert (aa>=gamgee256.params.N2)
 let ab←gamgee256.params.N1N2
 let af←ab%64#usize
 massert (af=0#usize)
 ok ()
@[global_simps,irreducible]
def gamgee256.params.bOl:Result Unit:=do
 massert (gamgee256.params.OMEGA<=gamgee256.params.OMEGA_R)
 massert (gamgee256.params.OMEGA_R<=gamgee256.params.N)
@[global_simps,irreducible]
def gamgee256.params.bOm:Result Unit:=do
 massert ((gamgee256.params.THETA_BYTES=32#usize)||
  (gamgee256.params.THETA_BYTES=64#usize))
 if gamgee256.params.THETA_BYTES=32#usize
 then ok ()
 else ok ()
@[global_simps,irreducible]
def gamgee256.params.bOe:Result Unit:=do
 let i←gamgee256.params.C
 massert (i=3#usize)
 let aa←gamgee256.params.B
 massert (aa=168#usize)
 let ab←gamgee256.params.N1N2
 massert (ab=21504#usize)
 let af←gamgee256.params.DELTA
 massert (af=12#usize)
@[global_simps,irreducible]
def gamgee256.params.bOg:Result Unit:=do
 let i←gamgee256.params.REJECTION_THRESHOLD
 massert (i=16754688#u32)
 let aa←gamgee256.params.N_MU
 massert (aa=51781#u64)
@[global_simps,irreducible]
def gamgee256.params.bOh:Result Unit:=do
 let i←gamgee256.params.bJn
 massert (i=1327136#usize)
 let aa←gamgee256.params.CIPHERTEXT_BYTES
 massert (aa=1744544#usize)
end gamgee
end
end
end
