import Mathlib
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C004
section
namespace Gamgee.DFR.cB
set_option maxRecDepth 20000 in
theorem aw3: ∀w:Fin 254,∀k:Fin 8,
 LA w k.val=(b8.getD (HS.getD w.val 0) []).getD k.val 0:=by decide+kernel
theorem bfJ: ∀w:Fin 254,HS.getD w.val 0<164:=by decide+kernel
theorem aAj:
 ((List.range 254).map fun w=>co.getD (HS.getD w 0) 0).sum=0x1645BA30EA174F3CB4316D6726385052F514:=by
 decide+kernel
end Gamgee.DFR.cB
end
