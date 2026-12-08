import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C092
section
namespace Gamgee.DFR.dI
set_option maxRecDepth 20000 in
theorem bgb: ∀w:Fin 254,∀k:Fin 8,
 Mb w k.val=(fG.getD (Ib.getD w.val 0) []).getD k.val 0:=by decide+kernel
theorem bhM: ∀w:Fin 254,Ib.getD w.val 0<1:=by decide+kernel
theorem bgS:
 ((List.range 254).map fun w=>H8.getD (Ib.getD w 0) 0).sum=0x3C58EE161F089ACC21F9ADC3D8F62746FC:=by
 decide+kernel
end Gamgee.DFR.dI
end
