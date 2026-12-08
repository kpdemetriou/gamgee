import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C099
section
namespace Gamgee.DFR.dz
set_option maxRecDepth 20000 in
theorem bie: ∀w:Fin 254,∀k:Fin 8,
 MI w k.val=(eJ.getD (Iu.getD w.val 0) []).getD k.val 0:=by decide+kernel
theorem bjZ: ∀w:Fin 254,Iu.getD w.val 0<1:=by decide+kernel
theorem bi0:
 ((List.range 254).map fun w=>Ip.getD (Iu.getD w 0) 0).sum=0x15CD4DA4C7BCE8531E4BE10F6B020686C42:=by
 decide+kernel
end Gamgee.DFR.dz
end
