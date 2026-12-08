import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C106
section
namespace Gamgee.DFR.dz
theorem bh5: ∀s<1,Tg (eJ.getD s []) (Ip.getD s 0):=
 fun s aa=>match s,aa with
  |0,_=>bh9
  |_+1,h=>absurd h (by omega)
end Gamgee.DFR.dz
end
