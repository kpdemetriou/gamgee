import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C093
section
namespace Gamgee.DFR.dI
theorem bf2: ∀s<1,St (fG.getD s []) (H8.getD s 0):=
 fun s aa=>match s,aa with
  |0,_=>bf6
  |_+1,h=>absurd h (by omega)
end Gamgee.DFR.dI
end
