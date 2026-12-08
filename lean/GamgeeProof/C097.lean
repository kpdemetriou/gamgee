import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C096
section
namespace Gamgee.DFR.dz
theorem bjH:aej=zr:=by decide+kernel
theorem bjB:aed=xy 0:=by decide+kernel
theorem bjC:aee=xy 1:=by decide+kernel
theorem bjD:aef=xy 2:=by decide+kernel
theorem bjE:aeg=xA 0:=by decide+kernel
theorem bjF:aeh=xA 1:=by decide+kernel
theorem bjG:aei=xA 2:=by decide+kernel
theorem bjK:ef.pm=zr:=bjH
theorem bjI (k:Nat) (aa:k<3):ef.p0 k=xy k:=by
 match k,aa with
 |0,_=>exact bjB
 |1,_=>exact bjC
 |2,_=>exact bjD
theorem bjJ (k:Nat) (aa:k<3):ef.p1 k=xA k:=by
 match k,aa with
 |0,_=>exact bjE
 |1,_=>exact bjF
 |2,_=>exact bjG
end Gamgee.DFR.dz
end
