import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C089
section
namespace Gamgee.DFR.dI
theorem bhu:adm=zl:=by decide+kernel
theorem bho:adf=xk 0:=by decide+kernel
theorem bhp:adg=xk 1:=by decide+kernel
theorem bhq:adh=xk 2:=by decide+kernel
theorem bhr:adi=xl 0:=by decide+kernel
theorem bhs:adk=xl 1:=by decide+kernel
theorem bht:adl=xl 2:=by decide+kernel
theorem bhx:eW.pm=zl:=bhu
theorem bhv (k:Nat) (aa:k<3):eW.p0 k=xk k:=by
 match k,aa with
 |0,_=>exact bho
 |1,_=>exact bhp
 |2,_=>exact bhq
theorem bhw (k:Nat) (aa:k<3):eW.p1 k=xl k:=by
 match k,aa with
 |0,_=>exact bhr
 |1,_=>exact bhs
 |2,_=>exact bht
end Gamgee.DFR.dI
end
