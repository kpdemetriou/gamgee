import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C001
section
namespace Gamgee.DFR.cB
theorem bfp:aco=zg:=by decide+kernel
theorem bfj:acf=w_ 0:=by decide+kernel
theorem bfk:acg=w_ 1:=by decide+kernel
theorem bfl:ach=w_ 2:=by decide+kernel
theorem bfm:aci=xd 0:=by decide+kernel
theorem bfn:acj=xd 1:=by decide+kernel
theorem bfo:acn=xd 2:=by decide+kernel
theorem bft:b9.pm=zg:=bfp
theorem bfq (k:Nat) (aa:k<3):b9.p0 k=w_ k:=by
 match k,aa with
 |0,_=>exact bfj
 |1,_=>exact bfk
 |2,_=>exact bfl
theorem bfr (k:Nat) (aa:k<3):b9.p1 k=xd k:=by
 match k,aa with
 |0,_=>exact bfm
 |1,_=>exact bfn
 |2,_=>exact bfo
end Gamgee.DFR.cB
end
