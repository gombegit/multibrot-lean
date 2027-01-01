/- Each actual next-generation flower contains an actual critical
point of its base return, by lifting the zero orbit through the true
surjective little filled set. There is no missing high-degree arm. -/
module
public import GeneralMultibrot.ActualReturnRelativeCriticalGap
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedLittleReturn
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_flower_contains_critical_return {d p q:ℕ}(hd:2≤d)(hq:0<q){c:ℂ}
    (L:LittleReturn d c (p*q))(G:ReturnGeom L)(k:Fin p):
    ∃z∈actualFlower L k,deriv ((criticalIter d c)^[p]) z=0:=by
  let f:=criticalIter d c
  have hIm:=actual_return_image_little_fill hd L G.Ueq G.Vconn G.Vbounded G.zero
  obtain ⟨w,hw,he⟩:(0:ℂ)∈f^[p*q] '' littleFill L:=hIm.symm ▸ G.zero
  let j:=p-(k.val+1)
  let m:=(q-1)*p+k.val+1
  have hk:k.val<p:=k.isLt
  have hsum:j+(k.val+1)=p:=Nat.sub_add_cancel (by omega)
  have hqE:q-1+1=q:=by omega
  have hm:j+m=p*q:=by
    calc
      j+m=(q-1)*p+(j+(k.val+1)):=by dsimp [m];omega
      _=(q-1)*p+p:=by rw [hsum]
      _=(q-1+1)*p:=by rw [Nat.add_mul];simp
      _=p*q:=by rw [hqE,Nat.mul_comm]
  refine ⟨f^[m] w,?_,?_⟩
  · apply mem_iUnion.mpr
    exact ⟨⟨q-1,by omega⟩,w,hw,rfl⟩
  · apply (iterate_deriv_zero_iff hd c (f^[m] w) p).2
    refine ⟨j,by dsimp [j];omega,?_⟩
    rw [←iterate_add_apply,hm]
    exact he

theorem actual_child_flower_parent_inclusion {d p q r:ℕ}{c:ℂ}
    (L:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (k:Fin (p*q))
    (hChild:actualFlower Lnext k⊆(criticalIter d c)^[k.val+1] '' littleFill L):
    actualFlower Lnext k⊆actualFlower L ⟨k.val%p,by
      have hp:0<p:=Nat.pos_of_ne_zero (fun H=>by simpa [H] using k.isLt)
      exact Nat.mod_lt _ hp⟩:=by
  let f:=criticalIter d c
  have hp:0<p:=Nat.pos_of_ne_zero (fun H=>by simpa [H] using k.isLt)
  let i:Fin p:=⟨k.val%p,Nat.mod_lt _ hp⟩
  let j:Fin q:=⟨k.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using k.isLt)⟩
  apply hChild.trans
  intro z hz
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  have he:j.val*p+i.val=k.val:=by dsimp [j,i];simpa [Nat.mul_comm] using Nat.div_add_mod k.val p
  change z∈f^[j.val*p+i.val+1] '' littleFill L
  rw [he];exact hz

end GeneralMultibrot.ActualCircleEnergySeparation
