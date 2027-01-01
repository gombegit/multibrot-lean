/- The true complement of every next-level flower is backward
invariant under the old return. All its branch values are excluded,
and the only next-level flowers meeting the physical return source
belong to the actual q-child family of that parent. -/
module
public import GeneralMultibrot.ActualPhaseAChildSuccessor
public import GeneralMultibrot.ActualPhaseARoundReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualComponentVisitDegree
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualPhaseARelativeAttachment
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem childPhase_surjective_pair {p q:ℕ}(k:Fin (p*q)):
    ∃i:Fin p,∃j:Fin q,childPhase i j=k:=by
  have hp:0<p:=Nat.pos_of_ne_zero (by intro h;simpa [h] using k.isLt)
  have hq:0<q:=Nat.pos_of_ne_zero (by intro h;simpa [h] using k.isLt)
  let i:Fin p:=⟨k.val%p,Nat.mod_lt _ hp⟩
  let j:Fin q:=⟨k.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using k.isLt)⟩
  refine ⟨i,j,Fin.ext ?_⟩
  change k.val/p*p+k.val%p=k.val
  rw [Nat.mul_comm (k.val/p) p,add_comm]
  exact Nat.mod_add_div _ _

theorem actual_PhaseA_child_reservoir_invariant {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:0<r)
    {c:ℂ}(L:LittleReturn d c ((p*q)*r))(H:ℝ)(hH:0≤H):
    let F:=((criticalIter d c)^[p])
    let S:=flowerComplement L H
    F⁻¹'S⊆S:=by
  intro F S z hz
  refine ⟨?_,?_⟩
  · intro h
    apply hz.1
    change H≤greenPotential d c (F z)
    rw [greenPotential_iterate d hd]
    have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact h.trans (le_mul_of_one_le_left (hH.trans h) (one_le_pow₀ hdR))
  · intro h
    obtain ⟨k,hk⟩:=mem_iUnion.1 h
    obtain ⟨i,j,rfl⟩:=childPhase_surjective_pair k
    exact hz.2 (mem_iUnion.2 ⟨childPhase i (childSuccessor hq j),
      actual_phase_child_successor hq hr L i j hk⟩)

theorem actual_PhaseA_selected_child_target_no_critical {d p q r:ℕ}{c:ℂ}
    (hq:2≤q)(hr:0<r)(L:LittleReturn d c ((p*q)*r))
    (h0:(0:ℂ)∈littleFill L)
    {D:Fin (p*q)→ Set ℂ}(hIn:∀k,actualFlower L k⊆D k)
    (hDis:Pairwise (Disjoint on D))(i:Fin p):
    ∀t:ℕ,0<t→ t≤p→ (criticalIter d c)^[t] 0∉
      D (childPhase i (childSuccessor hq ⟨0,by omega⟩)):=by
  intro t ht htp h
  have hP:t≤p*q:=by
    exact htp.trans (by simpa using Nat.mul_le_mul_left p (show 1≤q by omega))
  have H:=actual_PhaseA_disjoint_collar_unique_visit L hr h0 hIn hDis _ t ht hP h
  change t=(childSuccessor hq ⟨0,by omega⟩).val*p+i.val+1 at H
  rw [childSuccessor_zero_val,one_mul] at H
  omega

theorem actual_PhaseA_child_reservoir_safe {d p q r:ℕ}{c:ℂ}
    (hd:2≤d)(hq:2≤q)(hr:0<r)(L:LittleReturn d c ((p*q)*r))
    {K:Fin p→ Set ℂ}{D:Fin p→ Set ℂ}
    (hChildren:∀i j,actualFlower L (childPhase i j)⊆K i)
    (hK:∀i,K i⊆D i)(hDis:Pairwise (Disjoint on D))
    {V U:Set ℂ}{i:Fin p}(hVD:V⊆D i)
    (H:ℝ)(hH:0≤H)(hV:V⊆(outer d c H)ᶜ)
    (hU:MapsTo ((criticalIter d c)^[p]) U V):
    U \ ⋃j,actualFlower L (childPhase i j)⊆flowerComplement L H:=by
  intro z hz
  have hzV:=hU hz.1
  refine ⟨?_,?_⟩
  · intro h
    apply hV hzV
    change H≤greenPotential d c ((criticalIter d c)^[p] z)
    rw [greenPotential_iterate d hd]
    have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact h.trans (le_mul_of_one_le_left (hH.trans h) (one_le_pow₀ hdR))
  · intro h
    obtain ⟨k,hk⟩:=mem_iUnion.1 h
    obtain ⟨l,j,rfl⟩:=childPhase_surjective_pair k
    by_cases he:l=i
    · subst l
      exact hz.2 (mem_iUnion.2 ⟨j,hk⟩)
    · exact disjoint_left.1 (hDis he)
        (hK l (hChildren l _ (actual_phase_child_successor hq hr L l j hk))) (hVD hzV)

theorem childPhase_mod_parent {p q:ℕ}(i:Fin p)(j:Fin q):
    (childPhase i j).val%p=i.val:=by
  change (j.val*p+i.val)%p=i.val
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]

theorem childSuccessor_ne {q:ℕ}(hq:2≤q)(j:Fin q):childSuccessor hq j≠j:=by
  intro h
  have H:=congrArg Fin.val h
  unfold childSuccessor at H
  split at H <;> simp_all <;> omega

theorem actual_PhaseA_child_reservoir_open {d p q r:ℕ}(hd:2≤d){c:ℂ}
    (L:LittleReturn d c ((p*q)*r))
    (hC:∀i:Fin (p*q),IsCompact (actualFlower L i))(H:ℝ):
    IsOpen (flowerComplement L H):=by
  have hProd:Continuous (fun z:ℂ=>(c,z)):=continuous_const.prodMk continuous_id
  have hc:Continuous (greenPotential d c):=by
    simpa only [Function.comp_def] using (continuous_greenPotential d hd).comp hProd
  have houter:IsClosed (outer d c H):=isClosed_le continuous_const hc
  exact houter.isOpen_compl.sdiff (isClosed_iUnion_of_finite fun i=>(hC i).isClosed)

theorem actual_PhaseA_child_reservoir_no_critical_values {d p q r:ℕ}
    (hd:2≤d)(hq:2≤q)(hr:0<r){c:ℂ}
    (L:LittleReturn d c ((p*q)*r))(h0:(0:ℂ)∈littleFill L)(H:ℝ):
    ∀z:ℂ,deriv ((criticalIter d c)^[p]) z=0→
      (criticalIter d c)^[p] z∉flowerComplement L H:=by
  intro z hz h
  obtain ⟨j,hj,he⟩:=(iterate_deriv_zero_iff hd c z p).1 hz
  let k:Fin (p*q):=⟨p-j-1,by
    have H:p≤p*q:=by
      simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    omega⟩
  have hmem:(criticalIter d c)^[p-j] 0∈actualFlower L k:=by
    apply mem_iUnion.2
    refine ⟨⟨0,hr⟩,0,h0,?_⟩
    change (criticalIter d c)^[0*(p*q)+k.val+1] 0=_
    rw [show 0*(p*q)+k.val+1=p-j by dsimp[k];omega]
  have hF:(criticalIter d c)^[p-j] 0=(criticalIter d c)^[p] z:=by
    rw [←he,←iterate_add_apply,show p-j+j=p by omega]
  exact h.2 (mem_iUnion.2 ⟨k,hF ▸ hmem⟩)

end GeneralMultibrot.ActualCircleEnergySeparation
