/-
Private general-degree Multibrot. AL3.5(a) on the genuinely inductive
marked state: every outer adjacent old center yields h actual
separating preimage vertices at depth hp inside the correct physical
old host. Period p is the FULL old bush period, not relative satellite
denominator, and the first separator uses the earlier marked return.
-/
module
public import GeneralMultibrot.ActualOuterSeparatorGrowth
public import GeneralMultibrot.ActualPhaseAStateStep

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualOuterFirstSeparator GeneralMultibrot.ActualOuterSeparatorGrowth
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAOuterGrowth
set_option maxHeartbeats 2300000

theorem actual_state_outer_growth {d p:ℕ} (hd:2≤d) {c y:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (L:LittleReturn d c p) (S:CellSystem hd c H L X)
    (hyP:ExactPeriodicPoint d c y p) (hy:y∈criticalIter d c '' littleFill L)
    (i:Fin p) {x:ℂ} (hx:x∈X∩frontier (cell d hd c X H (S.sample i)))
    (hxNe:x≠(criticalIter d c)^[i.val] S.y) :
    ∀h:ℕ,∃Y:Finset ℂ,Y.card=h∧∀w∈Y,
      w∈cell d hd c X H (S.sample i)∧(criticalIter d c)^[h*p] w∈X∧
      RaySeparates hd c w x ((criticalIter d c)^[i.val] y) := by
  let f:=criticalIter d c
  let b:=fun j:Fin p=>f^[j.val] y
  let K:=fun j:Fin p=>f^[j.val+1] '' littleFill L
  let Ω:=fun j:Fin p=>cell d hd c X H (S.sample j)
  have hp:=hyP.1
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hP⟩:=S.oldPeriods v hv
    exact ⟨k,hP,hc.2.1 _ _ hP.periodic⟩
  have hDiv(v:ℂ)(hv:v∈X):DividingMark hd c v:=by
    obtain ⟨A,B,hA,hB,hNe⟩:=S.oldDividing v hv
    exact ⟨p,hp,A,B,hA,hB,hNe,(S.oldFullReturn v hv).2 A hA⟩
  have hxK:x∈filledJuliaSet d c:=by
    obtain ⟨k,hk,hP⟩:=S.oldPeriods x hx.1
    exact (actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  have hKglob(j:Fin p):K j⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzK:=littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
      exact fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) hzK
  have hbK(j:Fin p):b j∈K j:=by
    obtain ⟨z,hz,hzy⟩:=hy
    refine ⟨z,hz,?_⟩
    change f^[j.val+1] z=f^[j.val] y
    change f z=y at hzy
    rw [iterate_succ_apply,hzy]
  have hbX(j:Fin p):b j∉X:=by
    intro hx
    obtain ⟨n,hn,hP⟩:=S.oldPeriods _ hx
    exact (Nat.ne_of_lt hn) (hP.2.symm.trans (exact_periodic_shift hyP j.val).2)
  have hOwn:=actual_new_mark_only_in_own_host hd hc.1 hH S.oldFinite hOld S.sampleFree hKglob S.capture S.disjoint S.cover hbK hbX
  obtain ⟨n,hn,hnp,hnD,hxFix,hxPh⟩:=S.outerFullReturn i x hx hxNe
  let j:Fin p:=⟨(n+i.val)%p,Nat.mod_lt _ hp⟩
  have hjNe:j≠i:=by
    intro he
    have he':(n+i.val)%p=i.val:=congrArg Fin.val he
    by_cases h:n+i.val<p
    · rw [Nat.mod_eq_of_lt h] at he'
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have hi:=i.isLt;omega)] at he'
      omega
  have hShift:f^[n] (b i)=b j:=by
    change f^[n] (f^[i.val] y)=f^[j.val] y
    rw [←iterate_add_apply]
    exact orbitPoint_mod_period hyP.periodic _
  have hzOther:f^[n] (b i)∉Ω i:=by
    rw [hShift]
    exact fun he=>disjoint_left.1 (S.disjoint hjNe) (hOwn.1 j) he
  have hzF:f^[n] (b i)∉truncatedCuts d hd c X H:=by
    rw [hShift]
    exact connectedComponentIn_subset _ _ (hOwn.1 j)
  have hReg:deriv (f^[n]) x≠0:=by
    rw [deriv_iterate_eq_cycleMultiplier]
    exact norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ ⟨hn,hxFix⟩)).ne')
  obtain ⟨v,hvX,hvΩ,hvF,hV⟩:=actual_first_outer_separator hd hc hH S.oldFinite hOld hDiv
    (S.oldMap.iterate n) hx.1 hxK hxFix hReg hxPh (frontier_subset_closure hx.2) (hOwn.1 i) hzF hzOther
  have hvP:f^[p] v∈X:=by
    rw [←Nat.sub_add_cancel hnp.le,iterate_add_apply]
    exact (S.oldMap.iterate (p-n)) hvF
  have hOldP(w:ℂ)(hw:w∈X):∃k,PeriodicPointOfPeriod d c w k:=by
    obtain ⟨k,hk,hP⟩:=S.oldPeriods w hw
    exact ⟨k,hP.periodic⟩
  exact actual_outer_separator_growth hd hc hH hOldP S.oldMap hxK (frontier_subset_closure hx.2)
    (hOwn.1 i) (S.oldFullReturn x hx.1).1 (hyP.periodic.iterate i.val).2 hvP hV

end GeneralMultibrot.ActualPhaseAOuterGrowth
