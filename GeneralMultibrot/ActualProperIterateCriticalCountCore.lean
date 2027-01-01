/- Actual finite-degree proper iterate restrictions: every critical
value arises at a visit to the unique critical point in a true
intermediate component. The number of such visits is bounded by the
regular fiber degree, with no full-iterate-degree dependence. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import GeneralMultibrot.PrimitiveActualOneStepSheets
public import GeneralMultibrot.ActualMarkedLittleReturn
public import GeneralMultibrot.ActualLittleConnected

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Classical BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.PrimitiveActualOneStepSheets GeneralMultibrot.PrimitivePhysicalTowerDegree
namespace GeneralMultibrot.ActualProperIterateCriticalCountCore
set_option maxHeartbeats 6000000

theorem actual_proper_open_component {F:ℂ → ℂ}(hF:Continuous F)
    {U V:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)(hV:IsOpen V)
    (hMap:F '' U=V)(hP:∀K:Set ℂ,IsCompact K → K⊆V → IsCompact (U∩F⁻¹' K)){a:ℂ}(ha:a∈U):
    U=connectedComponentIn (F⁻¹' V) a:=by
  have hUV:U⊆F⁻¹' V:=fun z hz=>hMap ▸ mem_image_of_mem F hz
  have hClosed:closure U∩F⁻¹' V⊆U:=by
    intro z hz
    obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.1 hV (F z) hz.2
    let K:=closedBall (F z) (r/2)
    have hK:IsCompact K:=isCompact_closedBall _ _
    have hKV:K⊆V:=(closedBall_subset_ball (by linarith)).trans hR
    have hC:=hP K hK hKV
    have hZ:z∈closure (U∩F⁻¹' K):=by
      rw [mem_closure_iff_nhds]
      intro N hN
      have hN':F⁻¹' ball (F z) (r/2)∈𝓝 z:=
        (hF.continuousAt.tendsto (ball_mem_nhds _ (half_pos hr)))
      obtain ⟨w,hwN,hwU⟩:=mem_closure_iff_nhds.1 hz.1 (N∩F⁻¹' ball (F z) (r/2)) (inter_mem hN hN')
      exact ⟨w,hwN.1,hwU,ball_subset_closedBall hwN.2⟩
    rw [hC.isClosed.closure_eq] at hZ
    exact hZ.1
  refine (hUc.subset_connectedComponentIn ha hUV).antisymm ?_
  let W:=connectedComponentIn (F⁻¹' V) a
  have hMeet:(W∩U).Nonempty:=⟨a,mem_connectedComponentIn (hUV ha),ha⟩
  exact (isPreconnected_connectedComponentIn : IsPreconnected W).subset_of_closure_inter_subset
    hU hMeet (fun z hz=>hClosed ⟨hz.1,(connectedComponentIn_subset _ _) hz.2⟩)

/-- An exact critical-image set and a uniform regular fiber degree
d^k for an arbitrary actual preimage component. -/
theorem component_critical_count {d:ℕ}(hd:2 ≤ d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ):
    ∀(n:ℕ){a:ℂ},(criticalIter d c)^[n] a∈V→
    let U:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a
    ∃k:ℕ,∃Q:Finset ℂ,Q.card ≤ k∧(Q:Set ℂ)⊆V∧
      (∀z∈U,deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q)∧
      (∀y∈V,(∀j:ℕ,0 < j → j ≤ n→(criticalIter d c)^[j] 0≠y)→
        Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[n] z=y}=d^k):=by
  classical
  let f:=criticalIter d c
  intro n
  induction n with
  | zero=>
    intro a ha
    let U:=connectedComponentIn (f^[0]⁻¹' V) a
    have haV:a∈V:=by simpa using ha
    have hU:U=V:=by
      change connectedComponentIn V a=V
      exact (connectedComponentIn_subset _ _).antisymm (hVc.subset_connectedComponentIn haV subset_rfl)
    refine ⟨0,∅,by simp,by simp,?_,?_⟩
    · intro z hz h
      change deriv id z=0 at h
      have hN:deriv (id:ℂ → ℂ) z=1:=(hasDerivAt_id z).deriv
      rw [hN] at h
      exact (one_ne_zero h).elim
    · intro y hy hReg
      change Nat.card {z:ℂ//z∈U∧f^[0] z=y}=d^0
      rw [hU]
      let e:{z:ℂ//z∈V∧f^[0] z=y}≃Unit:=
        ⟨fun _=>(),fun _=>⟨y,hy,rfl⟩,fun z=>Subtype.ext z.2.2.symm,fun z=>by cases z;rfl⟩
      simpa using Nat.card_congr e
  | succ n ih=>
    intro a ha
    let U:=connectedComponentIn (f^[n+1]⁻¹' V) a
    let W:=connectedComponentIn (f^[n]⁻¹' V) (f a)
    have haW:f^[n] (f a)∈V:=by rwa [←iterate_succ_apply]
    obtain ⟨k,Q,hCard,hQV,hCrit,hFib⟩:=ih haW
    have hW:f '' U=W:=by
      have H:=phase_image_component hd c (n:=n+1) (i:=1) (by omega) hVo hVb ha
      simpa [U,W,f] using H
    have hU:U=connectedComponentIn (f⁻¹' W) a:=by
      have hUsub:U⊆f⁻¹' W:=fun z hz=>hW ▸ mem_image_of_mem f hz
      have haU:a∈U:=mem_connectedComponentIn ha
      have hA:a∈f⁻¹' W:=hUsub haU
      refine ((isPreconnected_connectedComponentIn : IsPreconnected U).subset_connectedComponentIn haU hUsub).antisymm ?_
      have hpc:IsPreconnected (connectedComponentIn (f⁻¹' W) a):=isPreconnected_connectedComponentIn
      apply hpc.subset_connectedComponentIn (mem_connectedComponentIn hA)
      intro z hz
      have hz':f z∈W:=(connectedComponentIn_subset (f⁻¹' W) a) hz
      have hF: f^[n] (f z)∈V:=(connectedComponentIn_subset (f^[n]⁻¹' V) (f a)) hz'
      rwa [←iterate_succ_apply] at hF
    have hWo:IsOpen W:=(hVo.preimage (LittleCycleDynamics.iterate_holo d c n).continuous).connectedComponentIn
    have hWb:Bornology.IsBounded W:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
    have hWf:IsPreconnected Wᶜ:=actual_return_source_full hd hVo hVb hVf
    let j:ℕ:=if (0:ℂ)∈U then 1 else 0
    let R:Finset ℂ:=if (0:ℂ)∈U then insert (f^[n+1] 0) Q else Q
    have hRC:R.card ≤ k+j:=by
      by_cases h0:(0:ℂ)∈U
      · simp only [R,j,h0,if_true]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · simp [R,j,h0,hCard]
    have hRV:(R:Set ℂ)⊆V:=by
      intro y hy
      by_cases h0:(0:ℂ)∈U
      · simp only [R,h0,if_true,Finset.coe_insert] at hy
        rcases hy with hy|hy
        · rw [mem_singleton_iff.1 hy]
          exact (connectedComponentIn_subset ((f^[n+1])⁻¹' V) a) h0
        · exact hQV hy
      · exact hQV (by simpa [R,h0] using hy)
    have hQsub:Q⊆R:=by
      by_cases h0:(0:ℂ)∈U<;>simp [R,h0]
    have hCritR:∀z∈U,deriv (f^[n+1]) z=0 → f^[n+1] z∈R:=by
      intro z hz hDz
      obtain ⟨i,hi,he⟩:=(iterate_deriv_zero_iff hd c z (n+1)).1 hDz
      by_cases h0:i=0
      · subst i
        simp only [iterate_zero,id_eq] at he
        have h0U:(0:ℂ)∈U:=he ▸ hz
        change f^[n+1] z ∈ (if (0:ℂ)∈U then insert (f^[n+1] 0) Q else Q)
        rw [if_pos h0U,he]
        exact Finset.mem_insert_self _ _
      · let m:=i-1
        have hm:m < n:=by dsimp [m];omega
        have he':f^[m] (f z)=0:=by
          rw [←iterate_succ_apply]
          change f^[m+1] z=0
          rw [show m+1=i by dsimp [m];omega]
          exact he
        have hDz':deriv (f^[n]) (f z)=0:=(iterate_deriv_zero_iff hd c (f z) n).2 ⟨m,hm,he'⟩
        have hzW:f z∈W:=hW ▸ mem_image_of_mem f hz
        have H:=hCrit (f z) hzW hDz'
        rw [iterate_succ_apply]
        exact hQsub H
    refine ⟨k+j,R,hRC,hRV,hCritR,?_⟩
    intro y hy hyReg
    have hParent:Nat.card {z:ℂ//z∈W∧f^[n] z=y}=d^k:=
      hFib y hy (fun i hi hin=>hyReg i hi (by omega))
    let A:={z:ℂ//z∈U∧f^[n+1] z=y}
    let B:={w:ℂ//w∈W∧f^[n] w=y}
    let C:=fun w:B=>{z:ℂ//z∈U∧f z=w.val}
    have hStep(w:B):Nat.card (C w)=d^j:=by
      have hne:w.val≠c:=by
        intro hw
        apply hyReg (n+1) (by omega) le_rfl
        change f^[n+1] 0=y
        have hc:f 0=c:=criticalIter_zero (by omega : 0 < d) c
        calc
          _=f^[n] c:=by rw [iterate_succ_apply,hc]
          _=f^[n] w.val:=congrArg (f^[n]) hw.symm
          _=y:=w.2.2
      have hA:f a∈W:=mem_connectedComponentIn haW
      have H:=actual_preimage_component_local_card hd c hWo isPreconnected_connectedComponentIn hWb hWf hA w.2.1 hne
      rw [←hU] at H
      change Nat.card (C w)=_
      change Nat.card (C w)=_ at H
      rw [H]
      by_cases h:(0:ℂ)∈U <;> simp [j,h]
    letI:Finite B:=Nat.finite_of_card_ne_zero (by rw [hParent];exact pow_ne_zero k (by omega))
    letI:Fintype B:=Fintype.ofFinite _
    letI (w:B):Finite (C w):=Nat.finite_of_card_ne_zero (by rw [hStep];exact pow_ne_zero j (by omega))
    let e:A≃Σw:B,C w:=
      {toFun:=fun z=>⟨⟨f z,hW ▸ mem_image_of_mem f z.2.1,by
        have H:=z.2.2; rwa [iterate_succ_apply] at H⟩,⟨z,z.2.1,rfl⟩⟩
       invFun:=fun w=>⟨w.2,w.2.2.1,by rw [iterate_succ_apply,w.2.2.2];exact w.1.2.2⟩
       left_inv:=fun z=>Subtype.ext rfl
       right_inv:=by
         rintro ⟨⟨w,hw,hw'⟩,⟨z,hz,hz'⟩⟩
         change f z=w at hz'
         subst w
         rfl}
    calc
      _=Nat.card (Σw:B,C w):=Nat.card_congr e
      _=∑w:B,Nat.card (C w):=Nat.card_sigma
      _=∑_w:B,d^j:=by simp only [hStep]
      _=d^k*d^j:=by
        rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hParent,nsmul_eq_mul]
        simp
      _=d^(k+j):=(pow_add d k j).symm

/-- A true finite fiber bound on a proper physical Jordan iterate
forces at most D distinct physical branch values, independently of n. -/
theorem actual_proper_iterate_critical_values {d n D:ℕ}(hd:2 ≤ d)(c:ℂ)
    {U V:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hV:TauCeti.IsJordanDomain V)
    (hMap:((criticalIter d c)^[n]) '' U=V)
    (hProp:∀K:Set ℂ,IsCompact K → K⊆V → IsCompact (U∩((criticalIter d c)^[n])⁻¹'K))
    (hB:∀w∈V,Nonempty ({z:ℂ//z∈U∧(criticalIter d c)^[n] z=w}↪Fin D)):
    ∃Q:Finset ℂ,Q.card ≤ D∧(Q:Set ℂ)⊆V∧
      ∀z∈U,deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q:=by
  let f:=criticalIter d c
  obtain ⟨a,ha⟩:=hU.nonempty
  have haV:f^[n] a∈V:=hMap ▸ mem_image_of_mem _ ha
  have hUeq:=actual_proper_open_component (LittleCycleDynamics.iterate_holo d c n).continuous
    hU.isOpen hU.isConnected.isPreconnected hV.isOpen hMap hProp ha
  have hEq:TauCeti.filledHull V=V:=(hV.isSimplyConnected.filledHull_subset hV.isOpen).antisymm TauCeti.subset_filledHull
  have hVfull:IsPreconnected Vᶜ:=by
    rw [←hEq]
    exact (TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex];exact Cardinal.one_lt_two) hV.isBounded).isPreconnected
  obtain ⟨k,Q,hCard,hQV,hCrit,hFib⟩:=
    component_critical_count hd c hV.isOpen hV.isConnected.isPreconnected hV.isBounded hVfull n haV
  have hs:(PolynomialCovering.criticalValueSet d c n).Finite:=(Set.finite_Icc 1 n).image _
  have hReg:∃y∈V,y∉PolynomialCovering.criticalValueSet d c n:=by
    by_contra! h
    obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.1 hV.isOpen (f^[n] a) haV
    have hSub:ball (f^[n] a) r⊆PolynomialCovering.criticalValueSet d c n:=
      fun z hz=>h z (hB hz)
    have H:=measure_mono (μ:=(volume:Measure ℂ)) hSub
    rw [hs.measure_zero _] at H
    exact (not_le_of_gt (measure_ball_pos volume _ hr)) H
  obtain ⟨y,hy,hyReg⟩:=hReg
  have hReg' : ∀ i : ℕ, 0 < i → i ≤ n → f^[i] 0 ≠ y := fun i hi hin he=>
    hyReg ⟨i,⟨hi,hin⟩,he⟩
  have hK:=hFib y hy hReg'
  rw [←hUeq] at hK
  obtain ⟨eB⟩:=hB y hy
  have hD:Nat.card {z:ℂ//z∈U∧f^[n] z=y}≤D:=by simpa using Nat.card_le_card_of_injective eB eB.injective
  have hkD:d^k ≤ D:=by rw [hK] at hD;exact hD
  have hk:k≤d^k:=(show k<2^k from Nat.lt_two_pow_self).le.trans (pow_le_pow_left' hd k)
  refine ⟨Q,hCard.trans (hk.trans hkD),hQV,?_⟩
  intro z hz hder
  exact hCrit z (hUeq ▸ hz) hder

end GeneralMultibrot.ActualProperIterateCriticalCountCore
