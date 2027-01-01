/-
Actual complete phase avoidance of the characteristic value sector
of a genuine satellite return. The proof deals with all absolute
residues; if the older dividing vertex returns earlier, the q
touching child phases occupy different genuine adjacent gaps.
-/
module
public import GeneralMultibrot.ActualSatelliteChildGapAssignment
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualRawStripNesting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualRawStripRelativeFiber
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualSatelliteChildGapAssignment
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFixedPortraitTransitive
namespace GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance
set_option maxHeartbeats 2500000

theorem actual_satellite_nonvalue_phases_avoid_characteristic {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈multibrotSet d)(hp:ExactPeriodicPoint d c y p)
    (hRep:1<‖cycleMultiplier d c y p‖)
    (L:LittleReturn d c (p*q))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ k : ℕ, (0 < k) → (k < p*q) → (criticalIter d c)^[k] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L)
    {A B:ℝ}(hAB:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM : ∀ k, (0 < k) → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (inside hd c y A B))
    (hyK:y∈criticalIter d c '' littleFill L)
    (hKCl:criticalIter d c '' littleFill L⊆closure (inside hd c y A B))
    (hLower:∀z∈criticalIter d c ''littleFill L,∀ j : ℕ, (0 < j) → (j < p*q) → orbitPoint d c z j=z → z=y):
    ∀ i : ℕ, (0 < i) → (i < p*q) → Disjoint ((criticalIter d c)^[i] '' (criticalIter d c ''littleFill L))
      (inside hd c y A B):=by
  let f:=criticalIter d c
  let n:=p*q
  let K:=f ''littleFill L
  let S:=inside hd c y A B
  let J:=outside hd c y A B
  have hn:0<n:=Nat.mul_pos hp.1 (by omega)
  have hKf:K⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    change w∈f ⁻¹' filledJuliaSet d c
    rw[preimage_filledJuliaSet hd]
    exact littleCycle_subset_filled hn L
      (mem_littleCycle.2 ⟨0,hn,w,hw,by simp⟩)
  have hFJ:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa[←preimage_filledJuliaSet hd c] at hz
  have hInv:MapsTo (f^[n]) K K:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[show f^[n] (f z)=f (f^[n] z) by rw[←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem _ (littleFill_return_invariant L hz)
  have hGeo:=actual_relative_child_all_phases_noncut hd hp.1 (by omega:0<q) hc hp.periodic.2 L hU hVc hVb hVf hSkip h0
    (show y∈f^[1] ''littleFill L by simpa only [iterate_one] using hyK) hAB.1 hAP
  have hKc:IsPreconnected K:=by simpa only [Nat.mul_zero,iterate_zero,image_id,iterate_one] using (hGeo 0).2.2.1
  have hKne:(K\{y}).Nonempty:=by simpa only [Nat.mul_zero,iterate_zero,image_id,iterate_one] using (hGeo 0).2.2.2.1
  have hKn:∀j<q,IsPreconnected ((f^[p*j] '' K)\{y}):=fun j _=>by simpa only [iterate_one] using (hGeo j).2.2.2.2
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨_,_,hDis,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hAL hBL
  have hKS:K\{y}⊆S:=by
    intro z hz
    have h:=CutTopology.closure_comp hLine.1 _ (hKCl hz.1)
    rcases h with h|h
    · exact h
    · have he:z∈filledJuliaSet d c∩cut hd c y A B:=⟨hKf hz.1,h⟩
      rw[show filledJuliaSet d c∩cut hd c y A B={y} from hLine.2] at he
      exact (hz.2 he).elim
  obtain ⟨P,Q,hGap,hInj,hSides,hCover⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq hc hp hRep
    hAB.1 hAP hAM (K:=filledJuliaSet d c) (C:=K) Subset.rfl (hFJ.iterate p) hKc hyK hKne hKf hKn
  let j₀:Fin q:=⟨0,by omega⟩
  have hLeftPhase:phaseAngle (P j₀)=phaseAngle A:=by
    obtain ⟨z,hz⟩:=hKne
    have hzS:z∈S:=hKS hz
    have hzT:z∈inside hd c y (P j₀) (Q j₀):=(hSides j₀).2 (by
      change z∈(f^[p*j₀.val] '' K)\{y}
      simpa only [j₀,Nat.mul_zero,iterate_zero,image_id] using hz)
    exact (actual_shared_adjacent_gap_marks_equal hd hc (hGap j₀).1 (hGap j₀).2 hAB hB1 ⟨z,hzT,hzS⟩).1
  intro i hi hin
  by_cases hpd:p∣i
  · obtain ⟨j,rfl⟩:=hpd
    have hj:0<j:=by
      by_contra! h
      have he:j=0:=by omega
      rw[he,mul_zero] at hi
      omega
    have hjq:j<q:=lt_of_not_ge fun h=>not_lt_of_ge (Nat.mul_le_mul_left p h) hin
    let k:Fin q:=⟨j,hjq⟩
    have hk:k≠j₀:=fun he=>Nat.ne_of_gt hj (congrArg Fin.val he)
    have hPhase:phaseAngle A≠phaseAngle (P k):=fun h=>hk (hInj (hLeftPhase.trans h).symm)
    have hOpp:=other_adjacent_gap_in_opposite_side hd hc hAB hB1 (hGap k).1 (hGap k).2 hPhase
    refine disjoint_left.2 ?_
    intro z hz hzS
    have hzNe:z≠y:=fun he=>connectedComponentIn_subset _ _ hzS
      (show z∈cut hd c y A B from by rw[he];exact Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
    have hzOpp:=hOpp ((hSides k).2 ⟨hz,hzNe⟩)
    exact disjoint_left.1 hDis hzS hzOpp
  · have hNo:y∉f^[i] '' K:=by
      rintro ⟨z,hz,hzy⟩
      have hYi:f^[n] y=y:=by
        rw[show n=p*q from rfl,iterate_mul]
        exact Function.iterate_fixed hp.periodic.2 q
      have hI:=actual_value_phase_shift_inj hd hn hin L hU hVc hVb hVf hSkip h0
      have hZfix:f^[n] z=z:=hI (hInv hz) hz (by rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,hzy,hYi])
      have hZeq:z=f^[n-i] y:=by rw[←hzy,←iterate_add_apply,Nat.sub_add_cancel hin.le,hZfix]
      have hZp:orbitPoint d c z p=z:=by
        change f^[p] z=z
        rw[hZeq,←iterate_add_apply,Nat.add_comm,iterate_add_apply,show f^[p] y=y from hp.periodic.2]
      have hpN:p<n:=by dsimp[n];nlinarith
      have hzy0:z=y:=hLower z hz p hp.1 hpN hZp
      have hYi':IsPeriodicPt f i y:=by change f^[i] y=y;simpa only [hzy0] using hzy
      exact hpd (by rw[←hp.2];exact hYi'.minimalPeriod_dvd)
    have hKi:f^[i] ''K⊆filledJuliaSet d c:=image_subset_iff.mpr ((hFJ.iterate i).comp hKf)
    have hKiC:IsPreconnected (f^[i] ''K):=hKc.image _ (by
      exact (Continuous.iterate (show Continuous f from by unfold f criticalIter;fun_prop) i).continuousOn)
    have hKiCut:f^[i] ''K⊆(cut hd c y A B)ᶜ:=by
      intro z hz hzG
      have he:z∈filledJuliaSet d c∩cut hd c y A B:=⟨hKi hz,hzG⟩
      rw[show filledJuliaSet d c∩cut hd c y A B={y} from hLine.2] at he
      exact hNo (he ▸ hz)
    have hMark:f^[i] y∈f^[i] ''K:=mem_image_of_mem _ hyK
    have hN:f^[i] y∉S:=by
      intro hyS
      have hA':(d:ℝ)^i*A∈landingAngles d hd c (f^[i] y):=actual_ray_shift_lands (k:=i) hd hc hAB.1
      have hm:f^[i] y∈actualClosedRay hd c ((d:ℝ)^i*A) (f^[i] y):=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
      exact disjoint_left.1 (hAvoid i _ hA') hm hyS
    have hyJ:f^[i] y∈J:=by
      have hh:f^[i] y∈S∪J:=hCov.symm ▸ hKiCut hMark
      exact hh.resolve_left hN
    have hSub:f^[i] '' K⊆J:=by
      have hh:=hKiC.subset_connectedComponentIn hMark hKiCut
      change f^[i] ''K⊆J
      have he:J=connectedComponentIn (cut hd c y A B)ᶜ (f^[i] y):=connectedComponentIn_eq hyJ
      rw[he]
      exact hh
    exact disjoint_left.2 (fun z hz hzS=>disjoint_left.1 hDis hzS (hSub hz))

end GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance
