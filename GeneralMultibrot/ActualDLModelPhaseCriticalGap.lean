/-
All genuine noncritical periodic petals lie outside the true
critical gap of the normalized satellite portrait. Thus the actual
beta-side backward chain can meet the whole bush only along its
critical petal contact.
-/
module
public import GeneralMultibrot.ActualDLNormalizedModelBetaChain
public import GeneralMultibrot.ActualSatelliteChildGapAssignment
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.ActualDLNormalizedModelBetaChain GeneralMultibrot.ActualSatelliteChildGapAssignment
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualArbitraryChildPhaseNoncut GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.CutTopology GeneralMultibrot.ActualDLCompactInverseChain
namespace GeneralMultibrot.ActualDLModelPhaseCriticalGap
set_option maxHeartbeats 1550000

/-- A complete actual q-cycle of child petals at a true fixed
model divider. No other phase occupies the critical gap, even
though all phases touch the same divider. -/
theorem actual_model_other_phase_avoids_critical_gap {d q:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d)(hq:2≤q)(ha:ExactPeriodicPoint d c a 1)(hRep:1<‖cycleMultiplier d c a 1‖)
    {A B:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    {C D:ℝ}(hCrit:NextGap (landingAngles d hd c a) C D)(hD1:D<C+1)
    (h0C:(0:ℂ)∈inside hd c a C D)
    (L:LittleReturn d c q)(hU:L.U=connectedComponentIn (((criticalIter d c)^[q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)(haK:a∈littleFill L):
    ∀i:ℕ,0 < i → i < q →Disjoint (((criticalIter d c)^[i] ''littleFill L)\{a}) (closure (inside hd c a C D)):=by
  let f:=criticalIter d c
  let K:=littleFill L
  have hq0:0<q:=by omega
  obtain ⟨hKc,hKp,_,hKn⟩:=actual_little_fill_geometry hd hq0 L hU hVb hVf hSkip h0
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hq0 L (mem_littleCycle.2 ⟨0,hq0,z,hz,by simp⟩)
  have hGlobal:MapsTo (f^[1]) (filledJuliaSet d c) (filledJuliaSet d c):=by
    rw[iterate_one];exact fun z hz=>by rwa[←preimage_filledJuliaSet hd] at hz
  have haFix:f a=a:=by simpa only[orbitPoint,iterate_one] using ha.periodic.2
  have hAFix(i:ℕ):f^[i] a=a:=IsFixedPt.iterate haFix i
  have hN(i:ℕ)(hi : i < q):IsPreconnected ((f^[i] ''K)\{a}):=
    (actual_arbitrary_little_phase_noncut hd hq0 hi hc L hU hVc hVb hVf hSkip h0
      (hAFix i ▸ mem_image_of_mem _ haK) hA hAP).2.2.2
  have ha0:(0:ℂ)≠a:=fun he=>connectedComponentIn_subset _ _ h0C
    (show 0∈cut hd c a C D from he.symm ▸ (Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩:a∈cut hd c a C D))
  obtain ⟨X,Y,hG,hInj,hMat,hCov⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq hc ha hRep hA
    (by simpa only[one_mul] using hAP) (by simpa only[one_mul] using hAM) subset_rfl hGlobal hKp haK
    ⟨0,h0,ha0⟩ hKG (fun i hi=>by simpa only[one_mul] using hN i hi)
  let j₀:Fin q:=⟨0,hq0⟩
  have h0U:0∈inside hd c a (X j₀) (Y j₀):=by
    apply (hMat j₀).2
    simpa only[j₀,one_mul,iterate_zero,image_id] using (show 0∈K\{a} from ⟨h0,ha0⟩)
  have hEq:=actual_shared_adjacent_gap_marks_equal hd hc hCrit hD1 (hG j₀).1 (hG j₀).2 ⟨0,h0C,h0U⟩
  intro i hi hiq
  let j:Fin q:=⟨i,hiq⟩
  have hNE:phaseAngle C≠phaseAngle (X j):=fun he=>by have hji:=hInj (hEq.1.symm.trans he);exact (Nat.ne_of_gt hi) (congrArg Fin.val hji.symm)
  have hOpp:=other_adjacent_gap_in_opposite_side hd hc hCrit hD1 (hG j).1 (hG j).2 hNE
  refine disjoint_left.2 ?_
  intro z hz hzC
  have hzU:z∈inside hd c a (X j) (Y j):=(hMat j).2 (by simpa only[j,one_mul] using hz)
  have hCopp:outside hd c a C D=(closure (inside hd c a C D))ᶜ:=
    (opposite_sector_eq hd c a C D).symm.trans (opposite_sector_compl_closure hd hc hCrit.2.2.1 hD1 hCrit.1 hCrit.2.1)
  have hzO:z∈outside hd c a C D:=hOpp hzU
  rw[hCopp] at hzO
  exact hzO hzC

end GeneralMultibrot.ActualDLModelPhaseCriticalGap
