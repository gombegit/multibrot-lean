/-
Actual characteristic-ray return geometry, degree d≥2. All raw
capture choices (reference path, root-disk radius, ray truncation and
common tube width) are made prior to selecting the actual filled
target. No trivial-fiber, rigidity, local-connectivity or global
a-priori-bound hypothesis is used.
-/
module
public import GeneralMultibrot.ActualRawCaptureAssembly
public import GeneralMultibrot.ActualCharacteristicSamples
public import GeneralMultibrot.ActualRawTargetCap
public import GeneralMultibrot.ActualOldGateArc
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicPath
open GeneralMultibrot.ActualCharacteristicSamples
open GeneralMultibrot.ActualRawCaptureAssembly
open GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualSelectedTubeCapture
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRawTargetCap
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFilledTargetPullback
open GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualRawReturnClosedLowerCap
set_option maxHeartbeats 2500000

/-- Complete raw nesting and earlier-phase exclusion for an actual
repelling characteristic periodic ray pair. The critical-value trapping
needed for renormalization itself is a subsequent dynamical itinerary
question, not part of this geometric theorem. -/
theorem actual_characteristic_raw_return_closed_lower_cap {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B H : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c q) (hB : B∈landingAngles d hd c q)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    (hAM : ∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix : orbitPoint d c q n=q) (hRep : 1<‖cycleMultiplier d c q n‖)
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2)))) :
    ∃ V : Set ℂ,IsOpen V ∧ IsPreconnected V ∧ Bornology.IsBounded V ∧ IsPreconnected Vᶜ ∧
      q∈V ∧ c∈V ∧ sectorBelow hd c A B H q⊆V ∧
      (∀ H' : ℝ,0<H'→H'<H→closure (sectorBelow hd c A B H' q)⊆V) ∧
      V⊆{z : ℂ | greenPotential d c z<H} ∧
      (∀ k,0<k→k<n→c∉backwardSource d c n k V q) ∧
      closure (backwardSource d c n 0 V q)⊆V ∧
      InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 V q) := by
  classical
  let Q := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let a := physicalStrip hd c (1,(A+B)/2)
  let b := physicalStrip hd c (1,(B+A+1)/2)
  let U := connectedComponentIn Qᶜ a
  let W := connectedComponentIn Qᶜ b
  let R := sectorBelow hd c A B H q
  have hAL : Tendsto (fun v=>physicalStrip hd c (v,A)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL : Tendsto (fun v=>physicalStrip hd c (v,B)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  obtain ⟨hUo,hWo,hDis,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hG : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo : IsOpen R := hUo.inter (isOpen_lt hG continuous_const)
  have hRc : IsPreconnected R := actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hcR : c∈R := ⟨hcU,by
    change greenPotential d c c<H
    have h0 := greenPotential_step d hd c 0
    rw [PolynomialCovering.criticalIter_zero (by omega : 0<d) c,greenPotential_zero_of_mem hd hc,mul_zero] at h0
    rwa [h0]⟩
  obtain ⟨P,hPcomp,hPc,hcP,hPHigh,hPU⟩ := actual_reference_path hd hc hAB hB1 hH hAL hBL hcU
  have hSP : Disjoint (closure W) P := Set.disjoint_left.mpr (fun _ hzW hzP=>
    Set.disjoint_left.mp (hDis.closure_right hUo) (hPU hzP) hzW)
  -- All root disk neighborhoods and radii are chosen before the raw region.
  let Early (m : ℕ) (ρ : ℝ) : Prop :=
    ∀ (V : Set ℂ) (p : ℂ),ball q ρ⊆V →
      (∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
        (criticalIter d c)^[m] z=q→z∈closure W) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
        (criticalIter d c)^[m] z∈ball q ρ→z∉P
  have hEarlyEv : ∀ᶠ ρ : ℝ in 𝓝[>] 0,∀ m∈Finset.Icc 1 n,Early m ρ := by
    apply (eventually_all_finset _).2
    intro m hm
    obtain ⟨δ,hδ,hD⟩ := earlier_selected_disk_capture (m:=m) hd c q hPcomp.isClosed hSP
    have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0,ρ∈Ioo (0:ℝ) δ := Ioo_mem_nhdsGT hδ
    exact hh.mono (fun ρ hρ=>hD ρ hρ.1 hρ.2.le)
  let Final (ρ : ℝ) : Prop :=
    ∃ CD : Set ℂ,IsCompact CD ∧ CD⊆R∪ball q ρ ∧
      ∀ (V : Set ℂ) (p : ℂ),ball q ρ⊆V →
      (∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) p,
        (criticalIter d c)^[n] z=q→z∈closure U) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) p,
        (criticalIter d c)^[n] z∈ball q ρ→z∈CD
  have hFinalEv : ∀ᶠ ρ : ℝ in 𝓝[>] 0,Final ρ := by
    obtain ⟨δ,hδ,hD⟩ := final_selected_disk_capture hd hFix hRep hRo
      (final_root_inside_raw_sector hd hc n hH hAL hBL)
    have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0,ρ∈Ioo (0:ℝ) δ := Ioo_mem_nhdsGT hδ
    exact hh.mono (fun ρ hρ=>hD ρ hρ.1 hρ.2.le)
  have hqG : greenPotential d c q=0 := by
    simpa [completedRay,extendLanding] using completedRay_green hd hc hAL 0 le_rfl
  have hBallEv : ∀ᶠ ρ : ℝ in 𝓝[>] 0,ball q ρ⊆{z : ℂ | greenPotential d c z<H} := by
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
      (hG.continuousAt (Iio_mem_nhds (show greenPotential d c q<H by rwa [hqG])))
    have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0,ρ∈Ioo (0:ℝ) δ := Ioo_mem_nhdsGT hδ
    exact hh.mono (fun ρ hρ=>(ball_subset_ball hρ.2.le).trans hsub)
  have hPos : ∀ᶠ ρ : ℝ in 𝓝[>] 0,0<ρ := self_mem_nhdsWithin
  obtain ⟨ρ,⟨⟨hEarly,hFinal⟩,hBall⟩,hρ⟩ := (((hEarlyEv.and hFinalEv).and hBallEv).and hPos).exists
  obtain ⟨CD,hCD,hCDsub,hDiskFinal⟩ := hFinal
  -- Actual landing supplies a uniformly short low ray segment inside this disk.
  obtain ⟨sA,hsA,hLowA0⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hAL.eventually (ball_mem_nhds q hρ))
  obtain ⟨sB,hsB,hLowB0⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hBL.eventually (ball_mem_nhds q hρ))
  let s := min (min sA sB) (H/2)
  have hs : 0<s := lt_min (lt_min hsA hsB) (half_pos hH)
  have hsH : s<H := (min_le_right _ _).trans_lt (half_lt_self hH)
  have hLowA : ∀ v∈Ioc 0 s,physicalStrip hd c (v,A)∈ball q ρ :=
    fun v hv=>hLowA0 ⟨hv.1,hv.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hLowB : ∀ v∈Ioc 0 s,physicalStrip hd c (v,B)∈ball q ρ :=
    fun v hv=>hLowB0 ⟨hv.1,hv.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  -- Uniformly choose the actual positive ray-tube width over every finite
  -- backward exponent, the two marks, and every finite deck representative.
  have hTubeEarlierEv : ∀ᶠ ε : ℝ in 𝓝[>] 0,∀ m∈Finset.Icc 1 n,
      ∀ v∈({A,B}:Finset ℝ),∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^m)),
        physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(v+j)/(d:ℝ)^m)∈closure W →
        closedTube hd c ((v+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆Pᶜ := by
    classical
    apply (eventually_all_finset _).2
    intro m hm
    apply (eventually_all_finset _).2
    intro v hv
    apply (eventually_all_finset _).2
    intro j hj
    exact earlier_selected_tube_eventual hd (by have := (Finset.mem_Icc.mp hm).1;omega)
      hc hAB hB1 hs hsH hAL hBL hPcomp hPU j
  have hTubeFinalEv : ∀ᶠ ε : ℝ in 𝓝[>] 0,∀ v∈({A,B}:Finset ℝ),
      ∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^n)),
        physicalStrip hd c ((s+H)/(2*(d:ℝ)^n),(v+j)/(d:ℝ)^n)∈closure U →
        closedTube hd c ((v+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (H/(d:ℝ)^n) (ε/(d:ℝ)^n)⊆
          rawRegion hd c A B H s ε ρ q := by
    classical
    apply (eventually_all_finset _).2
    intro v hv
    apply (eventually_all_finset _).2
    intro j hj
    exact final_selected_tube_eventual hd hn hc hAB hB1 hs hsH hAL hBL hLowA hLowB j
  obtain ⟨ε,⟨hTubeEarlier,hTubeFinal⟩,hε⟩ := ((hTubeEarlierEv.and hTubeFinalEv).and hPos).exists
  let D := rawRegion hd c A B H s ε ρ q
  obtain ⟨N,Rbig,hFill⟩ := exists_actual_raw_filled_target hd hc hAB hB1 hs hsH hε hρ hAL hBL
  let V := target N q
  have hVo := hFill.target_open
  have hVb := hFill.target_bounded
  have hVf := hFill.target_full
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hDV : D⊆V := hFill.raw_subset_target
  have hRD : R⊆D := fun _ hz=>Or.inl (Or.inl (Or.inl hz))
  have hBD : ball q ρ⊆D := fun _ hz=>Or.inr hz
  have hqV : q∈V := hDV (hBD (mem_ball_self hρ))
  have hBV := hBD.trans hDV
  have hVC : V⊆{z : ℂ | greenPotential d c z<H} :=
    actual_filled_target_below_cap hd hc hH hFill (actual_raw_region_below_cap hd hc hs hBall)
  obtain ⟨hSample₀,hSampleEarlier⟩ :=
    actual_characteristic_backward_samples hd hn hc hAB hB1 hH hA hB hAP hAM hFix hEx hVo hqV
  have hCut := actual_characteristic_cut_avoid (H:=H) hd hc hA hB hAvoid
  have hEarlierCapture : ∀ k,0<k→k<n→
      backwardSource d c n k V q ∩ (((criticalIter d c)^[n-k]) ⁻¹' R)⊆W →
      ∀ z∈P,z∈backwardSource d c n k V q→(criticalIter d c)^[n-k] z∉D := by
    intro k hk hkn hRaw
    have hm : n-k∈Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    apply earlier_raw_capture_from_parts hd hc (n-k) hAB hB1 hs hsH hε hAL hBL hVo hDV hPU hRaw
    · intro v hv j hj
      exact hTubeEarlier (n-k) hm v (by simpa using hv) j hj
    · exact hEarly (n-k) hm V _ hBV
  let FinalSide : Prop := backwardSource d c n 0 V q ∩ (((criticalIter d c)^[n]) ⁻¹' R)⊆U
  have hFinalCapture : FinalSide →
      ∃ C' : Set ℂ,IsClosed C'∧C'⊆D∧
        ∀ z∈backwardSource d c n 0 V q,(criticalIter d c)^[n] z∈D→z∈C' := by
    intro hRaw
    have hRaw' : connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) q ∩
        (((criticalIter d c)^[n]) ⁻¹' R)⊆U := by
      simpa only [FinalSide,backwardSource,Nat.sub_zero,iterate_zero,id_eq] using hRaw
    obtain ⟨C',hC',hC'D,hCap⟩ :=
      final_raw_capture_from_parts hd hn hc hAB hB1 hs hsH hε hρ hAL hBL hLowA hLowB hVo hDV
        hRaw' (fun v hv j hj=>hTubeFinal v (by simpa using hv) j hj) hCD hCDsub (hDiskFinal V q hBV)
    exact ⟨C',hC',hC'D,by simpa only [backwardSource,Nat.sub_zero,iterate_zero,id_eq] using hCap⟩
  have hChoose : ∃ C' : Set ℂ,IsClosed C'∧C'⊆D∧
      (FinalSide → ∀ z∈backwardSource d c n 0 V q,(criticalIter d c)^[n] z∈D→z∈C') := by
    by_cases h : FinalSide
    · obtain ⟨C',hC',hC'D,hCap⟩ := hFinalCapture h
      exact ⟨C',hC',hC'D,fun _=>hCap⟩
    · exact ⟨∅,isClosed_empty,empty_subset _,fun h'=>False.elim (h h')⟩
  obtain ⟨C',hC',hC'D,hCap⟩ := hChoose
  have hfix' : (criticalIter d c)^[n] q=q := hFix
  obtain ⟨hEarlier,hNest,hTail⟩ := actual_backward_sector_chain hd c q hn hFill hH hVC hfix'
    hRo hRc hcR hRD (fun k _=>hCut (n-k)) hSample₀ hSampleEarlier hPc hcP hPHigh
    hEarlierCapture hC' hC'D hCap
  have hClosedCap (H' : ℝ) (hH' : 0<H') (hH'H : H'<H) :
      closure (sectorBelow hd c A B H' q)⊆V := by
    have hRayA(v:ℝ)(hv:v∈Icc 0 H'):completedRay hd c A q v∈D := by
      by_cases hv0:v=0
      · subst v
        simp [completedRay,extendLanding,hBD (mem_ball_self hρ)]
      · have hvp:0<v:=lt_of_le_of_ne hv.1 (Ne.symm hv0)
        rw [completedRay,extendLanding,if_pos hvp]
        by_cases hvs:v≤s
        · exact hBD (hLowA v ⟨hvp,hvs⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨(v,A),⟨⟨lt_of_not_ge hvs,hv.2.trans_lt hH'H⟩,⟨by linarith,by linarith⟩⟩,rfl⟩))
    have hRayB(v:ℝ)(hv:v∈Icc 0 H'):completedRay hd c B q v∈D := by
      by_cases hv0:v=0
      · subst v
        simp [completedRay,extendLanding,hBD (mem_ball_self hρ)]
      · have hvp:0<v:=lt_of_le_of_ne hv.1 (Ne.symm hv0)
        rw [completedRay,extendLanding,if_pos hvp]
        by_cases hvs:v≤s
        · exact hBD (hLowB v ⟨hvp,hvs⟩)
        · exact Or.inl (Or.inr ⟨(v,B),⟨⟨lt_of_not_ge hvs,hv.2.trans_lt hH'H⟩,⟨by linarith,by linarith⟩⟩,rfl⟩)
    let T:=sectorBelow hd c A B H' q
    have hTopen:IsOpen T:=hUo.inter (isOpen_lt hG continuous_const)
    have hF:frontier T=ActualSectorJordanApproach.capJordan hd c A B H' q:=
      ActualOldGateArc.actual_truncated_sector_frontier_eq hd hc hH' hAB hB1 hAL hBL
    intro z hz
    apply hDV
    by_cases hzT:z∈T
    · exact hRD ⟨hzT.1,hzT.2.trans hH'H⟩
    · have hzJ:z∈ActualSectorJordanApproach.capJordan hd c A B H' q:=by
        rw [←hF]
        exact ⟨hz,by simpa only [hTopen.interior_eq] using hzT⟩
      rw [ActualSectorJordanApproach.capJordan_eq_three_arcs hd c hH' hAB] at hzJ
      rcases hzJ with (⟨v,hv,rfl⟩|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|⟨v,hv,rfl⟩
      · exact hRayA v hv
      · change v=H' at hv
        subst v
        change θ∈Icc A B at hθ
        rcases eq_or_lt_of_le hθ.1 with hEq|hAl
        · subst θ
          have he:=hRayA H' ⟨hH'.le,le_rfl⟩
          simpa only [completedRay,extendLanding,if_pos hH'] using he
        · rcases eq_or_lt_of_le hθ.2 with hEq|hBl
          · subst θ
            have he:=hRayB H' ⟨hH'.le,le_rfl⟩
            simpa only [completedRay,extendLanding,if_pos hH'] using he
          · apply hRD
            refine ⟨hEU ⟨(H',θ),⟨hH',⟨hAl,hBl⟩⟩,rfl⟩,?_⟩
            change greenPotential d c (physicalStrip hd c (H',θ))<H
            rw [physicalStrip_green hd hc hH']
            exact hH'H
      · exact hRayB v hv
  exact ⟨V,hVo,hVc,hVb,hVf,hqV,hDV (hRD hcR),hRD.trans hDV,hClosedCap,hVC,hEarlier,hNest,hTail⟩

end GeneralMultibrot.ActualRawReturnClosedLowerCap
