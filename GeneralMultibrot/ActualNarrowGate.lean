/- Strengthening of actual raw geometry: EVERY point of the physical
reference path, not just the critical value, avoids each earlier backward
component. This is the noncritical common gate needed to fix angular digits. -/
module
public import GeneralMultibrot.ActualRawReturnGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.ActualCriticalValuePullZero
open GeneralMultibrot.ActualFilledTargetPullback GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualCharacteristicSamples
open GeneralMultibrot.ActualRawCaptureAssembly GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.ActualSelectedTubeCapture
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawTargetCap GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNarrowGate
set_option maxHeartbeats 2800000
/-- Genuine reverse-marked-sector induction. The finite raw capture
    certificates are separate hypotheses and are used only after the
    corresponding raw-core side has been proved. -/
theorem actual_backward_sector_chain_gate_avoid {d n : ℕ} (hd : 2≤d) (c y : ℂ) (hn : 0<n)
    {D N Q R P C' : Set ℂ} {ρ cap : ℝ} {a b : ℂ}
    (hFill : RawFill D N y ρ) (hcap : 0<cap)
    (hVC : target N y⊆{z : ℂ | greenPotential d c z<cap})
    (hFix : (criticalIter d c)^[n] y=y)
    (hRo : IsOpen R) (hRc : IsPreconnected R) (hcR : c∈R) (hRD : R⊆D)
    (hCutAvoid : ∀ k<n,∀ w∈Q,(criticalIter d c)^[n-k] w∉R)
    (hSample₀ : ∃ z∈backwardSource d c n 0 (target N y) y ∩ (((criticalIter d c)^[n]) ⁻¹' R),
      z∈connectedComponentIn Qᶜ a)
    (hSampleEarlier : ∀ k,0<k → k<n →
      ∃ z∈backwardSource d c n k (target N y) y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R),
        z∈connectedComponentIn Qᶜ b)
    (hP : IsPreconnected P) (hcP : c∈P)
    (hPHigh : ∃ p∈P,cap≤greenPotential d c p)
    (hEarlierCapture : ∀ k,0<k → k<n →
      backwardSource d c n k (target N y) y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R)⊆
        connectedComponentIn Qᶜ b →
      ∀ z∈P, z∈backwardSource d c n k (target N y) y → (criticalIter d c)^[n-k] z∉D)
    (hC : IsClosed C') (hCD : C'⊆D)
    (hFinalCapture :
      backwardSource d c n 0 (target N y) y ∩ (((criticalIter d c)^[n]) ⁻¹' R)⊆
        connectedComponentIn Qᶜ a →
      ∀ z∈backwardSource d c n 0 (target N y) y, (criticalIter d c)^[n] z∈D → z∈C') :
    (∀ k,0<k → k<n → c∉backwardSource d c n k (target N y) y) ∧
    closure (backwardSource d c n 0 (target N y) y)⊆target N y ∧
    InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 (target N y) y) ∧
    (∀ k, 0 < k → k < n → Disjoint P (backwardSource d c n k (target N y) y))  := by
  obtain ⟨he,hnest,htail⟩:=actual_backward_sector_chain hd c y hn hFill hcap hVC hFix hRo hRc hcR hRD
    hCutAvoid hSample₀ hSampleEarlier hP hcP hPHigh hEarlierCapture hC hCD hFinalCapture
  refine ⟨he,hnest,htail,?_⟩
  intro k hk hkn
  have hVo:=hFill.target_open
  have hVc:IsPreconnected (target N y):=isPreconnected_connectedComponentIn
  have hVb:=hFill.target_bounded
  have hVf:=hFill.target_full
  have hyV:y∈target N y:=hFill.raw_subset_target hFill.root
  have hRV:R⊆target N y:=hRD.trans hFill.raw_subset_target
  have hLater:∀j,k<j → j<n → c∉backwardSource d c n j (target N y) y:=fun j hj hjn=>he j (by omega) hjn
  have hCore:=backward_raw_core_connected hd c y hVo hVc hVb hVf hFix hyV hkn hLater hRo hRc hcR hRV
  obtain ⟨z,hz,hzSide⟩:=hSampleEarlier k hk hkn
  have hSide:=raw_core_in_sampled_side hCore (hCutAvoid k hkn) hz hzSide
  have hAvoid:=hEarlierCapture k hk hkn hSide
  refine disjoint_left.2 fun a ha haW=>?_
  have hPW:=hFill.pullback_stay (return_continuous d c (n-k)) hP hAvoid ha haW
  obtain ⟨p,hp,hpHigh⟩:=hPHigh
  have hw:((criticalIter d c)^[n-k]) p∈target N y:=
    (connectedComponentIn_subset (((criticalIter d c)^[n-k]) ⁻¹' target N y) ((criticalIter d c)^[k] y)) (hPW hp)
  have hh:=hVC hw
  change greenPotential d c ((criticalIter d c)^[n-k] p)<cap at hh
  rw [greenPotential_iterate d hd] at hh
  have hmul:1≤(d:ℝ)^(n-k):=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  exact not_lt_of_ge hpHigh ((le_mul_of_one_le_left (greenPotential_nonneg d hd c p) hmul).trans_lt hh)

/-- Complete raw nesting and earlier-phase exclusion for an actual
repelling characteristic periodic ray pair. The critical-value trapping
needed for renormalization itself is a subsequent dynamical itinerary
question, not part of this geometric theorem. -/
theorem actual_characteristic_raw_return_gate {d n : ℕ} (hd : 2≤d) (hn : 0<n)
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
    ∃ P V : Set ℂ,IsCompact P ∧ IsPreconnected P ∧ c∈P ∧ physicalStrip hd c (H,(A+B)/2)∈P ∧
      P⊆connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
        (physicalStrip hd c (1,(A+B)/2)) ∧ IsOpen V ∧ IsPreconnected V ∧ Bornology.IsBounded V ∧ IsPreconnected Vᶜ ∧
      q∈V ∧ c∈V ∧ sectorBelow hd c A B H q⊆V ∧
      V⊆{z : ℂ | greenPotential d c z<H} ∧
      (∀ k,0<k→k<n→c∉backwardSource d c n k V q) ∧
      closure (backwardSource d c n 0 V q)⊆V ∧
      InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 V q) ∧
      (∀ k,0<k → k<n → Disjoint P (backwardSource d c n k V q)) := by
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
  obtain ⟨hUo,hWo,hDis,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hG : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo : IsOpen R := hUo.inter (isOpen_lt hG continuous_const)
  have hRc : IsPreconnected R := actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hcR : c∈R := ⟨hcU,by
    change greenPotential d c c<H
    have h0 := greenPotential_step d hd c 0
    rw [PolynomialCovering.criticalIter_zero (by omega : 0<d) c,greenPotential_zero_of_mem hd hc,mul_zero] at h0
    rwa [h0]⟩
  let z:=physicalStrip hd c (H,(A+B)/2)
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hzU:z∈U:=hEU ⟨(H,(A+B)/2),⟨hH,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hUc:IsConnected U:=⟨⟨c,hcU⟩,isPreconnected_connectedComponentIn⟩
  let J:=(hUo.isConnected_iff_isPathConnected.mp hUc).joinedIn c hcU z hzU
  let P:=range J.somePath
  have hPcomp:IsCompact P:=isCompact_range J.somePath.continuous
  have hPc:IsPreconnected P:=(isConnected_range J.somePath.continuous).isPreconnected
  have hcP:c∈P:=⟨0,J.somePath.source⟩
  have hzP:z∈P:=⟨1,J.somePath.target⟩
  have hPHigh:∃z∈P,H≤greenPotential d c z:=⟨z,hzP,by
    change H≤greenPotential d c (physicalStrip hd c (H,(A+B)/2));rw [physicalStrip_green hd hc hH]⟩
  have hPU:P⊆U:=range_subset_iff.mpr J.somePath_mem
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
  obtain ⟨hEarlier,hNest,hTail,hGate⟩ := actual_backward_sector_chain_gate_avoid hd c q hn hFill hH hVC hfix'
    hRo hRc hcR hRD (fun k _=>hCut (n-k)) hSample₀ hSampleEarlier hPc hcP hPHigh
    hEarlierCapture hC' hC'D hCap
  exact ⟨P,V,hPcomp,hPc,hcP,hzP,hPU,hVo,hVc,hVb,hVf,hqV,hDV (hRD hcR),hRD.trans hDV,hVC,hEarlier,hNest,hTail,hGate⟩


end GeneralMultibrot.ActualNarrowGate
