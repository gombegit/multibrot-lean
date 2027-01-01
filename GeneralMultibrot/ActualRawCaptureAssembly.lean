/-
Glue exact selected side certificates into the actual raw geometric
capture implications. The raw core determines every selected root and
midpoint through polynomial openness. The compact capture union is not
chosen by presuming that a return domain is already nested.
-/
module
public import GeneralMultibrot.ActualCharacteristicPath
public import GeneralMultibrot.ActualFinalCoreCapture
public import GeneralMultibrot.ActualSelectedTubeCapture
public import GeneralMultibrot.ActualSelectedDiskCapture
public import GeneralMultibrot.ActualValuePhaseRawCore
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicPath
open GeneralMultibrot.ActualFinalCoreCapture
open GeneralMultibrot.ActualSelectedTubeCapture
open GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualRawCaptureAssembly
set_option maxHeartbeats 1500000

/-- The marked midpoint of each actual inverse strip maps to the genuine
boundary ray point at the positive mid-height. -/
theorem actual_tube_midpoint_image {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) (m : ℕ) {a H s : ℝ} (hs : 0<s) (hsH : s<H) (j : ℤ) :
    (criticalIter d c)^[m] (physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)) =
      physicalStrip hd c ((s+H)/2,a) := by
  let D : ℝ := (d:ℝ)^m
  have hD : 0<D := by dsimp [D]; positivity
  have hh : 0<(s+H)/(2*D) := div_pos (add_pos hs (hs.trans hsH)) (by positivity)
  rw [physicalStrip_iterate hd hc (q:=((s+H)/(2*D),(a+j)/D)) hh m]
  change physicalStrip hd c (D*((s+H)/(2*D)),D*((a+j)/D))=_
  rw [show D*((s+H)/(2*D))=(s+H)/2 by field_simp,
    show D*((a+(j:ℝ))/D)=a+j by field_simp,physical_turn]

/-- Actual tube selection by a geometric side, including all deck
representatives. Side conditions are applied to the true midpoint only. -/
theorem selected_tube_capture_from_actual_side {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) (m : ℕ) {a H s ε : ℝ}
    (hs : 0<s) (hsH : s<H) (hε : 0<ε)
    {V R S C : Set ℂ} {p : ℂ} (hVo : IsOpen V)
    (hTV : openTube hd c a s H ε⊆V)
    (hRaw : connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p ∩
      (((criticalIter d c)^[m]) ⁻¹' R)⊆S)
    (hMid : physicalStrip hd c ((s+H)/2,a)∈closure R)
    (hCap : ∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^m)),
      physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)∈closure S →
      closedTube hd c ((a+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆C) :
    ∃ K : Set ℂ,IsCompact K ∧ K⊆C ∧
      connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p ∩
       (((criticalIter d c)^[m]) ⁻¹' openTube hd c a s H ε)⊆K := by
  have hF := return_continuous d c m
  have hU : IsOpen (connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p) :=
    (hVo.preimage hF).connectedComponentIn
  apply selected_tube_compact_capture hd hc m hs hsH hε hTV
  intro j hj hW
  apply hCap j hj
  exact selected_boundary_lift_in_side hF (iterate_isOpenMap hd c m) hU hRaw hW
    (by rw [actual_tube_midpoint_image hd hc m hs hsH j]; exact hMid)

/-- Every actual selected target-disk root is likewise in the closure of
the proved geometric side. -/
theorem selected_actual_roots_in_side {d : ℕ} (hd : 2≤d) (c : ℂ) (m : ℕ)
    {V R S : Set ℂ} {q p : ℂ} (hVo : IsOpen V)
    (hRaw : connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p ∩
      (((criticalIter d c)^[m]) ⁻¹' R)⊆S)
    (hqR : q∈closure R) :
    ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
      (criticalIter d c)^[m] z=q→z∈closure S := by
  have hF := return_continuous d c m
  have hU : IsOpen (connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p) :=
    (hVo.preimage hF).connectedComponentIn
  intro z hz he
  exact selected_boundary_lift_in_side hF (iterate_isOpenMap hd c m) hU hRaw hz (he.symm ▸ hqR)

/-- The only possible boundary root of a genuine iterate fiber at the
characteristic vertex, when that root is in the selected closed side,
is the vertex itself. Every other selected root lies in the open raw
sector at potential zero. -/
theorem final_root_inside_raw_sector {d : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : c∈multibrotSet d) (m : ℕ) {A B H : ℝ} (hH : 0<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    ∀ p∈closure U,(criticalIter d c)^[m] p=q→p≠q→p∈sectorBelow hd c A B H q := by
  dsimp only
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hqK : q∈filledJuliaSet d c := by
    have hh : q∈({q}:Set ℂ) := mem_singleton q
    exact (hLine.2.symm ▸ hh : q∈filledJuliaSet d c ∩ G).1
  intro p hp hpq hpne
  have hpK : p∈filledJuliaSet d c := by
    rw [mem_filledJuliaSet_iff_green hd]
    have he : greenPotential d c ((criticalIter d c)^[m] p)=0 := by
      rw [hpq,greenPotential_zero_of_mem_filled hd hqK]
    rw [greenPotential_iterate d hd] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hpU : p∈U := by
    rcases CutTopology.closure_comp hLine.1 _ hp with h|h
    · exact h
    · have hs : p∈({q}:Set ℂ) := hLine.2 ▸ (⟨hpK,h⟩ : p∈filledJuliaSet d c ∩ G)
      exact (hpne hs).elim
  refine ⟨hpU,?_⟩
  change greenPotential d c p<H
  rw [greenPotential_zero_of_mem_filled hd hpK]
  exact hH

/-- Exact finite raw avoidance at an earlier phase. -/
theorem earlier_raw_capture_from_parts {d : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : c∈multibrotSet d) (m : ℕ) {A B H s ε ρ : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hs : 0<s) (hsH : s<H) (hε : 0<ε)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    {V P : Set ℂ} {p : ℂ} (hVo : IsOpen V)
    (hD : rawRegion hd c A B H s ε ρ q⊆V)
    (hPU : P⊆connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hRaw : connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p ∩
      (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H q)⊆
      connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
       (physicalStrip hd c (1,(B+A+1)/2)))
    (hTube : ∀ a∈({A,B}:Set ℝ),∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^m)),
       physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)∈
          closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
            (physicalStrip hd c (1,(B+A+1)/2))) →
       closedTube hd c ((a+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆Pᶜ)
    (hDisk : (∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
      (criticalIter d c)^[m] z=q→z∈closure (connectedComponentIn
        (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(B+A+1)/2)))) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
        (criticalIter d c)^[m] z∈ball q ρ→z∉P) :
    ∀ z∈P,z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p →
      (criticalIter d c)^[m] z∉rawRegion hd c A B H s ε ρ q := by
  let F := (criticalIter d c)^[m]
  let W := connectedComponentIn (F ⁻¹' V) p
  let R := sectorBelow hd c A B H q
  obtain ⟨_,_,hDis,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  obtain ⟨hqR,hA,hB⟩ := actual_raw_sector_boundary_closure hd hc hAB hB1 (hs.trans hsH) hlandA hlandB
  have hmid : (s+H)/2∈Ioo 0 H := ⟨by linarith,by linarith⟩
  obtain ⟨KA,_,hKAP,hKA⟩ := selected_tube_capture_from_actual_side hd hc m hs hsH hε hVo
    (fun _ hz=>hD (Or.inl (Or.inl (Or.inr hz)))) hRaw (hA _ hmid)
    (hTube A (Or.inl rfl))
  obtain ⟨KB,_,hKBP,hKB⟩ := selected_tube_capture_from_actual_side hd hc m hs hsH hε hVo
    (fun _ hz=>hD (Or.inl (Or.inr hz))) hRaw (hB _ hmid)
    (hTube B (Or.inr (mem_singleton B)))
  have hDisk' := hDisk (selected_actual_roots_in_side hd c m hVo hRaw hqR)
  intro z hzP hzW hzD
  rcases hzD with ((hzR|hzA)|hzB)|hzBall
  · exact Set.disjoint_left.mp hDis (hPU hzP) (hRaw ⟨hzW,hzR⟩)
  · exact hKAP (hKA ⟨hzW,hzA⟩) hzP
  · exact hKBP (hKB ⟨hzW,hzB⟩) hzP
  · exact hDisk' z hzW hzBall hzP

/-- Exact compact final raw capture after the true connected raw core
has been proved to lie on the characteristic side. -/
theorem final_raw_capture_from_parts {d m : ℕ} (hd : 2≤d) (hm : 0<m)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B H s ε ρ : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hs : 0<s) (hsH : s<H) (hε : 0<ε) (hρ : 0<ρ)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hLowA : ∀ v∈Ioc 0 s,physicalStrip hd c (v,A)∈ball q ρ)
    (hLowB : ∀ v∈Ioc 0 s,physicalStrip hd c (v,B)∈ball q ρ)
    {V : Set ℂ} {p : ℂ} (hVo : IsOpen V)
    (hD : rawRegion hd c A B H s ε ρ q⊆V)
    (hRaw : connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p ∩
      (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H q)⊆
      connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
       (physicalStrip hd c (1,(A+B)/2)))
    (hTube : ∀ a∈({A,B}:Set ℝ),∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^m)),
       physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)∈
          closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
            (physicalStrip hd c (1,(A+B)/2))) →
       closedTube hd c ((a+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆
         rawRegion hd c A B H s ε ρ q)
    {CD : Set ℂ} (hCD : IsCompact CD) (hCDsub : CD⊆sectorBelow hd c A B H q∪ball q ρ)
    (hDisk : (∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
      (criticalIter d c)^[m] z=q→z∈closure (connectedComponentIn
        (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2)))) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
        (criticalIter d c)^[m] z∈ball q ρ→z∈CD) :
    ∃ C' : Set ℂ,IsClosed C' ∧ C'⊆rawRegion hd c A B H s ε ρ q ∧
     ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) p,
       (criticalIter d c)^[m] z∈rawRegion hd c A B H s ε ρ q→z∈C' := by
  let DD : ℝ := (d:ℝ)^m
  have hDD1 : 1<DD := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
  have hDD : 0<DD := zero_lt_one.trans hDD1
  have hHLt : H/DD<H := (div_lt_iff₀ hDD).mpr (by nlinarith [hs.trans hsH])
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  let CC := closure U ∩ {z : ℂ | greenPotential d c z≤H/DD}
  obtain ⟨hCC,hCCsub⟩ := actual_closed_core_capture hd hc hs hε hρ hHLt hlandA hlandB hLowA hLowB
  obtain ⟨hqR,hA,hB⟩ := actual_raw_sector_boundary_closure hd hc hAB hB1 (hs.trans hsH) hlandA hlandB
  have hmid : (s+H)/2∈Ioo 0 H := ⟨by linarith,by linarith⟩
  obtain ⟨KA,hKAcomp,hKAsub,hKA⟩ := selected_tube_capture_from_actual_side hd hc m hs hsH hε hVo
    (fun _ hz=>hD (Or.inl (Or.inl (Or.inr hz)))) hRaw (hA _ hmid)
    (hTube A (Or.inl rfl))
  obtain ⟨KB,hKBcomp,hKBsub,hKB⟩ := selected_tube_capture_from_actual_side hd hc m hs hsH hε hVo
    (fun _ hz=>hD (Or.inl (Or.inr hz))) hRaw (hB _ hmid)
    (hTube B (Or.inr (mem_singleton B)))
  have hDisk' := hDisk (selected_actual_roots_in_side hd c m hVo hRaw hqR)
  let C' := ((CC∪KA)∪KB)∪CD
  have hCcomp : IsCompact C' := ((hCC.union hKAcomp).union hKBcomp).union hCD
  have hCD' : CD⊆rawRegion hd c A B H s ε ρ q :=
    hCDsub.trans (union_subset (fun _ hz=>Or.inl (Or.inl (Or.inl hz))) (fun _ hz=>Or.inr hz))
  refine ⟨C',hCcomp.isClosed,union_subset (union_subset (union_subset hCCsub hKAsub) hKBsub) hCD',?_⟩
  intro z hzW hzD
  rcases hzD with ((hzR|hzA)|hzB)|hzBall
  · refine Or.inl (Or.inl (Or.inl ⟨subset_closure (hRaw ⟨hzW,hzR⟩),?_⟩))
    have hh : greenPotential d c ((criticalIter d c)^[m] z)<H := hzR.2
    rw [greenPotential_iterate d hd] at hh
    change greenPotential d c z≤H/DD
    exact (le_div_iff₀ hDD).mpr (by rw [mul_comm]; exact hh.le)
  · exact Or.inl (Or.inl (Or.inr (hKA ⟨hzW,hzA⟩)))
  · exact Or.inl (Or.inr (hKB ⟨hzW,hzB⟩))
  · exact Or.inr (hDisk' z hzW hzBall)

end GeneralMultibrot.ActualRawCaptureAssembly
