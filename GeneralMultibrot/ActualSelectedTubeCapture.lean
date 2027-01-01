/-
Actual geometric capture of each selected finite strip: earlier side
strips avoid a compact reference path on the characteristic side;
final side strips lie strictly in the raw target, using the real
shared-boundary ray disk and exact d^n contraction of width and height.
-/
module
public import GeneralMultibrot.ActualTubeNeighborhoodCapture
public import GeneralMultibrot.ActualRawSectorTarget
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualTubeNeighborhoodCapture
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualSelectedTubeCapture
set_option maxHeartbeats 1000000

/-- The full earlier selected closed tube stays outside the actual
compact reference path, for all sufficiently small angular widths. -/
theorem earlier_selected_tube_eventual {d m : ℕ} (hd : 2≤d) (hm : 0<m)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B a H s : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hs : 0<s) (hsH : s<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    {P : Set ℂ} (hP : IsCompact P)
    (hPU : P⊆connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) (j : ℤ) :
    let W := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2))
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)∈closure W →
      closedTube hd c ((a+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆Pᶜ := by
  dsimp only
  let D : ℝ := (d:ℝ)^m
  let b := (a+(j:ℝ))/D
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(B+A+1)/2))
  have hD1 : 1<D := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
  have hD : 0<D := zero_lt_one.trans hD1
  have hmid : 0<(s+H)/(2*D) := div_pos (add_pos hs (hs.trans hsH)) (by positivity)
  by_cases hmW : physicalStrip hd c ((s+H)/(2*D),b)∈closure W
  · have hclass := (actual_selected_angle_side_or_boundary hd hc hAB hB1 hmid hlandA hlandB).2 hmW
    obtain ⟨_,_,hDis,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
    have hSegment : ∀ v∈Icc (s/D) (H/D),physicalStrip hd c (v,b)∈Pᶜ := by
      intro v hv hzP
      have hv0 : 0<v := (div_pos hs hD).trans_le hv.1
      have hzU : physicalStrip hd c (v,b)∈U := hPU hzP
      rcases hclass with hW|⟨l,hA|hB⟩
      · exact Set.disjoint_left.mp hDis hzU (hW v hv0)
      · exact connectedComponentIn_subset _ _ hzU (Or.inl ((mem_completedRay_iff_angle hd hc hv0 hlandA).mpr ⟨l,hA⟩))
      · exact connectedComponentIn_subset _ _ hzU (Or.inr ((mem_completedRay_iff_angle hd hc hv0 hlandB).mpr ⟨l,hB⟩))
    obtain ⟨η,hη,hηsub⟩ := exists_closed_tube_in_open hd hc (div_pos hs hD) hP.isClosed.isOpen_compl hSegment
    filter_upwards [Ioo_mem_nhdsGT (show 0<η from hη)] with ε hε _
    have hεδ : ε/D≤η := (div_le_iff₀ hD).mpr (by nlinarith [hε.2, mul_pos hη (sub_pos.mpr hD1)])
    exact hηsub _ hεδ
  · exact Eventually.of_forall (fun _ h=> (hmW h).elim)

/-- The final selected closed tube lies in the actual raw target.
Interior-ray classes are captured in the open truncated sector itself;
boundary classes use both low disk and strict d^m-shrunk positive tube. -/
theorem final_selected_tube_eventual {d m : ℕ} (hd : 2≤d) (hm : 0<m)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B a H s ρ : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hs : 0<s) (hsH : s<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hLowA : ∀ v∈Ioc 0 s,physicalStrip hd c (v,A)∈ball q ρ)
    (hLowB : ∀ v∈Ioc 0 s,physicalStrip hd c (v,B)∈ball q ρ) (j : ℤ) :
    let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      physicalStrip hd c ((s+H)/(2*(d:ℝ)^m),(a+j)/(d:ℝ)^m)∈closure U →
      closedTube hd c ((a+j)/(d:ℝ)^m) (s/(d:ℝ)^m) (H/(d:ℝ)^m) (ε/(d:ℝ)^m)⊆
        rawRegion hd c A B H s ε ρ q := by
  dsimp only
  let D : ℝ := (d:ℝ)^m
  let b := (a+(j:ℝ))/D
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  have hD1 : 1<D := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
  have hD : 0<D := zero_lt_one.trans hD1
  have hmid : 0<(s+H)/(2*D) := div_pos (add_pos hs (hs.trans hsH)) (by positivity)
  have hheight : H/D<H := (div_lt_iff₀ hD).mpr (by nlinarith [hs.trans hsH])
  by_cases hmU : physicalStrip hd c ((s+H)/(2*D),b)∈closure U
  · have hclass := (actual_selected_angle_side_or_boundary hd hc hAB hB1 hmid hlandA hlandB).1 hmU
    rcases hclass with hInt|⟨l,hA|hB⟩
    · obtain ⟨hUo,_,_,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
      have hG : Continuous (fun z : ℂ=>greenPotential d c z) :=
        (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
      have hR : IsOpen (sectorBelow hd c A B H q) :=
        hUo.inter (isOpen_lt hG continuous_const)
      have hSeg : ∀ v∈Icc (s/D) (H/D),physicalStrip hd c (v,b)∈sectorBelow hd c A B H q := by
        intro v hv
        have hv0 : 0<v := (div_pos hs hD).trans_le hv.1
        refine ⟨hInt v hv0,?_⟩
        change greenPotential d c (physicalStrip hd c (v,b))<H
        rw [physicalStrip_green hd hc hv0]
        exact hv.2.trans_lt hheight
      obtain ⟨η,hη,hηsub⟩ := exists_closed_tube_in_open hd hc (div_pos hs hD) hR hSeg
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε _
      have hεδ : ε/D≤η := (div_le_iff₀ hD).mpr (by nlinarith [hε.2, mul_pos hη (sub_pos.mpr hD1)])
      exact (hηsub _ hεδ).trans (fun _ hz=>Or.inl (Or.inl (Or.inl hz)))
    · have hSeg : ∀ v∈Icc (s/D) s,physicalStrip hd c (v,A)∈ball q ρ :=
        fun v hv=>hLowA v ⟨(div_pos hs hD).trans_le hv.1,hv.2⟩
      obtain ⟨η,hη,hηsub⟩ := exists_closed_tube_in_open hd hc (div_pos hs hD) isOpen_ball hSeg
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε _
      have hεδ : ε/D≤η := (div_le_iff₀ hD).mpr (by nlinarith [hε.2, mul_pos hη (sub_pos.mpr hD1)])
      have hLow := hηsub _ hεδ
      change closedTube hd c b (s/D) (H/D) (ε/D)⊆_
      rw [hA,closedTube_turn]
      exact (closed_shared_tube_captured hd c hm hs hsH hε.1 hLow).trans
        (union_subset (fun _ hz=>Or.inr hz) (fun _ hz=>Or.inl (Or.inl (Or.inr hz))))
    · have hSeg : ∀ v∈Icc (s/D) s,physicalStrip hd c (v,B)∈ball q ρ :=
        fun v hv=>hLowB v ⟨(div_pos hs hD).trans_le hv.1,hv.2⟩
      obtain ⟨η,hη,hηsub⟩ := exists_closed_tube_in_open hd hc (div_pos hs hD) isOpen_ball hSeg
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε _
      have hεδ : ε/D≤η := (div_le_iff₀ hD).mpr (by nlinarith [hε.2, mul_pos hη (sub_pos.mpr hD1)])
      have hLow := hηsub _ hεδ
      change closedTube hd c b (s/D) (H/D) (ε/D)⊆_
      rw [hB,closedTube_turn]
      exact (closed_shared_tube_captured hd c hm hs hsH hε.1 hLow).trans
        (union_subset (fun _ hz=>Or.inr hz) (fun _ hz=>Or.inl (Or.inr hz)))
  · exact Eventually.of_forall (fun _ h=>(hmU h).elim)

end GeneralMultibrot.ActualSelectedTubeCapture
