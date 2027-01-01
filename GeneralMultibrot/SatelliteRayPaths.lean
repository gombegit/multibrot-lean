module

public import GeneralMultibrot.SatelliteBarrierCore

@[expose] public section

/-! Actual ray paths and the wake-transfer geometry of the unbounded
satellite rectangle barrier. Some chart and ray-position estimates remain
explicit inputs. The compact-chart lift is adapted from pinned Kurik
MLC/Crossing.lean (Apache-2.0). -/

open Set Filter Topology Metric Complex
open scoped Real

namespace GeneralMultibrot.SatelliteRayPaths
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.CutTopology

lemma lift_arc {R S : Set ℂ} (hR : IsCompact R) (hSR : S ⊆ R) {g : ℂ → ℂ} (hg : ContinuousOn g R)
    (hi : InjOn g R) {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (h : ∀ r ∈ Icc a b, ∃ T ∈ S, g T = c r) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hxa : g x = c a)
    (hyb : g y = c b) : JoinedIn S x y := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have he : IsClosedEmbedding (R.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding (injOn_iff_injective.1 hi)
  choose! τ hτS hτ using h
  have hτc : ContinuousOn τ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let τ' : Icc a b → R := fun r => ⟨τ r, hSR (hτS r r.2)⟩
    have h1 : Continuous τ' := by
      rw [he.isInducing.continuous_iff]
      have : R.domRestrict g ∘ τ' = (Icc a b).domRestrict c := by ext r; exact hτ r r.2
      rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hc
    exact continuous_subtype_val.comp h1
  have hj := (((convex_Icc a b).isPathConnected ⟨a, left_mem_Icc.2 hab⟩).joinedIn a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab)).map hτc
  have ea : τ a = x := hi (hSR (hτS a (left_mem_Icc.2 hab))) (hSR hx)
    ((hτ a (left_mem_Icc.2 hab)).trans hxa.symm)
  have eb : τ b = y := hi (hSR (hτS b (right_mem_Icc.2 hab))) (hSR hy)
    ((hτ b (right_mem_Icc.2 hab)).trans hyb.symm)
  rw [ea, eb] at hj
  exact hj.mono (image_subset_iff.2 fun r hr => hτS r hr)


variable {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)
include hd

/-- The whole connected attached copy lies in the actual wake of the parent
component, using the actual landed parent ray pair and the attachment
point in the closure of its parent. No small-copy shrinking is used. -/
theorem copy_subset_actual_wake {H N : Set ℂ} {u w v a r : ℂ}
    (hu : ‖u‖=1) (hw : ‖w‖=1)
    (h1 : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v))
    (h2 : Tendsto (rayPt E w) (𝓝[>] 0) (𝓝 v))
    (hH : IsPreconnected H) (hN : IsPreconnected N)
    (hHM : H ⊆ multibrotSet d) (hNM : N ⊆ multibrotSet d)
    (ha : a ∈ H) (hr : r ∈ N ∩ closure H)
    (hvH : v ∉ H) (hvN : v ∉ N) :
    N ⊆ connectedComponentIn (closedRay E u v ∪ closedRay E w v)ᶜ a := by
  let L := closedRay E u v ∪ closedRay E w v
  have hline := actual_ray_pair_line hd E hu hw h1 h2
  have key : ∀ A : Set ℂ,A ⊆ multibrotSet d → v ∉ A → A ⊆ Lᶜ := by
    intro A hA hv c hc hL
    have h : c ∈ multibrotSet d ∩ L := ⟨hA hc,hL⟩
    rw [hline.2] at h
    exact hv (mem_singleton_iff.mp h ▸ hc)
  have hH' : IsPreconnected (insert r H) :=
    hH.subset_closure (subset_insert _ _) (insert_subset hr.2 subset_closure)
  have hHM' : insert r H ⊆ multibrotSet d := insert_subset (hNM hr.1) hHM
  have hvH' : v ∉ insert r H := by
    rintro (h|h)
    · exact hvN (h ▸ hr.1)
    · exact hvH h
  have hrWake : r ∈ connectedComponentIn Lᶜ a :=
    hH'.subset_connectedComponentIn (mem_insert_of_mem _ ha) (key _ hHM' hvH') (mem_insert _ _)
  rw [connectedComponentIn_eq hrWake]
  exact hN.subset_connectedComponentIn hr.1 (key N hNM hvN)

omit hd in
/-- A connected physical continuation outside the actual parent cut cannot
enter the attached copy if one of its points is outside the parent wake. -/
theorem connected_continuation_avoids_copy {L N A : Set ℂ} {a b : ℂ}
    (hN : N ⊆ connectedComponentIn Lᶜ a)
    (hA : IsPreconnected A) (hAL : A ⊆ Lᶜ)
    (hb : b ∈ A) (hbout : b ∉ connectedComponentIn Lᶜ a) :
    Disjoint A N := by
  rw [Set.disjoint_left]
  intro c hc hcN
  have hcW := hN hcN
  apply hbout
  rw [connectedComponentIn_eq hcW]
  exact hA.subset_connectedComponentIn hc hAL hb

/-- The genuine ray at a fixed phase can be lifted through an injective
compact parameter-chart region whenever every potential point has a
preimage there. Its entire lifted path avoids the actual Multibrot set. -/
theorem lift_actual_ray_segment {R S : Set ℂ} (hR : IsCompact R) (hSR : S ⊆ R)
    {χ : ℂ → ℂ} (hχ : ContinuousOn χ R) (hi : InjOn χ R)
    {u : ℂ} (hu : ‖u‖=1) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (h : ∀ t∈Icc a b, ∃ z∈S, χ z=rayPt E u t)
    {x y : ℂ} (hx : x∈S) (hy : y∈S)
    (hxa : χ x=rayPt E u a) (hyb : χ y=rayPt E u b) :
    JoinedIn (S ∩ χ ⁻¹' (multibrotSet d)ᶜ) x y := by
  have hcurve := (continuousOn_rayPt hd E hu).mono (show Icc a b ⊆ Ioi 0 from
    fun t ht => ha.trans_le ht.1)
  refine lift_arc hR (inter_subset_left.trans hSR) hχ hi hab hcurve (fun t ht => ?_) ?_ ?_ hxa hyb
  · obtain ⟨z,hz,he⟩ := h t ht
    refine ⟨z,⟨hz,?_⟩,he⟩
    rw [mem_preimage,he]
    exact rayPt_not_mem hd E hu (ha.trans_le ht.1)
  · refine ⟨hx,?_⟩
    rw [mem_preimage,hxa]
    exact rayPt_not_mem hd E hu ha
  · refine ⟨hy,?_⟩
    rw [mem_preimage,hyb]
    exact rayPt_not_mem hd E hu (ha.trans_le hab)

/-- The angle variable on one actual Green equipotential. -/
noncomputable def angularPt (t θ : ℝ) : ℂ :=
  rayPt E (Complex.exp (2*π*Complex.I*θ)) t

omit hd in theorem norm_angle_phase (θ : ℝ) : ‖Complex.exp (2*π*Complex.I*θ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem continuous_angularPt {t : ℝ} (ht : 0<t) : Continuous (angularPt E t) := by
  unfold angularPt rayPt
  have h : Continuous (fun θ : ℝ => ((Real.exp ((d:ℝ)*t)):ℂ)*Complex.exp (2*π*Complex.I*θ)) := by fun_prop
  rw [← continuousOn_univ]
  exact E.chart.symm.continuousOn.comp h.continuousOn (fun θ _ => rayPt_target hd E (norm_angle_phase θ) ht)

theorem lift_actual_equipotential_arc {R S : Set ℂ} (hR : IsCompact R) (hSR : S ⊆ R)
    {χ : ℂ → ℂ} (hχ : ContinuousOn χ R) (hi : InjOn χ R)
    {t : ℝ} (ht : 0<t) {a b : ℝ} (hab : a≤b)
    (h : ∀ θ∈Icc a b, ∃ z∈S, χ z=angularPt E t θ)
    {x y : ℂ} (hx : x∈S) (hy : y∈S)
    (hxa : χ x=angularPt E t a) (hyb : χ y=angularPt E t b) :
    JoinedIn (S ∩ χ ⁻¹' (multibrotSet d)ᶜ) x y := by
  refine lift_arc hR (inter_subset_left.trans hSR) hχ hi hab (continuous_angularPt hd E ht).continuousOn
    (fun θ hθ => ?_) ?_ ?_ hxa hyb
  · obtain ⟨z,hz,he⟩ := h θ hθ
    refine ⟨z,⟨hz,?_⟩,he⟩
    rw [mem_preimage,he]
    exact rayPt_not_mem hd E (norm_angle_phase θ) ht
  · refine ⟨hx,?_⟩
    rw [mem_preimage,hxa]
    exact rayPt_not_mem hd E (norm_angle_phase a) ht
  · refine ⟨hy,?_⟩
    rw [mem_preimage,hyb]
    exact rayPt_not_mem hd E (norm_angle_phase b) ht

end GeneralMultibrot.SatelliteRayPaths
