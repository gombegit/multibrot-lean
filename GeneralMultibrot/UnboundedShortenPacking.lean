/- Degree-neutral area/displacement, finite covering packing, and
bounded overlap for lifted paths, adapted from Kaarel Kurik
MLC/Shorten.lean (Apache-2.0), pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.UnboundedPuncturedHalfplaneArea
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real UpperHalfPlane ComplexConjugate ENNReal MatrixGroups
namespace GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.ElementarySchottkyConsequences
variable [D:DynamicsDegree]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
/-- A function on `ℍ` in the disk chart centred at `a`. -/
noncomputable def dk (g : ℍ → ℂ) (a : ℍ) (u : ℂ) : ℂ := g (UpperHalfPlane.ofComplex (cay a u))

lemma dk_diff {g : ℍ → ℂ} (hg : Hol g) (a : ℍ) : DifferentiableOn ℂ (dk g a) (ball 0 1) := fun u hu => by
  have hu' : ‖u‖ < 1 := by simpa using hu
  exact ((hg ⟨cay a u, cay_im a hu'⟩).comp u (diff_cay a hu')).differentiableWithinAt

lemma dk_ycay (g : ℍ → ℂ) (a z : ℍ) : dk g a (ycay a z) = g z := by
  rw [dk, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma dk_zero (g : ℍ → ℂ) (a : ℍ) : dk g a 0 = g a := by rw [← ycay_self a, dk_ycay]

lemma ycay_cay (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ycay a ⟨cay a u, cay_im a hu⟩ = u := by
  have h1 := one_sub_ne hu
  have h2 := conj_sub_ne ⟨cay a u, cay_im a hu⟩ a
  have h3 : (a : ℂ) - conj (a : ℂ) ≠ 0 := conj_sub_ne a a
  rw [ycay, div_eq_iff h2]
  change cay a u - a = u * (cay a u - conj (a : ℂ))
  rw [cay]; field_simp; ring

lemma exists_chart (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ∃ z : ℍ, ycay a z = u := ⟨_, ycay_cay a hu⟩

lemma ycay_inj (a : ℍ) {z w : ℍ} (h : ycay a z = ycay a w) : z = w :=
  UpperHalfPlane.ext (by rw [← cay_ycay a z, h, cay_ycay])

lemma tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (tanh_lt h).le

lemma tanh_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by simpa using tanh_lt h

lemma dist_lt_iff_ycay (a z : ℍ) (R : ℝ) : dist z a < R ↔ ‖ycay a z‖ < Real.tanh (R / 2) := by
  rw [norm_ycay]
  constructor
  · intro h; exact tanh_lt (by linarith)
  · intro h; by_contra hc; exact absurd h (not_lt.2 (tanh_mono (by linarith [not_lt.1 hc])))

lemma tanh_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
  have h1 : ∀ y ∈ Icc (0 : ℝ) x, Real.sinh y ≤ y * Real.cosh y := by
    have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun y hy => ?_
      rw [interior_Icc] at hy
      have : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
        ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      rw [this.deriv]
      have := mul_nonneg hy.1.le (Real.sinh_nonneg_iff.2 hy.1.le)
      linarith
    intro y hy
    have := hm (left_mem_Icc.2 hx) hy hy.1
    simp at this; linarith
  exact h1 x (right_mem_Icc.2 hx)

/-- **Schottky's theorem** for functions on `ℍ` that omit `0, 1` on a ball. -/
lemma schottkyH (hS : Schottky) (K : ℝ) {r R : ℝ} (hrR : r < R) : ∃ S : ℝ, ∀ (g : ℍ → ℂ), Hol g → ∀ x y : ℍ,
    (∀ z, dist z x < R → g z ≠ 0 ∧ g z ≠ 1) → dist y x ≤ r → ‖g x‖ ≤ K → ‖g y‖ ≤ S := by
  set ρ := Real.tanh (R / 2) - Real.tanh (r / 2) with hρ
  have hρ0 : 0 < ρ := sub_pos.2 (tanh_lt (by linarith))
  obtain ⟨S, hS'⟩ := hS.along K ρ 1 hρ0
  refine ⟨S, fun g hg x y ho hxy hx => ?_⟩
  have hy : ‖ycay x y‖ ≤ Real.tanh (r / 2) := by rw [norm_ycay]; exact tanh_mono (by linarith)
  have := hS' (dk g x) 0 (ycay x y) (by rw [sub_zero]; exact (norm_ycay_lt _ _).le) (fun w hw => ?_)
    (by rwa [dk_zero])
  · rwa [dk_ycay] at this
  have hw' : ‖w‖ ≤ Real.tanh (r / 2) := by
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    simp only [sub_zero, zero_add]
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have hz : ∀ z ∈ ball w ρ, ‖z‖ < Real.tanh (R / 2) := fun z hz => by
    have h1 := norm_sub_norm_le z w
    have h2 := mem_ball_iff_norm.1 hz
    linarith
  refine ⟨(dk_diff hg x).mono fun z h => ?_, fun z h => ?_⟩
  · rw [mem_ball_zero_iff]; exact (hz z h).trans (Real.tanh_lt_one _)
  · obtain ⟨v, rfl⟩ := exists_chart x ((hz z h).trans (Real.tanh_lt_one _))
    rw [dk_ycay]
    exact ho v ((dist_lt_iff_ycay _ _ _).2 (hz _ h))

/-! ## Variation of paths -/

lemma var_le_of_lip {c : unitInterval → ℍ} {K : ℝ} (h : ∀ a b : unitInterval, dist (c a) (c b) ≤ K * |(a : ℝ) - b|) :
    eVariationOn c univ ≤ ENNReal.ofReal K := by
  have hK : 0 ≤ K := by have := dist_nonneg.trans (h 1 0); simpa using this
  have h1 : LipschitzOnWith ⟨K, hK⟩ c univ := (LipschitzWith.of_dist_le_mul fun a b => h a b).lipschitzOnWith
  refine (h1.comp_eVariationOn_le (g := id) (mapsTo_univ _ _)).trans ?_
  have h3 : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := by
    have h4 : eVariationOn (id : unitInterval → unitInterval) univ = eVariationOn (Subtype.val : unitInterval → ℝ) univ := rfl
    have h5 := MonotoneOn.eVariationOn_eq (f := (Subtype.val : unitInterval → ℝ)) (s := univ)
      ((Subtype.mono_coe _).monotoneOn _) (mem_univ 0) (mem_univ 1)
    rw [h4, ← (show univ ∩ Icc (0 : unitInterval) 1 = univ from by
      ext x; simp only [univ_inter, mem_Icc, mem_univ, iff_true]; exact ⟨x.2.1, x.2.2⟩), h5]
    simp
  have h6 : ENNReal.ofNNReal ⟨K, hK⟩ = ENNReal.ofReal K := (ENNReal.ofReal_eq_coe_nnreal hK).symm
  rw [h6]
  calc _ ≤ ENNReal.ofReal K * 1 := by gcongr
    _ = _ := mul_one _

lemma var_map {F : ℍ → ℍ} (hF : ∀ z w, dist (F z) (F w) ≤ dist z w) (c : unitInterval → ℍ) :
    eVariationOn (F ∘ c) univ ≤ eVariationOn c univ := by
  have := (LipschitzWith.of_dist_le_mul (K := 1) (f := F) (by simpa using hF)).lipschitzOnWith (s := univ)
    |>.comp_eVariationOn_le (g := c) (mapsTo_univ _ univ)
  simpa using this

lemma dist_le_var (c : unitInterval → ℍ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : eVariationOn c univ ≤ ENNReal.ofReal ℓ) (s t : unitInterval) :
    dist (c s) (c t) ≤ ℓ := by
  have h1 := (eVariationOn.edist_le c (mem_univ s) (mem_univ t)).trans h
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h1

/-- The sum of the distances along a monotone sequence of times. -/
lemma sum_dist_le (c : unitInterval → ℍ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : eVariationOn c univ ≤ ENNReal.ofReal ℓ) {u : ℕ → unitInterval}
    (hu : Monotone u) (n : ℕ) : ∑ i ∈ Finset.range n, dist (c (u (i + 1))) (c (u i)) ≤ ℓ := by
  have h1 := (eVariationOn.sum_le (f := c) (n := n) hu (fun i => mem_univ (u i))).trans h
  simp only [edist_dist] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h1


lemma volume_disk {w : ℂ} {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hw : ∀ z ∈ ball w r, 0 < z.im ∧ z.im ≤ 2 * y) :
    ENNReal.ofReal (π * r ^ 2 / (4 * y ^ 2)) ≤ volume {z : ℍ | (z : ℂ) ∈ ball w r} := by
  have himg : UpperHalfPlane.coe '' {z : ℍ | (z : ℂ) ∈ ball w r} = ball w r := by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hz; exact ⟨⟨z, (hw z hz).1⟩, hz, rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral, himg]
  calc ENNReal.ofReal (π * r ^ 2 / (4 * y ^ 2)) = ∫⁻ _ in ball w r, ENNReal.ofReal (1 / (4 * y ^ 2)) := by
        rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hr.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp; field_simp
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
      obtain ⟨h1, h2⟩ := hw z hz
      have h3 : ((1 / ‖z.im‖₊ : NNReal) : ℝ) = 1 / z.im := by simp [abs_of_pos h1]
      have h4 : ENNReal.ofReal (1 / (4 * y ^ 2)) ≤ ENNReal.ofReal ((1 / z.im) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_pow, one_pow]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      refine h4.trans (le_of_eq ?_)
      rw [← h3, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
      norm_cast

/-- **Area and displacement.** If a holomorphic map moves a point at distance `1/4` from `z₀` to distance `δ` from `F z₀`, then
the image of the ball of radius `1/2` about `z₀` has area at least `c δ²`: otherwise it misses two points at a small
scale, and Schottky's theorem bounds `δ`. This replaces (9.3) of the paper. -/
theorem area_lower (hS : Schottky) : ∃ c : ℝ, 0 < c ∧ ∀ (F : ℍ → ℍ), Hol (up F) → ∀ z₀ v : ℍ, dist v z₀ ≤ 1 / 4 →
    ENNReal.ofReal (c * dist (F v) (F z₀) ^ 2) ≤ volume (F '' ball z₀ (1 / 2)) := by
  obtain ⟨S₀, hS₀⟩ := schottkyH hS 1 (r := 1 / 4) (R := 1 / 2) (by norm_num)
  obtain ⟨S, hS1, hS0⟩ : ∃ S, S₀ ≤ S ∧ 0 ≤ S := ⟨max S₀ 0, le_max_left _ _, le_max_right _ _⟩
  refine ⟨π / (64 * (5 * S + 3) ^ 2), by positivity, fun F hF z₀ v hv => ?_⟩
  by_contra! hlt
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (F v) (F z₀) := ⟨_, rfl⟩
  rw [← hδ] at hlt
  have hδ1 : δ ≤ 1 / 4 := hδ ▸ (schwarz_pick hF v z₀).trans hv
  have hδ0 : 0 < δ := by
    rcases (hδ ▸ dist_nonneg : 0 ≤ δ).eq_or_lt with h | h
    · rw [← h] at hlt; simp at hlt
    · exact h
  obtain ⟨y, hy⟩ : ∃ y, y = (F z₀).im := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ (F z₀).im_pos
  obtain ⟨s, hs⟩ : ∃ s, s = δ / (5 * S + 3) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have hsy : 0 < s * y := mul_pos hs0 hy0
  have hsy1 : s * y ≤ y := by nlinarith
  -- omitted points
  have homit : ∀ σ : ℝ, ∃ a ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4), ∀ z ∈ ball z₀ (1 / 2), (F z : ℂ) ≠ a := by
    intro σ
    by_contra! hc
    have him : ∀ z ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4), 0 < z.im ∧ z.im ≤ 2 * y := fun z hz => by
      have h1 := (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_im, add_im, ofReal_im, add_zero, UpperHalfPlane.coe_im, ← hy, abs_lt] at h1
      constructor <;> linarith
    have h1 := volume_disk (by positivity) hy0 him
    have h2 : {z : ℍ | (z : ℂ) ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4)} ⊆ F '' ball z₀ (1 / 2) := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hc z hz
      exact ⟨w, hw, UpperHalfPlane.ext hwz⟩
    refine absurd (h1.trans (measure_mono h2)) (not_le.2 (hlt.trans_le (le_of_eq ?_)))
    congr 1; rw [hs]; field_simp; ring
  obtain ⟨a, ha, hao⟩ := homit 1
  obtain ⟨b, hb, hbo⟩ := homit (-1)
  have ha' : ‖(F z₀ : ℂ) - a‖ ≤ 5 / 4 * (s * y) := by
    have e : (F z₀ : ℂ) - a = -(a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ))) - (1 * (s * y) : ℝ) := by push_cast; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [mem_ball_iff_norm.1 ha]
  have hab : b - a = (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) - (a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ))) - (2 * (s * y) : ℝ) := by
    push_cast; ring
  have hab1 : 3 / 2 * (s * y) ≤ ‖b - a‖ := by
    have h1 := norm_sub_norm_le ((2 * (s * y) : ℝ) : ℂ) ((b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) - (a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ))))
    rw [norm_sub_rev ((2 * (s * y) : ℝ) : ℂ), ← hab, norm_real, Real.norm_of_nonneg (by linarith)] at h1
    have h2 := norm_sub_le (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) (a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ)))
    linarith [mem_ball_iff_norm.1 ha, mem_ball_iff_norm.1 hb]
  have hab2 : ‖b - a‖ ≤ 5 / 2 * (s * y) := by
    rw [hab]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_sub_le (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) (a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ)))
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [mem_ball_iff_norm.1 ha, mem_ball_iff_norm.1 hb]
  have hab0 : 0 < ‖b - a‖ := by linarith
  have hne : b - a ≠ 0 := norm_pos_iff.1 hab0
  have h1 := hS₀ (fun z => ((F z : ℂ) - a) / (b - a)) (hF.post (g := fun w => (w - a) / (b - a)) fun z => by fun_prop) z₀ v
    (fun z hz => ⟨div_ne_zero (sub_ne_zero.2 (hao z hz)) hne, fun h => hbo z hz (by
      rw [div_eq_one_iff_eq hne] at h; linear_combination h)⟩) hv (by
      rw [norm_div, div_le_one hab0]; linarith)
  rw [norm_div, div_le_iff₀ hab0] at h1
  have h2 : ‖(F v : ℂ) - F z₀‖ ≤ (5 / 2 * S + 5 / 4) * (s * y) := by
    have e : (F v : ℂ) - F z₀ = (F v - a) - (F z₀ - a) := by ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    have h3 : S₀ * ‖b - a‖ ≤ S * (5 / 2 * (s * y)) := (mul_le_mul_of_nonneg_right hS1 hab0.le).trans (mul_le_mul_of_nonneg_left hab2 hS0)
    linarith
  have h3 := UpperHalfPlane.le_dist_coe (F v) (F z₀)
  rw [dist_eq_norm, ← hδ, ← hy] at h3
  have h4 : δ / 2 ≤ 1 - Real.exp (-δ) := by
    have h5 := Real.abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_pos hδ0]; linarith)
    have := (abs_le.1 h5).2
    nlinarith
  have h5 : y * (δ / 2) ≤ y * ((5 / 2 * S + 5 / 4) * s) := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 hy0.le
      _ ≤ _ := h3.trans h2
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_left h5 hy0
  have h7 : s * (5 * S + 3) = δ := by rw [hs]; field_simp
  nlinarith

/-- holomorphic maps with nonvanishing derivative are open -/
lemma isOpenMap_of_dh_ne {F : ℍ → ℍ} (hF : Hol (up F)) (h : ∀ z, dh (up F) z ≠ 0) : IsOpenMap F := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : AnalyticAt ℂ (up F ∘ UpperHalfPlane.ofComplex) z :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hF ⟨z, hz⟩).differentiableWithinAt) hU) _ z.im_pos
  have h2 : HasStrictDerivAt (up F ∘ UpperHalfPlane.ofComplex) (dh (up F) z) z := h1.hasStrictDerivAt
  have h3 := h2.map_nhds_eq (h z)
  have h4 : (up F ∘ UpperHalfPlane.ofComplex) z = (F z : ℂ) := by simp
  rw [h4] at h3
  have h5 := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
  have h6 := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq (F z)
  rw [← h5, Filter.map_map] at h3
  have h7 : (up F ∘ UpperHalfPlane.ofComplex) ∘ UpperHalfPlane.coe = UpperHalfPlane.coe ∘ F := by funext w; simp
  rw [h7, ← Filter.map_map, ← h6] at h3
  exact (Filter.map_injective UpperHalfPlane.isOpenEmbedding_coe.injective h3).ge

/-- **Packing.** At most `M` points in a ball of radius `1/2` have mutual distances at least `1/4`. -/
lemma packing : ∃ M : ℕ, ∀ {ι : Type} (S : Finset ι) (P : ι → ℍ) (x : ℍ), (∀ i ∈ S, dist (P i) x ≤ 1 / 2) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / 4 ≤ dist (P i) (P j)) → S.card ≤ M := by
  classical
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall UpperHalfPlane.I (1 / 2)).elim_nhds_subcover (fun z => ball z (1 / 8))
    fun z _ => ball_mem_nhds z (by norm_num)
  refine ⟨t.card, fun S P x h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) x UpperHalfPlane.I
  have h3 : ∀ i ∈ S, ∃ z ∈ t, dist (g • P i) z < 1 / 8 := fun i hi => by
    have : g • P i ∈ closedBall UpperHalfPlane.I (1 / 2) := by rw [mem_closedBall, ← hg, dist_smul]; exact h1 i hi
    have := ht this
    simp only [mem_iUnion, mem_ball] at this
    obtain ⟨z, hz, h⟩ := this; exact ⟨z, hz, h⟩
  choose! φ hφ1 hφ2 using h3
  refine Finset.card_le_card_of_injOn φ hφ1 fun i hi j hj hij => ?_
  by_contra hne
  have h4 := h2 i hi j hj hne
  have h5 := hφ2 i hi; have h6 := hφ2 j hj
  rw [← dist_smul g] at h4
  rw [← hij] at h6
  linarith [dist_triangle_right (g • P i) (g • P j) (φ i)]

/-- finite families with bounded multiplicity -/
lemma sum_volume_le {ι : Type} (S : Finset ι) (A : ι → Set ℍ) (hA : ∀ i ∈ S, MeasurableSet (A i)) (M : ℕ)
    (hM : ∀ x, ∀ T ⊆ S, (∀ i ∈ T, x ∈ A i) → T.card ≤ M) : ∑ i ∈ S, volume (A i) ≤ M * volume (⋃ i ∈ S, A i) := by
  classical
  have h1 : ∑ i ∈ S, volume (A i) = ∫⁻ x, ∑ i ∈ S, (A i).indicator 1 x := by
    rw [lintegral_finsetSum' _ fun i hi => (measurable_one.indicator (hA i hi)).aemeasurable]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hA i hi)).symm
  have hU : MeasurableSet (⋃ i ∈ S, A i) := S.measurableSet_biUnion hA
  rw [h1, ← lintegral_indicator_one hU, ← lintegral_const_mul _ (measurable_one.indicator hU)]
  refine lintegral_mono fun x => ?_
  have h2 : ∑ i ∈ S, (A i).indicator (1 : ℍ → ℝ≥0∞) x = (S.filter fun i => x ∈ A i).card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]
  simp only
  rw [h2]
  by_cases hx : x ∈ ⋃ i ∈ S, A i
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    exact_mod_cast hM x _ (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2
  · rw [indicator_of_notMem hx, mul_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hxi; exact hx (mem_biUnion hi hxi)

/-- a connected set covered by finitely many balls -/
lemma dist_le_sum_radii {A : Set ℍ} (hA : IsPreconnected A) {ι : Type} (S : Finset ι) (P : ι → ℍ) (R : ι → ℝ) (hR : ∀ i ∈ S, 0 ≤ R i)
    (h : ∀ x ∈ A, ∃ i ∈ S, dist x (P i) ≤ R i) {x y : ℍ} (hx : x ∈ A) (hy : y ∈ A) : dist x y ≤ ∑ i ∈ S, 2 * R i := by
  have h1 : Icc 0 (dist x y) ⊆ (fun z => dist x z) '' A := by
    have := (hA.image (fun z => dist x z) (by fun_prop)).ordConnected.out ⟨x, hx, dist_self x⟩ ⟨y, hy, rfl⟩
    exact this
  have h2 : (fun z => dist x z) '' A ⊆ ⋃ i ∈ S, Icc (dist x (P i) - R i) (dist x (P i) + R i) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi, h3⟩ := h z hz
    refine mem_biUnion hi ⟨?_, ?_⟩
    · have := dist_triangle x z (P i); simp only; linarith
    · have := dist_triangle_right x z (P i); simp only; linarith
  have h3 := (measure_mono (h1.trans h2)).trans (measure_biUnion_finset_le (μ := volume) S _)
  rw [Real.volume_Icc, sub_zero] at h3
  have h4 : ∀ i, volume (Icc (dist x (P i) - R i) (dist x (P i) + R i)) = ENNReal.ofReal (2 * R i) := fun i => by
    rw [Real.volume_Icc]; congr 1; ring
  simp only [h4] at h3
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => by have := hR i hi; positivity] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i hi => by have := hR i hi; positivity)).1 h3

/-- `i₀, …, i_{m}` in increasing order: a set of times on a path of length at most `ℓ`, whose points have mutual distances at
least `r`, has at most `1 + ℓ / r` elements. -/
lemma card_times (c : unitInterval → ℍ) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r) (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ)
    (S : Finset unitInterval) (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist (c s) (c t)) : (S.card : ℝ) ≤ 1 + ℓ / r := by
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]; have : 0 ≤ ℓ / r := by positivity
    push_cast; linarith
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  set e := S.orderEmbOfFin hm
  set u : ℕ → unitInterval := fun j => e ⟨min j m, by omega⟩
  have hu : Monotone u := fun i j hij => e.monotone (by simp only [Fin.mk_le_mk]; omega)
  have h1 := sum_dist_le c hℓ hv hu m
  have h2 : ∑ _i ∈ Finset.range m, r ≤ ∑ i ∈ Finset.range m, dist (c (u (i + 1))) (c (u i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine hS _ (S.orderEmbOfFin_mem hm _) _ (S.orderEmbOfFin_mem hm _) fun h => ?_
    have := e.injective h
    simp only [Fin.mk.injEq] at this; omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [hm]; push_cast
  have : (m : ℝ) ≤ ℓ / r := by rw [le_div_iff₀ hr]; linarith
  linarith

/-- **The area of one lifted neighborhood** (Section 9.2, "Counting area"). `c` is a path in `ℍ` of length at most `2K`, `J` the
lift of the inclusion `X_a ⊂ X`, `q = π ∘ J` the covering of `X_a`. The part of the lifted path within `Λ - 1` of its end
has a neighborhood `U`, inside the ball of radius `Λ` and inside `J` of the unit neighborhood of `c`, whose area is
at least `(Λ - 1)² / (C K)`. -/
theorem one_index (hS : Schottky) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℍ → ℍ) (q : ℍ → ℂ) (c : unitInterval → ℍ) (K Λ : ℝ),
    Hol (up J) → (∀ z, dh (up J) z ≠ 0) → Continuous c → 1 ≤ K → eVariationOn c univ ≤ ENNReal.ofReal (2 * K) →
    (∀ z z', J z = J z' → q z = q z') →
    (∀ z z', q z = q z' → ∃ g : ℍ → ℍ, g z = z' ∧ (∀ w, q (g w) = q w) ∧ ∀ v w, dist (g v) (g w) = dist v w) →
    (∀ z z', (∃ t, dist z (c t) < 1) → (∃ t, dist z' (c t) < 1) → q z = q z' → J z = J z') →
    1 ≤ Λ → Λ ≤ dist (J (c 0)) (J (c 1)) →
    ∃ U : Set ℍ, MeasurableSet U ∧ U ⊆ ball (J (c 1)) Λ ∧ (∀ x ∈ U, ∃ z, J z = x ∧ ∃ t, dist z (c t) < 1) ∧
      ENNReal.ofReal ((Λ - 1) ^ 2) ≤ ENNReal.ofReal (C * K) * volume U := by
  classical
  obtain ⟨c₀, hc₀, harea⟩ := area_lower hS
  obtain ⟨M, hM⟩ := packing
  refine ⟨36 * (M + 1) / c₀, by positivity, fun J q c K Λ hJ hJ' hc hK hv hJq hdeck hinj hΛ hdist => ?_⟩
  have hK0 : 0 ≤ 2 * K := by linarith
  have hJlip : ∀ z w, dist (J z) (J w) ≤ dist z w := fun z w => schwarz_pick hJ z w
  set u := J (c 1) with hu
  -- the terminal subarc
  obtain ⟨t₀, ht₀, ht₁⟩ : ∃ t₀ : unitInterval, Λ - 1 ≤ dist (J (c t₀)) u ∧ ∀ t, t₀ ≤ t → dist (J (c t)) u ≤ Λ - 1 := by
    have hcont : Continuous fun t => dist (J (c t)) u := ((hJ.upc.comp hc).dist continuous_const)
    obtain ⟨t₀, ht₀, hmax⟩ := (isClosed_Ici.preimage hcont : IsClosed ((fun t => dist (J (c t)) u) ⁻¹' Ici (Λ - 1))).isCompact.exists_isGreatest
      ⟨0, by change Λ - 1 ≤ _; linarith⟩
    refine ⟨t₀, ht₀, fun t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · -- a limit from the right
      by_contra! hlt
      have h1 : t₀ < 1 := lt_of_le_of_ne t₀.2.2 fun h => by
        rw [h] at hlt; rw [hu, dist_self] at hlt; linarith
      have h2 : ∀ᶠ t in 𝓝[>] t₀, Λ - 1 < dist (J (c t)) u := nhdsWithin_le_nhds (hcont.continuousAt.eventually_const_lt hlt)
      have : (𝓝[>] t₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h1⟩
      obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
      exact absurd (hmax h3.le) (not_le.2 h4)
    · by_contra! hlt
      exact absurd (hmax hlt.le) (not_le.2 ht)
  -- a maximal separated set of times
  set Sep : Finset unitInterval → Prop := fun S => (∀ s ∈ S, t₀ ≤ s) ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ z z', q z = q (c s) → q z' = q (c t) →
    1 / 4 ≤ dist z z' with hSep
  have hcard : ∀ S, Sep S → S.card ≤ ⌊1 + 2 * K / (1 / 4)⌋₊ := fun S hS =>
    Nat.le_floor (card_times c hK0 (by norm_num) hv S fun s hs t ht hst => hS.2 s hs t ht hst _ _ rfl rfl)
  obtain ⟨S, hSS, hSmax⟩ : ∃ S, Sep S ∧ ∀ T, Sep T → T.card ≤ S.card := by
    have hP : ∃ m, ∃ S, Sep S ∧ S.card = m := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hb : ∀ m, (∃ S, Sep S ∧ S.card = m) → m ≤ ⌊1 + 2 * K / (1 / 4)⌋₊ := by rintro m ⟨S, h1, rfl⟩; exact hcard S h1
    obtain ⟨S, h1, h2⟩ := Nat.findGreatest_spec (P := fun m => ∃ S, Sep S ∧ S.card = m) (hb 0 ⟨∅, ⟨by simp, by simp⟩, rfl⟩)
      ⟨∅, ⟨by simp, by simp⟩, rfl⟩
    exact ⟨S, h1, fun T hT => h2 ▸ Nat.le_findGreatest (hb _ ⟨T, hT, rfl⟩) ⟨T, hT, rfl⟩⟩
  have hScard : (S.card : ℝ) ≤ 9 * K := by
    have := card_times c hK0 (r := 1 / 4) (by norm_num) hv S fun s hs t ht hst => hSS.2 s hs t ht hst _ _ rfl rfl
    linarith
  set A : unitInterval → Set ℍ := fun s => J '' ball (c s) (1 / 2) with hA
  have hAo : ∀ s, IsOpen (A s) := fun s => isOpenMap_of_dh_ne hJ hJ' _ isOpen_ball
  have hAball : ∀ s, A s ⊆ ball (J (c s)) (1 / 2) := by
    rintro s _ ⟨v, hv, rfl⟩; exact (hJlip v (c s)).trans_lt hv
  set a : unitInterval → ℝ := fun s => (volume (A s)).toReal with ha
  have hAfin : ∀ s, volume (A s) ≠ ⊤ := fun s =>
    ((measure_mono ((hAball s).trans ball_subset_closedBall)).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  set R : unitInterval → ℝ := fun s => √(a s / c₀) with hR
  have hR0 : ∀ s, 0 ≤ R s := fun s => Real.sqrt_nonneg _
  have hosc : ∀ s v, dist v (c s) ≤ 1 / 4 → dist (J v) (J (c s)) ≤ R s := fun s v hv => by
    have h1 := harea J hJ (c s) v hv
    rw [ENNReal.ofReal_le_iff_le_toReal (hAfin s)] at h1
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc₀, mul_comm]; exact h1
  -- covering
  have hcov : ∀ x ∈ (fun t => J (c t)) '' Icc t₀ 1, ∃ s ∈ S, dist x (J (c s)) ≤ R s := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htS : t ∈ S
    · exact ⟨t, htS, by rw [dist_self]; exact hR0 t⟩
    have hnot : ¬ Sep (insert t S) := fun h => by
      have := hSmax _ h; rw [Finset.card_insert_of_notMem htS] at this; omega
    -- a point of `S` near `t`
    obtain ⟨s, hs, z, z', hz, hz', hzz⟩ : ∃ s ∈ S, ∃ z z', q z = q (c s) ∧ q z' = q (c t) ∧ dist z z' < 1 / 4 := by
      by_contra! hc'
      refine hnot ⟨fun s hs => ?_, fun s hs s' hs' hne z z' hz hz' => ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ht.1
        · exact hSS.1 s hs
      · rcases Finset.mem_insert.1 hs with h1 | h1 <;> rcases Finset.mem_insert.1 hs' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [dist_comm]; exact hc' s' h2 z' z hz' (h1 ▸ hz)
        · exact hc' s h1 z z' hz (h2 ▸ hz')
        · exact hSS.2 s h1 s' h2 hne z z' hz hz'
    obtain ⟨g, hg1, hg2, hg3⟩ := hdeck z (c s) hz
    have h1 : dist (g z') (c s) < 1 / 4 := by rw [← hg1, hg3, dist_comm]; exact hzz
    have h2 : J (g z') = J (c t) := hinj _ _ ⟨s, by linarith⟩ ⟨t, by simp⟩ (by rw [hg2, hz'])
    exact ⟨s, hs, by simp only; rw [← h2]; exact hosc s _ h1.le⟩
  have hconn : IsPreconnected ((fun t => J (c t)) '' Icc t₀ 1) :=
    isPreconnected_Icc.image _ (hJ.upc.comp hc).continuousOn
  have hsum := dist_le_sum_radii hconn S (fun s => J (c s)) R (fun s _ => hR0 s) hcov
    (mem_image_of_mem _ (left_mem_Icc.2 t₀.2.2)) (mem_image_of_mem _ (right_mem_Icc.2 t₀.2.2))
  -- multiplicity
  have hmult : ∀ x, ∀ T ⊆ S, (∀ s ∈ T, x ∈ A s) → T.card ≤ M := by
    intro x T hT hx
    rcases T.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    choose! v hv1 hv2 using hx
    have h1 : ∀ s ∈ T, ∃ y, q y = q (c s) ∧ dist y (v s₀) ≤ 1 / 2 := fun s hs => by
      obtain ⟨g, hg1, hg2, hg3⟩ := hdeck (v s) (v s₀) (hJq _ _ ((hv2 s hs).trans (hv2 s₀ hs₀).symm))
      refine ⟨g (c s), hg2 _, ?_⟩
      rw [← hg1, hg3, dist_comm]; exact (mem_ball.1 (hv1 s hs)).le
    choose! y hy1 hy2 using h1
    exact hM T y (v s₀) hy2 fun s hs t ht hst => hSS.2 s (hT hs) t (hT ht) hst _ _ (hy1 s hs) (hy1 t ht)
  have hvol := sum_volume_le S A (fun s _ => (hAo s).measurableSet) M hmult
  refine ⟨⋃ s ∈ S, A s, S.measurableSet_biUnion fun s _ => (hAo s).measurableSet, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun s hs x hx => ?_
    have h1 := hAball s hx
    have h2 := ht₁ s (hSS.1 s hs)
    rw [mem_ball] at h1 ⊢
    linarith [dist_triangle x (J (c s)) u]
  · intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨s, -, v, hv, rfl⟩ := hx
    exact ⟨v, rfl, s, by rw [mem_ball] at hv; linarith⟩
  · -- Cauchy-Schwarz
    have h1 : Λ - 1 ≤ ∑ s ∈ S, 2 * R s := ht₀.trans hsum
    have h2 : (∑ s ∈ S, 2 * R s) ^ 2 ≤ S.card * ∑ s ∈ S, (2 * R s) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h3 : ∑ s ∈ S, (2 * R s) ^ 2 = 4 / c₀ * ∑ s ∈ S, a s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : 0 ≤ a s / c₀ := div_nonneg ENNReal.toReal_nonneg hc₀.le
      rw [mul_pow, hR, Real.sq_sqrt this]; ring
    have h4 : 0 ≤ ∑ s ∈ S, a s := Finset.sum_nonneg fun s _ => ENNReal.toReal_nonneg
    have h5 : (Λ - 1) ^ 2 ≤ 36 * K / c₀ * ∑ s ∈ S, a s := by
      calc (Λ - 1) ^ 2 ≤ (∑ s ∈ S, 2 * R s) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ ≤ S.card * (4 / c₀ * ∑ s ∈ S, a s) := h3 ▸ h2
        _ ≤ 9 * K * (4 / c₀ * ∑ s ∈ S, a s) := mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = _ := by ring
    have h6 : ENNReal.ofReal (∑ s ∈ S, a s) = ∑ s ∈ S, volume (A s) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun s _ => ENNReal.ofReal_toReal (hAfin s)
    calc ENNReal.ofReal ((Λ - 1) ^ 2) ≤ ENNReal.ofReal (36 * K / c₀) * ∑ s ∈ S, volume (A s) := by
          rw [← h6, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h5
      _ ≤ ENNReal.ofReal (36 * K / c₀) * (M * volume (⋃ s ∈ S, A s)) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hc₀.le
        nlinarith


/-- **Disjoint areas** (end of the proof of Lemma 9.4). Sets `U i` in universal coverings `P i` of the plane without `N`
points, such that points over the same point of the plane lie in the same covering and agree, and such that a point lies
in at most `M` of them: the sum of the areas is at most `M` times the area of the plane without `N` points. -/
theorem sum_areas (hGB : GaussBonnet) {S : Finset ℂ} (hS : 2 ≤ S.card) {n : ℕ} (P : ℕ → ℍ → ℂ) (hP : ∀ i, Cov ((S : Set ℂ)ᶜ) (P i))
    (U : ℕ → Set ℍ) (hU : ∀ i < n, MeasurableSet (U i))
    (hag : ∀ i < n, ∀ j < n, ∀ x ∈ U i, ∀ y ∈ U j, P i x = P j y → P i = P j ∧ x = y) {M : ℕ}
    (hM : ∀ x, ∀ T ⊆ Finset.range n, (∀ i ∈ T, x ∈ U i) → (∀ i ∈ T, ∀ j ∈ T, P i = P j) → T.card ≤ M) :
    ∑ i ∈ Finset.range n, volume (U i) ≤ M * ENNReal.ofReal (2 * π * (S.card - 1)) := by
  classical
  have h1 : ∀ p : ℍ → ℂ, Cov ((S : Set ℂ)ᶜ) p → ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, P 0 (g z) = p z) ∧
      (∀ z, k (g z) = z) ∧ ∀ z, g (k z) = z := by
    intro p hp
    obtain ⟨b, hb⟩ := (hP 0).surj (p UpperHalfPlane.I) (hp.maps _)
    obtain ⟨g, k, hg, hk, a1, -, -, a4, a5, -, -⟩ := hp.exists_iso (hP 0) hb
    exact ⟨g, k, hg, hk, a1, a4, a5⟩
  choose! g k hg hk hgp hkg hgk using h1
  set B : ℕ → Set ℍ := fun i => g (P i) '' U i with hB
  have hBk : ∀ i, B i = k (P i) ⁻¹' U i := fun i => by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_preimage, hkg _ (hP i)]; exact hy
    · intro hx; exact ⟨_, hx, hgk _ (hP i) x⟩
  have hBm : ∀ i < n, MeasurableSet (B i) := fun i hi => by
    rw [hBk]; exact (hk _ (hP i)).upc.measurable (hU i hi)
  have hvol : ∀ i < n, volume (U i) ≤ volume (B i) := fun i hi => by
    have h2 : k (P i) '' B i = U i := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hkg _ (hP i)]; exact hy
      · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, hkg _ (hP i) x⟩
    -- the inverse isometry does not decrease areas
    have h3 := volume_image_ge (hg _ (hP i)) (E := U i) (hU i hi)
      (fun x _ y _ hxy => by rw [← hkg _ (hP i) x, hxy, hkg _ (hP i)]) (κ := 1) zero_le_one fun z _ => ?_
    · simpa using h3
    · -- the derivative of `g` at `z` is an isometry
      have h4 := sp_deriv (hk _ (hP i)) (g (P i) z)
      rw [hkg _ (hP i)] at h4
      have h5 : dh (up (k (P i))) (g (P i) z) * dh (up (g (P i))) z = 1 := by
        rw [← dh_comp (hk _ (hP i)) (hg _ (hP i)), ← dh_id z]
        congr 1; funext w; simp [hkg _ (hP i) w]
      have h6 : ‖dh (up (k (P i))) (g (P i) z)‖ * ‖dh (up (g (P i))) z‖ = 1 := by rw [← norm_mul, h5, norm_one]
      rw [one_mul]
      calc (g (P i) z).im = ‖dh (up (g (P i))) z‖ * (‖dh (up (k (P i))) (g (P i) z)‖ * (g (P i) z).im) := by
            rw [← mul_assoc, mul_comm ‖dh (up (g (P i))) z‖, h6, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  have hsame : ∀ i < n, ∀ j < n, ∀ x ∈ U i, ∀ y ∈ U j, P 0 (g (P i) x) = P 0 (g (P j) y) → P i = P j ∧ x = y :=
    fun i hi j hj x hx y hy h => hag i hi j hj x hx y hy (by rwa [hgp _ (hP i), hgp _ (hP j)] at h)
  have hmult := sum_volume_le (Finset.range n) B (fun i hi => hBm i (Finset.mem_range.1 hi)) M fun x T hT hx => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have hlt : ∀ i ∈ T, i < n := fun i hi => Finset.mem_range.1 (hT hi)
    have h2 : ∀ i ∈ T, ∃ y ∈ U i, g (P i) y = x := fun i hi => hx i hi
    choose! y hy hyx using h2
    have h3 : ∀ i ∈ T, P i = P i₀ ∧ y i = y i₀ := fun i hi => hsame i (hlt i hi) i₀ (hlt _ hi₀) _ (hy i hi) _ (hy _ hi₀)
      (by rw [hyx i hi, hyx _ hi₀])
    exact hM (y i₀) T hT (fun i hi => (h3 i hi).2 ▸ hy i hi) fun i hi j hj => (h3 i hi).1.trans (h3 j hj).1.symm
  have hinj : InjOn (P 0) (⋃ i ∈ Finset.range n, B i) := by
    intro x hx y hy hxy
    simp only [mem_iUnion, Finset.mem_range] at hx hy
    obtain ⟨i, hi, x, hx, rfl⟩ := hx
    obtain ⟨j, hj, y, hy, rfl⟩ := hy
    obtain ⟨h4, h5⟩ := hsame i hi j hj x hx y hy hxy
    rw [h4, h5]
  calc ∑ i ∈ Finset.range n, volume (U i) ≤ ∑ i ∈ Finset.range n, volume (B i) :=
        Finset.sum_le_sum fun i hi => hvol i (Finset.mem_range.1 hi)
    _ ≤ _ := hmult
    _ ≤ _ := by
      gcongr
      exact hGB S hS (P 0) (hP 0) _ ((Finset.range n).measurableSet_biUnion fun i hi => hBm i (Finset.mem_range.1 hi)) hinj


end GeneralMultibrot.UnboundedShorten
