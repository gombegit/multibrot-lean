/-
Genuine local metric quasiconformality, inner-ball area, a.e.
differentiability and square integrability. Degree-neutral port of
Kaarel Kurik, MLC/GehrA.lean, GehrB.lean §1, Apache-2.0, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296.
-/
module
public import GeneralMultibrot.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import NoWanderingDomains.Analysis.Sobolev.Stepanov
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace TauCeti
open scoped Real ENNReal
namespace GeneralMultibrot.ActualMetricQCCore
set_option maxHeartbeats 3000000
/-- the metric condition at the radius `r` -/
def Cond (ψ : ℂ → ℂ) (H : ℝ) (z : ℂ) (r : ℝ) : Prop := ∀ a b, dist a z = r → dist b z = r → dist (ψ a) (ψ z) ≤ H * dist (ψ b) (ψ z)

/-- the metric definition of quasiconformality on an open set -/
structure MQc (N : Set ℂ) (ψ : ℂ → ℂ) (H : ℝ) : Prop where
  isOpen : IsOpen N
  cont : ContinuousOn ψ N
  inj : InjOn ψ N
  met : ∀ z ∈ N, ∀ᶠ r in 𝓝[>] (0 : ℝ), Cond ψ H z r

variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-! ## 1. The inner ball and the image measure -/

lemma ball_sub (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {z : ℂ} {r l : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ N) (hl0 : 0 < l)
    (hl : ∀ b, dist b z = r → l ≤ dist (ψ b) (ψ z)) : ball (ψ z) l ⊆ ψ '' closedBall z r := by
  have h1 : IsOpen (ψ '' ball z r) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball (hc.mono (ball_subset_closedBall.trans hB)) (hi.mono (ball_subset_closedBall.trans hB)) rfl
  have h2 : IsOpen (ψ '' closedBall z r)ᶜ := ((isCompact_closedBall z r).image_of_continuousOn (hc.mono hB)).isClosed.isOpen_compl
  refine (IsPreconnected.subset_left_of_subset_union h1 h2 ?_ ?_ ⟨ψ z, mem_ball_self hl0, mem_image_of_mem _ (mem_ball_self hr)⟩ (convex_ball _ _).isPreconnected).trans
    (image_mono ball_subset_closedBall)
  · exact disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  · intro w hw
    by_cases h : w ∈ ψ '' closedBall z r
    · obtain ⟨b, hb, rfl⟩ := h
      rcases (mem_closedBall.1 hb).lt_or_eq with h3 | h3
      · exact Or.inl ⟨b, h3, rfl⟩
      · exact absurd (hl b h3) (not_le.2 hw)
    · exact Or.inr h

/-- the measure `E ↦ |ψ(E ∩ B)|` -/
noncomputable def nu (ψ : ℂ → ℂ) (B : Set ℂ) : Measure ℂ := (volume.comap fun z : B => ψ z).map Subtype.val

lemma nu_apply {B E : Set ℂ} (hB : IsCompact B) (hc : ContinuousOn ψ B) (hi : InjOn ψ B) (hE : MeasurableSet E) : nu ψ B E = volume (ψ '' (E ∩ B)) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have hg : MeasurableEmbedding fun z : B => ψ z := ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)).measurableEmbedding
  rw [nu, Measure.map_apply measurable_subtype_coe hE, hg.comap_apply]
  congr 1
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz, z.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.2⟩, hz.1, rfl⟩

lemma nu_finite {B : Set ℂ} (hB : IsCompact B) (hc : ContinuousOn ψ B) (hi : InjOn ψ B) : IsFiniteMeasure (nu ψ B) :=
  ⟨by rw [nu_apply hB hc hi MeasurableSet.univ, univ_inter]; exact (hB.image_of_continuousOn hc).measure_lt_top⟩

/-- **the inner ball estimate** -/
lemma inner (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {B : Set ℂ} (hBc : IsCompact B) (hBN : B ⊆ N) {z : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ B)
    (h : Cond ψ H z r) {a : ℂ} (ha : dist a z = r) : π * dist (ψ a) (ψ z) ^ 2 ≤ H ^ 2 * (nu ψ B).real (closedBall z r) := by
  have := nu_finite hBc (hc.mono hBN) (hi.mono hBN)
  have hs : sphere z r ⊆ N := (sphere_subset_closedBall.trans hB).trans hBN
  have hz : z ∈ N := hBN (hB (mem_closedBall_self hr.le))
  obtain ⟨b, hb, hmin⟩ := (isCompact_sphere z r).exists_isMinOn ⟨a, ha⟩ (f := fun w => dist (ψ w) (ψ z)) (continuous_id.dist continuous_const |>.comp_continuousOn (hc.mono hs))
  have hl0 : 0 < dist (ψ b) (ψ z) := dist_pos.2 fun e => by
    have := hi (hs hb) hz e
    rw [mem_sphere, this, dist_self] at hb; exact hr.ne hb
  have h1 := ball_sub hc hi hr (hB.trans hBN) hl0 fun c hc => isMinOn_iff.1 hmin c hc
  have h2 : volume (ball (ψ z) (dist (ψ b) (ψ z))) ≤ nu ψ B (closedBall z r) := by
    rw [nu_apply hBc (hc.mono hBN) (hi.mono hBN) isClosed_closedBall.measurableSet, inter_eq_left.2 hB]; exact measure_mono h1
  have h3 : π * dist (ψ b) (ψ z) ^ 2 ≤ (nu ψ B).real (closedBall z r) := by
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (measure_ne_top _ _) h2)
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl0.le, mul_comm]; rfl
  have h4 := h a b ha hb
  calc π * dist (ψ a) (ψ z) ^ 2 ≤ π * (H * dist (ψ b) (ψ z)) ^ 2 := by gcongr
    _ = H ^ 2 * (π * dist (ψ b) (ψ z) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- a connected set has one-dimensional measure at least the distance of any two of its points -/
lemma dist_le_hausdorff {X : Set ℂ} (hX : IsPreconnected X) {p q : ℂ} (hp : p ∈ X) (hq : q ∈ X) : ENNReal.ofReal (dist p q) ≤ μH[1] X := by
  have h1 : LipschitzWith 1 fun w : ℂ => dist p w := LipschitzWith.dist_right p
  have h2 := (h1.lipschitzOnWith (s := X)).hausdorffMeasure_image_le (d := 1) zero_le_one
  have h3 : Icc 0 (dist p q) ⊆ (fun w : ℂ => dist p w) '' X :=
    (hX.image _ h1.continuous.continuousOn).Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  have h4 := (measure_mono h3).trans h2
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero] at h4
  simpa using h4

/-- the density of the image measure -/
noncomputable def dens (ψ : ℂ → ℂ) (B : Set ℂ) (z : ℂ) : ℝ := ((nu ψ B).rnDeriv volume z).toReal

lemma MQc.lip (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) : ∀ᵐ x : ℂ, x ∈ ball z₀ R →
    ∀ᶠ w in 𝓝 x, ‖ψ w - ψ x‖ ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) x + 1)) * ‖w - x‖ := by
  have hBc := isCompact_closedBall z₀ R
  have := nu_finite hBc (h.cont.mono hB) (h.inj.mono hB)
  set ν := nu ψ (closedBall z₀ R)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume] with x h1 h2 hx
  have h3 := (ENNReal.tendsto_toReal h2.ne).comp h1
  have h4 := h3.eventually_lt_const (lt_add_one (dens ψ (closedBall z₀ R) x))
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ closedBall z₀ R := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hx))] with r hr
    exact closedBall_subset_closedBall' (by linarith [hr.2])
  have h6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w, dist w x = r → dist (ψ w) (ψ x) ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) x + 1)) * r := by
    filter_upwards [h4, h5, h.met x (hB (ball_subset_closedBall hx)), self_mem_nhdsWithin] with r k1 k2 k3 hr w hw
    have hr0 : 0 < r := hr
    have k4 := inner h.cont h.inj hBc hB hr0 k2 k3 hw
    have k5 : ν.real (closedBall x r) ≤ (dens ψ (closedBall z₀ R) x + 1) * (r ^ 2 * π) := by
      rw [Function.comp, ENNReal.toReal_div, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi] at k1
      exact ((div_lt_iff₀ (by have := Real.pi_pos; positivity)).1 k1).le
    have hd : 0 ≤ dens ψ (closedBall z₀ R) x := ENNReal.toReal_nonneg
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have k6 := k4.trans (mul_le_mul_of_nonneg_left k5 (sq_nonneg H))
    refine le_of_mul_le_mul_left ?_ Real.pi_pos
    calc _ ≤ _ := k6
      _ = _ := by ring
  have h7 : Tendsto (fun w => dist w x) (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using dist_pos.2 hw⟩
    have := ((continuous_id.dist (continuous_const (y := x))).tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
    simpa using this
  have h8 := eventually_nhdsWithin_iff.1 (h7.eventually h6)
  filter_upwards [h8] with w hw
  rcases eq_or_ne w x with rfl | hne
  · simp
  · rw [← dist_eq_norm, ← dist_eq_norm]; exact hw hne w rfl

/-- **a metrically quasiconformal map is differentiable almost everywhere** -/
theorem MQc.ae_differentiableAt (h : MQc N ψ H) : ∀ᵐ z ∂volume.restrict N, DifferentiableAt ℝ ψ z := by
  rw [ae_restrict_iff' h.isOpen.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  rw [mem_ofPred_eq, Classical.not_imp] at hz
  obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hz.1)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z hR), ?_⟩
  classical
  have h1 : ∀ᵐ x : ℂ, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖(ball z R).indicator ψ y - (ball z R).indicator ψ x‖ ≤ C * ‖y - x‖ := by
    filter_upwards [h.lip hB, measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume z R)] with x k1 k2
    by_cases hx : x ∈ ball z R
    · refine ⟨√(H ^ 2 * (dens ψ (closedBall z R) x + 1)), ?_⟩
      filter_upwards [k1 hx, isOpen_ball.mem_nhds hx] with w hw hwb
      rw [indicator_of_mem hx, indicator_of_mem hwb]; exact hw
    · have k3 : x ∈ (closedBall z R)ᶜ := fun k => by
        rcases (mem_closedBall.1 k).lt_or_eq with k4 | k4
        · exact hx k4
        · exact k2 k4
      refine ⟨0, ?_⟩
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds k3] with w hw
      rw [indicator_of_notMem hx, indicator_of_notMem fun k => hw (ball_subset_closedBall k)]; simp
  have h2 := NoWanderingDomains.Stepanov.ae_differentiableAt_of_ae_limsup_slope_lt_top h1
  refine measure_mono_null ?_ (ae_iff.1 h2)
  rintro x ⟨hx, hxb⟩ hd
  refine hx fun _ => hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hxb] with w hw
  rw [indicator_of_mem hw]

/-- a.e. statements on `N` in the unrestricted form -/
lemma MQc.ae_diff (h : MQc N ψ H) : ∀ᵐ z : ℂ, z ∈ N → DifferentiableAt ℝ ψ z := (ae_restrict_iff' h.isOpen.measurableSet).1 h.ae_differentiableAt

/-- **`|Dψ|²` is locally integrable** -/
theorem MQc.sq_int (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) : IntegrableOn (fun z => ‖fderiv ℝ ψ z‖ ^ 2) (ball z₀ R) := by
  have := nu_finite (isCompact_closedBall z₀ R) (h.cont.mono hB) (h.inj.mono hB)
  have h1 : IntegrableOn (fun z => H ^ 2 * (dens ψ (closedBall z₀ R) z + 1)) (ball z₀ R) :=
    ((Integrable.integrableOn (Measure.integrable_toReal_rnDeriv (μ := nu ψ (closedBall z₀ R)) (ν := volume))).add (integrableOn_const measure_ball_lt_top.ne)).const_mul _
  refine h1.mono' ((measurable_fderiv ℝ ψ).norm.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_ball).2 ?_)
  filter_upwards [h.lip hB, h.ae_diff] with z k1 k2 hz
  have hd : 0 ≤ dens ψ (closedBall z₀ R) z := ENNReal.toReal_nonneg
  have k3 := (k2 (hB (ball_subset_closedBall hz))).hasFDerivAt.le_of_lip' (Real.sqrt_nonneg _) (k1 hz)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) z + 1)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

lemma MQc.int_ball (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) : IntegrableOn (fun z => ‖fderiv ℝ ψ z‖) (ball z₀ R) := by
  refine (((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)).add (h.sq_int hB)).mono' (measurable_fderiv ℝ ψ).norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_norm]; simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖fderiv ℝ ψ z‖ - 1), norm_nonneg (fderiv ℝ ψ z)]


end GeneralMultibrot.ActualMetricQCCore
