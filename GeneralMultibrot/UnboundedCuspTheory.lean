/-
Private GeneralMultibrot research development.
Port of degree-neutral sections A--F of Kaarel Kurik's MLC/Cusps.lean,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License in ported/LICENSE-Kurik-Apache-2.0. The only geometric input
is the classical exact cusp uniformization + hyperbolic area.
Actual puncture insertion and cost control are source proofs,
not postulated additional lemmas.
-/
module
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import GeneralMultibrot.CanonicalGaussStokes
public import GeneralMultibrot.KoebeQuarter
public import Mathlib.Analysis.Complex.Schwarz
public import Aesop

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real unitInterval ENNReal

lemma differentiableOn_of_lift {p f u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hu : ContinuousOn u U) (hpu : ∀ s ∈ U, p (u s) = f s)
    (hp : ∀ s ∈ U, ∃ p', p' ≠ 0 ∧ HasStrictDerivAt p p' (u s)) : DifferentiableOn ℂ u U := by
  intro s hs
  obtain ⟨p', hp0, hp'⟩ := hp s hs
  have h1 := hp'.to_localInverse hp0
  rw [hpu s hs] at h1
  have h2 := h1.hasDerivAt.differentiableAt.comp s (hf.differentiableAt (hU.mem_nhds hs))
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 := (hp'.hasStrictFDerivAt_equiv hp0).eventually_left_inverse
  filter_upwards [(hu.continuousAt (hU.mem_nhds hs)).eventually h3, hU.mem_nhds hs] with z hz hzU
  rw [hpu z hzU] at hz
  exact hz.symm


lemma abs_det_smulRight (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, coe_basisOneI, Complex.sq_norm, Complex.normSq_apply]
  rw [this, abs_of_nonneg (by positivity)]


section PartA
open Set Filter Topology Metric
open scoped Real unitInterval

/-! ## 1. Lifting through coverings of plane domains -/

/-- `q` restricted to the open set `U` is holomorphic and covers `X`. -/
structure Cov (q : ℂ → ℂ) (U X : Set ℂ) : Prop where
  isOpen : IsOpen U
  diff : DifferentiableOn ℂ q U
  cover : IsCoveringMapOn (U.domRestrict q) X

lemma Cov.exists_injOn {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {u : ℂ} (hu : u ∈ U) (hX : q u ∈ X) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ InjOn q V := by
  obtain ⟨e, he, hq⟩ := h.cover.isLocalHomeomorphOn ⟨u, hu⟩ hX
  refine ⟨Subtype.val '' e.source, h.isOpen.isOpenMap_subtype_val _ e.open_source, ⟨_, he, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have : e x = e y := by rw [← hq]; exact hxy
    rw [e.injOn hx hy this]

lemma Cov.deriv_ne {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {u : ℂ} (hu : u ∈ U) (hX : q u ∈ X) :
    deriv q u ≠ 0 := by
  obtain ⟨V, hV, huV, hVU, hinj⟩ := h.exists_injOn hu hX
  exact ProperExterior.deriv_ne_zero_of_injOn hV (h.diff.mono hVU) hinj huV

/-- Homotopy lifting, for functions with values in the plane. -/
lemma Cov.homotopy {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {A : Type*} [TopologicalSpace A]
    {H : I × A → ℂ} (hH : Continuous H) (hHX : ∀ x, H x ∈ X) {f₀ : A → ℂ} (hf₀ : Continuous f₀)
    (hf₀U : ∀ a, f₀ a ∈ U) (h0 : ∀ a, H (0, a) = q (f₀ a)) :
    ∃ K : I × A → ℂ, Continuous K ∧ (∀ x, K x ∈ U) ∧ (∀ x, q (K x) = H x) ∧
      (∀ a, K (0, a) = f₀ a) ∧ ∀ a, (∀ t, H (t, a) = H (0, a)) → ∀ t, K (t, a) = f₀ a := by
  have cov := h.cover.isCoveringMap_restrictPreimage
  have hmem : ∀ a, U.domRestrict q ⟨f₀ a, hf₀U a⟩ ∈ X := fun a => by
    change q (f₀ a) ∈ X; rw [← h0]; exact hHX _
  let H' : C(I × A, X) := ⟨fun x => ⟨H x, hHX x⟩, hH.subtype_mk _⟩
  let f' : C(A, U.domRestrict q ⁻¹' X) := ⟨fun a => ⟨⟨f₀ a, hf₀U a⟩, hmem a⟩,
    (hf₀.subtype_mk _).subtype_mk _⟩
  have H0 : ∀ a, H' (0, a) = X.restrictPreimage (U.domRestrict q) (f' a) := fun a => Subtype.ext (h0 a)
  have hl : ∀ x, q ((cov.liftHomotopy H' f' H0 x).1.1) = H x := fun x =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H' f' H0) x)
  have hz : ∀ a, (cov.liftHomotopy H' f' H0 (0, a)) = f' a := cov.liftHomotopy_zero H' f' H0
  refine ⟨fun x => (cov.liftHomotopy H' f' H0 x).1.1, by fun_prop, fun x => (cov.liftHomotopy H' f' H0 x).1.2,
    hl, fun a => by simp only [hz]; rfl, fun a ha t => ?_⟩
  have h2 : (fun t : I => cov.liftHomotopy H' f' H0 (t, a)) = fun _ => f' a := by
    refine cov.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (hz a)
    funext t
    have := congrFun (cov.liftHomotopy_lifts H' f' H0) (t, a)
    simp only [Function.comp_apply] at this ⊢
    rw [this, ← H0]
    exact Subtype.ext (ha t)
  have := congrFun h2 t
  simp only at this ⊢
  rw [this]; rfl

/-- Lifting a holomorphic map from a convex open set. -/
theorem Cov.lift {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hfX : MapsTo f Ω X) {z₀ b : ℂ} (hz₀ : z₀ ∈ Ω) (hb : b ∈ U)
    (hqb : q b = f z₀) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ MapsTo F Ω U ∧ (∀ z ∈ Ω, q (F z) = f z) ∧ F z₀ = b := by
  have hmem : ∀ x : I × Ω, z₀ + ((x.1 : ℝ) : ℂ) * (x.2 - z₀) ∈ Ω := fun x => by
    have := hc hz₀ x.2.2 (sub_nonneg.2 x.1.2.2) x.1.2.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  obtain ⟨K, hK, hKU, hqK, -, hKc⟩ := h.homotopy (A := Ω)
    (H := fun x => f (z₀ + ((x.1 : ℝ) : ℂ) * (x.2 - z₀)))
    (hf.continuousOn.comp_continuous (by fun_prop) hmem) (fun x => hfX (hmem x)) (f₀ := fun _ => b)
    continuous_const (fun _ => hb) (fun a => by simp [hqb])
  classical
  let F : ℂ → ℂ := fun z => if hz : z ∈ Ω then K (1, ⟨z, hz⟩) else 0
  have hF : ∀ z (hz : z ∈ Ω), F z = K (1, ⟨z, hz⟩) := fun z hz => dite_eq_left hz
  have hFc : ContinuousOn F Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Ω.domRestrict F = fun z => K (1, z) := funext fun z => hF z z.2
    rw [this]; fun_prop
  have hFq : ∀ z ∈ Ω, q (F z) = f z := fun z hz => by rw [hF z hz, hqK]; simp
  have hFU : MapsTo F Ω U := fun z hz => by rw [hF z hz]; exact hKU _
  refine ⟨F, ?_, hFU, hFq, ?_⟩
  · refine differentiableOn_of_lift hΩ hf hFc hFq fun s hs => ?_
    have h1 : q (F s) ∈ X := by rw [hFq s hs]; exact hfX hs
    exact ⟨_, h.deriv_ne (hFU hs) h1,
      (h.diff.analyticAt (h.isOpen.mem_nhds (hFU hs))).hasStrictDerivAt⟩
  · rw [hF z₀ hz₀]
    exact hKc ⟨z₀, hz₀⟩ (fun t => by simp) 1

/-- Lifting a holomorphic map from a disk, over a puncture: `f` maps the center to `q a ∉ X` and the rest of the
disk into `X`. This contains the statement that `f` maps small loops to multiples of the peripheral loop. -/
theorem Cov.lift_puncture {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {a : ℂ} (ha : AnalyticAt ℂ q a)
    (ha' : deriv q a ≠ 0) (haX : q a ∉ X) (haU : ∀ᶠ u in 𝓝[≠] a, u ∈ U) {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hf0 : f z₀ = q a) (hfX : ∀ z ∈ ball z₀ R, z ≠ z₀ → f z ∈ X) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ R) ∧ (∀ z ∈ ball z₀ R, z ≠ z₀ → F z ∈ U) ∧
      (∀ z ∈ ball z₀ R, q (F z) = f z) ∧ F z₀ = a := by
  have hz0 : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hs := ha.hasStrictDerivAt
  set g := hs.localInverse q (deriv q a) a ha' with hg
  have hga : AnalyticAt ℂ g (q a) := ha.analyticAt_localInverse ha'
  have hgr : ∀ᶠ y in 𝓝 (q a), q (g y) = y := (hs.hasStrictFDerivAt_equiv ha').eventually_right_inverse
  have hg0 : g (q a) = a := (hs.hasStrictFDerivAt_equiv ha').eventually_left_inverse.self_of_nhds
  have hfa : AnalyticAt ℂ f z₀ := hf.analyticAt (ball_mem_nhds _ hR)
  have hgf : AnalyticAt ℂ (fun z => g (f z)) z₀ := AnalyticAt.comp (g := g) (by rw [hf0]; exact hga) hfa
  have hgf0 : g (f z₀) = a := by rw [hf0, hg0]
  have e1 : ∀ᶠ z in 𝓝 z₀, q (g (f z)) = f z := hfa.continuousAt.eventually (hf0 ▸ hgr)
  have e2 : ∀ᶠ z in 𝓝 z₀, g (f z) ≠ a → g (f z) ∈ U := by
    have : Tendsto (fun z => g (f z)) (𝓝 z₀) (𝓝 a) := by
      have := hgf.continuousAt.tendsto; rwa [hgf0] at this
    have := this.eventually (eventually_nhdsWithin_iff.1 haU)
    exact this
  obtain ⟨ε', hε', hb⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (hgf.eventually_analyticAt.and (ball_mem_nhds z₀ hR))))
  set ε := ε' / 2
  have hε : 0 < ε := half_pos hε'
  have hεb : ∀ z, z ≠ z₀ → ‖z - z₀‖ ≤ ε → g (f z) ∈ U ∧ q (g (f z)) = f z ∧ ContinuousAt (fun z => g (f z)) z := by
    intro z hz hzε
    obtain ⟨h1, h2, h3, h4⟩ := hb z (by rw [mem_ball, dist_eq_norm]; simp only [ε] at hzε; linarith)
    refine ⟨h2 fun h5 => haX ?_, h1, h3.continuousAt⟩
    rw [← h5, h1]; exact hfX z h4 hz
  let A : Set ℂ := ball 0 R \ {0}
  let s : I × A → ℝ := fun x => (1 - x.1) * min 1 (ε / ‖(x.2 : ℂ)‖) + x.1
  have hA : ∀ x : A, 0 < ‖(x : ℂ)‖ := fun x => norm_pos_iff.2 x.2.2
  have hs1 : ∀ x, 0 < s x ∧ s x ≤ 1 := fun x => by
    have h1 : 0 < min 1 (ε / ‖(x.2 : ℂ)‖) := lt_min one_pos (div_pos hε (hA _))
    have h2 : min 1 (ε / ‖(x.2 : ℂ)‖) ≤ 1 := min_le_left _ _
    have h3 := x.1.2.1; have h4 := x.1.2.2
    simp only [s]
    constructor
    · rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]; simpa using h1
      · nlinarith
    · nlinarith
  have hsc : Continuous s := by
    have : Continuous fun x : I × A => ε / ‖(x.2 : ℂ)‖ :=
      continuous_const.div (by fun_prop) fun x => (hA _).ne'
    simp only [s]; fun_prop
  have hmem : ∀ x : I × A, z₀ + (s x : ℂ) * x.2 ∈ ball z₀ R ∧ z₀ + (s x : ℂ) * x.2 ≠ z₀ := fun x => by
    have h1 := hs1 x
    constructor
    · have h2 : ‖(x.2 : ℂ)‖ < R := by simpa using x.2.2.1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.1.le]
      nlinarith [hA x.2]
    · simp only [ne_eq, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
      exact ⟨h1.1.ne', x.2.2.2⟩
  have hs0 : ∀ a : A, ‖(s (0, a) : ℂ) * a‖ ≤ ε := fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs1 _).1.le]
    simp only [s, Icc.coe_zero, sub_zero, one_mul, add_zero]
    calc _ ≤ ε / ‖(a : ℂ)‖ * ‖(a : ℂ)‖ := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp [(hA a).ne']
  obtain ⟨K, hK, hKU, hqK, hK0, hKc⟩ := h.homotopy (A := A) (H := fun x => f (z₀ + (s x : ℂ) * x.2))
    (hf.continuousOn.comp_continuous (by fun_prop) fun x => (hmem x).1) (fun x => hfX _ (hmem x).1 (hmem x).2)
    (f₀ := fun a => g (f (z₀ + (s (0, a) : ℂ) * a)))
    (by
      rw [continuous_iff_continuousAt]
      intro a
      have h1 := (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).2.2
      exact ContinuousAt.comp (f := fun a : A => z₀ + (s (0, a) : ℂ) * a) h1 (by fun_prop))
    (fun a => (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).1)
    (fun a => (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).2.1.symm)
  classical
  let F : ℂ → ℂ := fun z => if hz : z - z₀ ∈ A then K (1, ⟨z - z₀, hz⟩) else a
  have hAm : ∀ z ∈ ball z₀ R, z ≠ z₀ → z - z₀ ∈ A := fun z hz hne =>
    ⟨by simpa [dist_eq_norm] using hz, by simpa [sub_eq_zero] using hne⟩
  have hF : ∀ z (hz : z - z₀ ∈ A), F z = K (1, ⟨z - z₀, hz⟩) := fun z hz => dite_eq_left hz
  have hF0 : F z₀ = a := dite_eq_right (by simp [A])
  have hFU : ∀ z ∈ ball z₀ R, z ≠ z₀ → F z ∈ U := fun z hz hne => by rw [hF z (hAm z hz hne)]; exact hKU _
  have hFq : ∀ z ∈ ball z₀ R, q (F z) = f z := fun z hz => by
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hF0, hf0]
    · rw [hF z (hAm z hz hne), hqK]; simp [s]
  have hFn : ∀ z ∈ ball z₀ R, ‖z - z₀‖ ≤ ε → F z = g (f z) := fun z hz hzε => by
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hF0, hgf0]
    · have hsa : ∀ t, s (t, ⟨z - z₀, hAm z hz hne⟩) = 1 := fun t => by
        have : min 1 (ε / ‖z - z₀‖) = 1 :=
          min_eq_left ((one_le_div (hA ⟨z - z₀, hAm z hz hne⟩)).2 hzε)
        simp only [s, this]; ring
      rw [hF z (hAm z hz hne), hKc _ (fun t => by simp only [hsa]) 1]
      simp only [hsa]; simp
  have hO : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hd : DifferentiableOn ℂ F (ball z₀ R \ {z₀}) := by
    refine differentiableOn_of_lift hO (hf.mono sdiff_subset) ?_
      (fun s hs => hFq s hs.1) fun s hs => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (ball z₀ R \ {z₀}).domRestrict F = fun z : ↥(ball z₀ R \ {z₀}) =>
          K (1, ⟨(z : ℂ) - z₀, hAm z z.2.1 z.2.2⟩) :=
        funext fun z => hF z (hAm z z.2.1 z.2.2)
      rw [this]
      refine hK.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
    · have h1 : q (F s) ∈ X := by rw [hFq s hs.1]; exact hfX s hs.1 hs.2
      exact ⟨_, h.deriv_ne (hFU s hs.1 hs.2) h1,
        (h.diff.analyticAt (h.isOpen.mem_nhds (hFU s hs.1 hs.2))).hasStrictDerivAt⟩
  refine ⟨F, fun z hz => ?_, hFU, hFq, hF0⟩
  rcases eq_or_ne z z₀ with rfl | hne
  · refine (hgf.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [ball_mem_nhds z hR, ball_mem_nhds z hε] with w h1 h2
    exact hFn w h1 (by simpa [dist_eq_norm] using (mem_ball.1 h2).le)
  · exact (hd.differentiableAt (hO.mem_nhds ⟨hz, hne⟩)).differentiableWithinAt

end PartA

section PartB

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 2. Schwarz–Pick -/

/-- The automorphism of the unit disk that maps `0` to `a`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_id (a z : ℂ) : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den ha hz))]
  have h := mob_id a z
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

lemma mapsTo_mob {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢; exact norm_mob_lt ha hz

lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro z hz
  have := mob_den ha (mem_ball_zero_iff.1 hz)
  exact DifferentiableAt.differentiableWithinAt (by unfold mob; fun_prop (disch := assumption))

lemma hasDerivAt_mob (a : ℂ) : HasDerivAt (mob a) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).add_const a).fun_div
    (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1) (by simp)
  refine h.congr_deriv ?_
  have := Complex.mul_conj' a
  simp [this]

lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a (mob (-a) z) = z := by
  have h1 := mob_den (a := -a) (by simpa using ha) hz
  have h2 := mob_den ha (norm_mob_lt (a := -a) (by simpa using ha) hz)
  have h3 : mob (-a) z * (1 + conj (-a) * z) = z + -a := div_mul_cancel₀ _ h1
  rw [mob, div_eq_iff h2]
  apply mul_right_cancel₀ h1
  simp only [map_neg] at h3 ⊢
  linear_combination (1 - conj a * z) * h3

/-- The pseudohyperbolic distance of the unit disk; the hyperbolic distance is `log ((1 + δ) / (1 - δ))`. -/
noncomputable def pd (a b : ℂ) : ℝ := ‖a - b‖ / ‖1 - conj a * b‖

lemma pd_eq (a b : ℂ) : pd a b = ‖mob (-a) b‖ := by
  rw [pd, mob, norm_div, map_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, norm_sub_rev]

lemma pd_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : pd a b < 1 := by
  rw [pd_eq]; exact norm_mob_lt (by simpa using ha) hb

lemma pd_nonneg (a b : ℂ) : 0 ≤ pd a b := by unfold pd; positivity

lemma pd_comm (a b : ℂ) : pd a b = pd b a := by
  unfold pd
  rw [norm_sub_rev, ← Complex.norm_conj (1 - conj a * b)]
  simp [mul_comm]

lemma pd_zero (a : ℂ) : pd 0 a = ‖a‖ := by simp [pd]

/-- Schwarz–Pick, for two points. -/
lemma pd_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) : pd (F a) (F b) ≤ pd a b := by
  have ha' := mem_ball_zero_iff.1 ha
  have hb' := mem_ball_zero_iff.1 hb
  have hFa := mem_ball_zero_iff.1 (hm ha)
  have hna : ‖-a‖ < 1 := by simpa using ha'
  have hnF : ‖-F a‖ < 1 := by simpa using hFa
  have h1 : DifferentiableOn ℂ (fun z => mob (-F a) (F (mob a z))) (ball 0 1) :=
    (differentiableOn_mob hnF).comp (hF.comp (differentiableOn_mob ha') (mapsTo_mob ha'))
      (hm.comp (mapsTo_mob ha'))
  have h2 : MapsTo (fun z => mob (-F a) (F (mob a z))) (ball 0 1) (ball 0 1) :=
    (mapsTo_mob hnF).comp (hm.comp (mapsTo_mob ha'))
  have h3 := Complex.norm_le_norm_of_mapsTo_ball h1 (h2.mono_right ball_subset_closedBall)
    (by simp [mob_zero]; simp [mob]) (norm_mob_lt hna hb')
  rw [mob_neg_mob ha' hb'] at h3
  rw [pd_eq, pd_eq]; exact h3

/-- Schwarz–Pick, infinitesimal. -/
lemma norm_deriv_le_pick {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ 1 - ‖F 0‖ ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 := mem_ball_zero_iff.1 (hm h00)
  have hnF : ‖-F 0‖ < 1 := by simpa using hF0
  have hpos : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have h1 : DifferentiableOn ℂ (fun z => mob (-F 0) (F z)) (ball 0 1) := (differentiableOn_mob hnF).comp hF hm
  have h2 := Complex.norm_deriv_le_one_of_mapsTo_ball h1
    (((mapsTo_mob hnF).comp hm).mono_right (by simp [mob]; exact ball_subset_closedBall)) one_pos
  have h3 : HasDerivAt (mob (-F 0)) (1 - ‖F 0‖ ^ 2 : ℝ)⁻¹ (F 0) := by
    have hd : 1 + conj (-F 0) * F 0 = ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, Complex.conj_mul']; push_cast; ring
    have hd0 : ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h := ((hasDerivAt_id' (F 0)).add_const (-F 0)).fun_div
      (((hasDerivAt_id' (F 0)).const_mul (conj (-F 0))).const_add 1) (by rw [hd]; exact hd0)
    refine h.congr_deriv ?_
    rw [hd]; field_simp; simp
  have h4 := (h3.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).deriv
  change deriv (fun z => mob (-F 0) (F z)) 0 = _ at h4
  rw [h4, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one] at h2
  exact h2

/-- Schwarz–Pick for maps to the right half-plane. -/
lemma half_two_point {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (g z).re)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖g z - g 0‖ ≤ ‖z‖ * ‖g z + conj (g 0)‖ ∧ ‖deriv g 0‖ ≤ 2 * (g 0).re := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ w ∈ ball (0 : ℂ) 1, g w + conj (g 0) ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h
    simp at this; linarith [hpos w hw, hpos 0 h00]
  set φ : ℂ → ℂ := fun w => (g w - g 0) / (g w + conj (g 0)) with hφ
  have hd : DifferentiableOn ℂ φ (ball 0 1) := (hg.sub_const _).div (hg.add_const _) hne
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hm : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff, hφ, norm_div, div_lt_one (norm_pos_iff.2 (hne w hw))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have h1 := hpos w hw; have h2 := hpos 0 h00
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos h1 h2]
  constructor
  · have := Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) hφ0
      (mem_ball_zero_iff.1 hz)
    rwa [hφ, norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hz))] at this
  · have h1 := norm_deriv_le_pick hd hm
    have hg0 := (hg.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 := ((hg0.sub_const (g 0)).fun_div (hg0.add_const (conj (g 0))) (hne 0 h00)).deriv
    have h3 : g 0 + conj (g 0) = ((2 * (g 0).re : ℝ) : ℂ) := by rw [Complex.add_conj]
    have h4 : 0 < 2 * (g 0).re := by linarith [hpos 0 h00]
    have h5 : ((2 * (g 0).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    rw [show deriv φ 0 = deriv g 0 / ((2 * (g 0).re : ℝ) : ℂ) by
      rw [hφ, h2, h3]; field_simp; ring, norm_div, Complex.norm_real, Real.norm_of_nonneg h4.le, hφ0] at h1
    rw [div_le_iff₀ h4] at h1; simpa using h1

/-- (2.1), analytic part (Carathéodory): `Re g ≥ 0` and `g 0 = κ` real. -/
theorem caratheodory {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (g z).re)
    {κ : ℝ} (h0 : g 0 = κ) {t : ℂ} (ht : ‖t‖ < 1) :
    ‖g t - κ‖ ≤ 2 * κ * ‖t‖ / (1 - ‖t‖) ∧ ‖deriv g t‖ ≤ 2 * κ / (1 - ‖t‖) ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have htb : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht
  have h1t : 0 < 1 - ‖t‖ := by linarith
  -- it suffices to treat `g + ε`
  suffices H : ∀ ε : ℝ, 0 < ε → ‖g t - κ‖ ≤ 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) ∧
      ‖deriv g t‖ ≤ 2 * (κ + ε) / (1 - ‖t‖) ^ 2 by
    constructor
    · have hl : Tendsto (fun ε : ℝ => 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖)) (𝓝[>] 0) (𝓝 (2 * κ * ‖t‖ / (1 - ‖t‖))) := by
        have : Continuous fun ε : ℝ => 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by fun_prop
        simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
      exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => (H ε hε).1)
    · have hl : Tendsto (fun ε : ℝ => 2 * (κ + ε) / (1 - ‖t‖) ^ 2) (𝓝[>] 0) (𝓝 (2 * κ / (1 - ‖t‖) ^ 2)) := by
        have : Continuous fun ε : ℝ => 2 * (κ + ε) / (1 - ‖t‖) ^ 2 := by fun_prop
        simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
      exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => (H ε hε).2)
  intro ε hε
  have hκ : 0 ≤ κ := by simpa [h0] using hpos 0 h00
  have hκε : 0 < κ + ε := by linarith
  set G : ℂ → ℂ := fun z => g z + ε
  have hG : DifferentiableOn ℂ G (ball 0 1) := hg.add_const _
  have hGp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (G z).re := fun z hz => by
    have := hpos z hz; simp [G]; linarith
  have hG0 : G 0 = ((κ + ε : ℝ) : ℂ) := by simp [G, h0]
  have h1 : ‖g t - κ‖ ≤ 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by
    have h2 := (half_two_point hG hGp htb).1
    rw [hG0, Complex.conj_ofReal] at h2
    have h3 : G t - ((κ + ε : ℝ) : ℂ) = g t - κ := by simp [G]
    have h4 : G t + ((κ + ε : ℝ) : ℂ) = (g t - κ) + ((2 * (κ + ε) : ℝ) : ℂ) := by simp [G]; ring
    rw [h3, h4] at h2
    have h5 := norm_add_le (g t - κ) ((2 * (κ + ε) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * (κ + ε))] at h5
    rw [le_div_iff₀ h1t]
    nlinarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg t)]
  refine ⟨h1, ?_⟩
  have h2 : DifferentiableOn ℂ (fun z => G (mob t z)) (ball 0 1) := hG.comp (differentiableOn_mob ht) (mapsTo_mob ht)
  have h3 := (half_two_point h2 (fun z hz => hGp _ (mapsTo_mob ht hz)) h00).2
  have h4 : HasDerivAt (fun z => G (mob t z)) (deriv g t * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.comp (h₂ := G) 0 ?_ (hasDerivAt_mob t)
    rw [mob_zero]
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt).add_const _
  have h5 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  rw [h4.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.le] at h3
  simp only [mob_zero] at h3
  have h6 : (G t).re ≤ (κ + ε) + 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by
    have h7 : (G t).re = (g t - κ).re + (κ + ε) := by simp [G]; ring
    have := (Complex.re_le_norm (g t - κ)).trans h1
    rw [h7]; linarith
  have h8 : (κ + ε) + 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) = (κ + ε) * (1 + ‖t‖) / (1 - ‖t‖) := by
    field_simp; ring
  rw [h8] at h6
  have h9 : ‖deriv g t‖ * (1 - ‖t‖ ^ 2) ≤ 2 * ((κ + ε) * (1 + ‖t‖) / (1 - ‖t‖)) := h3.trans (by linarith)
  rw [le_div_iff₀ (by positivity)]
  rw [show 2 * ((κ + ε) * (1 + ‖t‖) / (1 - ‖t‖)) = 2 * (κ + ε) * (1 + ‖t‖) / (1 - ‖t‖) by ring,
    le_div_iff₀ h1t] at h9
  have h10 : 0 < 1 + ‖t‖ := by linarith [norm_nonneg t]
  refine le_of_mul_le_mul_right ?_ h10
  calc _ = ‖deriv g t‖ * (1 - ‖t‖ ^ 2) * (1 - ‖t‖) := by ring
    _ ≤ _ := h9

end PartB

section PartC

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 3. Cusp charts, the cusp radius, the hyperbolic density -/

/-- `pe` is a cusp chart of `ℂ \ E` at `e` [Jas26d, 2.1]: it is holomorphic on the unit disk, `pe 0 = e`, `pe' 0 ≠ 0`,
and it is a covering of `ℂ \ E` on the punctured disk. (That its fundamental group is generated by a small loop about
`e` is a consequence of `pe' 0 ≠ 0`, so it is not a separate field.) -/
structure CuspChart (E : Set ℂ) (e : ℂ) (pe : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ pe (ball 0 1)
  zero : pe 0 = e
  deriv_ne : deriv pe 0 ≠ 0
  maps : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → pe t ∉ E
  cover : IsCoveringMapOn ((ball (0 : ℂ) 1 \ {0}).domRestrict pe) Eᶜ

/-- The cusp radius `R_e = |π_e' 0|` (junk value `0` if there is no chart). -/
noncomputable def rad (E : Set ℂ) (e : ℂ) : ℝ :=
  open Classical in if h : ∃ pe, CuspChart E e pe then ‖deriv h.choose 0‖ else 0

/-- The cost at `e` of enlarging `E` to `E'`. -/
noncomputable def cost (E E' : Set ℂ) (e : ℂ) : ℝ := Real.log (rad E e / rad E' e)

/-- The spacing `s_e` of `e` in `E`. -/
noncomputable def spacing (E : Set ℂ) (e : ℂ) : ℝ := infDist e (E \ {e})

/-- The density `λ_X` of the hyperbolic metric (curvature `-1`), defined as the smallest `2 / |f' 0|` over the
holomorphic maps `f` of the unit disk to `X` with `f 0 = z`. For `X = ℂ \ E` it is the density for which the
charts are local isometries: `CuspChart.lam_mul`. -/
noncomputable def lam (X : Set ℂ) (z : ℂ) : ℝ :=
  sInf {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧
    l = 2 / ‖deriv f 0‖}

/-- The textbook facts, PROVED (`Tn.cuspU`), used in Sections 2 and 3 (uniformization; Gauss–Bonnet). -/
structure Uniformization : Prop where
  /-- Existence of the cusp charts. -/
  chart : ∀ E : Set ℂ, E.Finite → E.Nontrivial → ∀ e ∈ E, ∃ pe, CuspChart E e pe
  /-- `ℂ \ E` has hyperbolic area `2 π (#E - 1)`. -/
  area : ∀ E : Finset ℂ, (E : Set ℂ).Nontrivial →
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) = ENNReal.ofReal (2 * π * (E.card - 1))

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

lemma h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma CuspChart.cov (h : CuspChart E e p) : Cov p (ball 0 1 \ {0}) Eᶜ :=
  ⟨isOpen_ball.sdiff isClosed_singleton, h.diff.mono sdiff_subset, h.cover⟩

lemma CuspChart.analyticAt (h : CuspChart E e p) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ p t :=
  h.diff.analyticAt (isOpen_ball.mem_nhds ht)

/-- Lifting of a map that sends a disk to `ℂ \ E`, except that the center goes to the puncture `e`. -/
lemma CuspChart.lift (h : CuspChart E e p) (he : e ∈ E) {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hf0 : f z₀ = e) (hfX : ∀ z ∈ ball z₀ R, z ≠ z₀ → f z ∉ E) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ R) ∧ MapsTo F (ball z₀ R) (ball 0 1) ∧
      (∀ z ∈ ball z₀ R, z ≠ z₀ → F z ≠ 0) ∧ (∀ z ∈ ball z₀ R, p (F z) = f z) ∧ F z₀ = 0 := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h.cov.lift_puncture (h.analyticAt h00) h.deriv_ne (by rw [h.zero]; exact fun h => h he)
    (by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with u hu hne using ⟨hu, hne⟩)
    hR hf (by rw [hf0, h.zero]) hfX
  refine ⟨F, h1, fun z hz => ?_, fun z hz hne => (h2 z hz hne).2, h3, h4⟩
  rcases eq_or_ne z z₀ with rfl | hne
  · rw [h4]; exact h00
  · exact (h2 z hz hne).1

lemma CuspChart.hasDerivAt (h : CuspChart E e p) : HasDerivAt p (deriv p 0) 0 :=
  (h.analyticAt h00).differentiableAt.hasDerivAt

/-- Comparison of a chart with a map `f` of the disk that sends `0` to the puncture. -/
lemma CuspChart.compare (h : CuspChart E e p) (he : e ∈ E) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = e) (hfX : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ∉ E) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0) ∧ (∀ z ∈ ball (0 : ℂ) 1, p (F z) = f z) ∧ F 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖z‖) ∧ ‖deriv F 0‖ ≤ 1 ∧ deriv f 0 = deriv p 0 * deriv F 0 := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := h.lift he one_pos hf hf0 hfX
  refine ⟨F, h1, h2, h3, h4, h5, fun z hz => Complex.norm_le_norm_of_mapsTo_ball h1
    (h2.mono_right ball_subset_closedBall) h5 (mem_ball_zero_iff.1 hz), ?_, ?_⟩
  · exact Complex.norm_deriv_le_one_of_mapsTo_ball h1 (by rw [h5]; exact h2.mono_right ball_subset_closedBall) one_pos
  · have h6 : HasDerivAt p (deriv p 0) (F 0) := by rw [h5]; exact h.hasDerivAt
    have h7 := h6.comp 0 (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h8 : p ∘ F =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using h4 z hz
    exact (h7.congr_of_eventuallyEq h8.symm).deriv

/-- Monotonicity: `R_e^{E'} ≤ R_e^E` for `E ⊆ E'`. -/
lemma CuspChart.norm_deriv_le (h : CuspChart E e p) (h' : CuspChart E' e q) (hE : E ⊆ E') (he : e ∈ E) :
    ‖deriv q 0‖ ≤ ‖deriv p 0‖ := by
  obtain ⟨F, -, -, -, -, -, -, h1, h2⟩ := h.compare he h'.diff h'.zero fun z hz hne hm => h'.maps z hz hne (hE hm)
  rw [h2, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma CuspChart.rad_eq (h : CuspChart E e p) (he : e ∈ E) : rad E e = ‖deriv p 0‖ := by
  have hex : ∃ pe, CuspChart E e pe := ⟨p, h⟩
  rw [rad, dite_eq_left hex]
  exact le_antisymm (h.norm_deriv_le hex.choose_spec subset_rfl he) (hex.choose_spec.norm_deriv_le h subset_rfl he)

lemma CuspChart.rad_pos (h : CuspChart E e p) (he : e ∈ E) : 0 < rad E e := by
  rw [h.rad_eq he]; exact norm_pos_iff.2 h.deriv_ne

lemma isCov_id {X : Type*} [TopologicalSpace X] : IsCoveringMap (id : X → X) :=
  isCoveringMap_iff_isCoveringMapOn_univ.2 fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

/-- The chart of the punctured disk; so `CuspChart` is satisfiable. -/
lemma cuspChart_id : CuspChart ({0} ∪ (ball (0 : ℂ) 1)ᶜ) 0 id := by
  have hO : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hc : ({0} ∪ (ball (0 : ℂ) 1)ᶜ)ᶜ = ball (0 : ℂ) 1 \ {0} := by ext; simp [and_comm]
  refine ⟨differentiableOn_id, rfl, by simp, fun t ht h0 => by simpa [h0] using ht, ?_⟩
  rw [hc]
  have hO' : IsOpen ((ball (0 : ℂ) 1 \ {0}).domRestrict id ⁻¹' (ball (0 : ℂ) 1 \ {0})) :=
    hO.preimage continuous_subtype_val
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hO hO' ?_
  have : IsCoveringMap (fun x : (((ball (0 : ℂ) 1 \ {0}).domRestrict id) ⁻¹' (ball (0 : ℂ) 1 \ {0})) => x.1) := by
    let ψ : (((ball (0 : ℂ) 1 \ {0}).domRestrict id) ⁻¹' (ball (0 : ℂ) 1 \ {0})) ≃ₜ (ball (0 : ℂ) 1 \ {0} : Set ℂ) :=
      ⟨⟨fun x => x.1, fun x => ⟨x, x.2⟩, fun _ => rfl, fun _ => rfl⟩, by fun_prop, by fun_prop⟩
    exact (IsCoveringMap.comp_homeomorph_iff (f := id) ψ).2 isCov_id
  exact this

/-! ### The universal covering -/

/-- A holomorphic covering of `X` by the unit disk, in the form used below: it is locally injective and disks lift. -/
structure Univ (X : Set ℂ) (p : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ p (ball 0 1)
  maps : MapsTo p (ball 0 1) X
  deriv_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv p z ≠ 0
  lift : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) X → ∀ a ∈ ball (0 : ℂ) 1,
    ∀ b ∈ ball (0 : ℂ) 1, p b = f a → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      MapsTo F (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, p (F z) = f z) ∧ F a = b

/-- The map of the disk to the right half-plane that sends `0` to `w`. -/
noncomputable def hp (w z : ℂ) : ℂ := (w + conj w * z) / (1 - z)

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hz; simp at hz

lemma hp_zero (w : ℂ) : hp w 0 = w := by simp [hp]

lemma hp_re {w z : ℂ} (hw : 0 < w.re) (hz : ‖z‖ < 1) : 0 < (hp w z).re := by
  have h1 := Complex.normSq_pos.2 (one_sub_ne hz)
  have h2 : (hp w z).re = w.re * (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
    rw [hp, Complex.div_re, ← add_div, Complex.sq_norm, Complex.normSq_apply z]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h2]
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

lemma hasDerivAt_hp (w : ℂ) {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt (hp w) (((2 * w.re : ℝ) : ℂ) / (1 - z) ^ 2) z := by
  have h := (((hasDerivAt_id' z).const_mul (conj w)).const_add w).fun_div ((hasDerivAt_id' z).const_sub 1)
    (one_sub_ne hz)
  refine h.congr_deriv ?_
  rw [← Complex.add_conj]; congr 1; ring

/-- The inverse of `hp w`. -/
noncomputable def hpi (w y : ℂ) : ℂ := (y - w) / (y + conj w)

lemma hpi_den {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : y + conj w ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this; linarith

lemma hpi_lt {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : ‖hpi w y‖ < 1 := by
  rw [hpi, norm_div, div_lt_one (norm_pos_iff.2 (hpi_den hw hy))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos hw hy]

lemma hp_hpi {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : hp w (hpi w y) = y := by
  have h1 := hpi_den hw hy
  have h2 := one_sub_ne (hpi_lt hw hy)
  have h3 : hpi w y * (y + conj w) = y - w := div_mul_cancel₀ _ h1
  rw [hp, div_eq_iff h2]
  linear_combination h3

lemma hpi_hp {w z : ℂ} (hw : 0 < w.re) (hz : ‖z‖ < 1) : hpi w (hp w z) = z := by
  have h1 := hpi_den hw (hp_re hw hz)
  have h2 := one_sub_ne hz
  have h3 : hp w z * (1 - z) = w + conj w * z := div_mul_cancel₀ _ h2
  rw [hpi, div_eq_iff h1]
  linear_combination h3

/-- Lifting to the half-plane through `y ↦ exp (-y)`. -/
lemma punct_lift {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1 \ {0})) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {y : ℂ}
    (hy : Complex.exp (-y) = F a) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-H z) = F z ∧ 0 < (H z).re) ∧
      H a = y := by
  obtain ⟨l, -, hl, hle⟩ := KoebeQuarter.exists_log hF fun z hz => (hm hz).2
  have hF0 : F 0 ≠ 0 := (hm h00).2
  have hFa : F a ≠ 0 := (hm ha).2
  have he : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-(y - (l z - l a))) = F z := fun z hz => by
    rw [show -(y - (l z - l a)) = -y + (l z - l a) by ring, Complex.exp_add, Complex.exp_sub, hy, hle z hz, hle a ha]
    field_simp
  refine ⟨fun z => y - (l z - l a), fun z hz => ((hl z hz).differentiableAt.sub_const _).const_sub _ |>.differentiableWithinAt,
    fun z hz => ⟨he z hz, ?_⟩, by simp⟩
  have h1 := mem_ball_zero_iff.1 (hm hz).1
  rw [← he z hz, Complex.norm_exp, Real.exp_lt_one_iff] at h1
  simpa using h1

/-- The universal covering obtained from a cusp chart. -/
lemma CuspChart.univ (h : CuspChart E e p) {w : ℂ} (hw : 0 < w.re) : Univ Eᶜ fun z => p (Complex.exp (-hp w z)) := by
  have hmaps : MapsTo (fun z => Complex.exp (-hp w z)) (ball 0 1) (ball 0 1 \ {0}) := fun z hz => by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hp_re hw (mem_ball_zero_iff.1 hz)
  have hd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => Complex.exp (-hp w z))
      (Complex.exp (-hp w z) * -(((2 * w.re : ℝ) : ℂ) / (1 - z) ^ 2)) z := fun z hz =>
    (hasDerivAt_hp w (mem_ball_zero_iff.1 hz)).fun_neg.cexp
  have hX : ∀ z ∈ ball (0 : ℂ) 1, p (Complex.exp (-hp w z)) ∉ E := fun z hz => h.maps _ (hmaps hz).1 (hmaps hz).2
  refine ⟨DifferentiableOn.fun_comp (g := p) h.diff
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hmaps hz).1,
    hX, fun z hz => ?_, fun f hf hfX a ha b hb hab => ?_⟩
  · have h1 := HasDerivAt.comp (h₂ := p) (h := fun z => Complex.exp (-hp w z)) z
      (h.analyticAt (hmaps hz).1).differentiableAt.hasDerivAt (hd z hz)
    rw [Function.comp_def] at h1
    rw [h1.deriv]
    have h2 : ((2 * w.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * w.re ≠ 0)
    have h3 := one_sub_ne (mem_ball_zero_iff.1 hz)
    exact mul_ne_zero (h.cov.deriv_ne (hmaps hz) (hX z hz))
      (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.2 (div_ne_zero h2 (pow_ne_zero 2 h3))))
  · obtain ⟨F, h1, h2, h3, h4⟩ := h.cov.lift isOpen_ball (convex_ball 0 1) hf hfX ha (hmaps hb) hab
    obtain ⟨H, h5, h6, h7⟩ := punct_lift h1 h2 ha h4.symm
    refine ⟨fun z => hpi w (H z), (h5.sub_const _).div (h5.add_const _) fun z hz => hpi_den hw (h6 z hz).2,
      fun z hz => mem_ball_zero_iff.2 (hpi_lt hw (h6 z hz).2), fun z hz => ?_, ?_⟩
    · simp only
      rw [hp_hpi hw (h6 z hz).2, (h6 z hz).1, h3 z hz]
    · simp only
      rw [h7, hpi_hp hw (mem_ball_zero_iff.1 hb)]

/-- The chart is onto `ℂ \ E`. -/
lemma CuspChart.surj (h : CuspChart E e p) (hE : IsPathConnected Eᶜ) {v : ℂ} (hv : v ∉ E) :
    ∃ t ∈ ball (0 : ℂ) 1, t ≠ 0 ∧ p t = v := by
  have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, by simp⟩
    rw [mem_ball_zero_iff]; norm_num
  obtain ⟨γ, hγ⟩ := (hE.joinedIn (p (1 / 2)) (h.maps _ h2.1 h2.2) v hv)
  obtain ⟨K, -, hKU, hqK, -⟩ := h.cov.homotopy (A := Unit) (H := fun x => γ x.1) (by fun_prop) (fun x => hγ x.1)
    (f₀ := fun _ => 1 / 2) continuous_const (fun _ => h2) (fun _ => by simp)
  exact ⟨K (1, ()), (hKU _).1, (hKU _).2, by rw [hqK]; simp⟩

lemma isPathConnected_compl (hE : E.Finite) : IsPathConnected Eᶜ :=
  hE.countable.isPathConnected_compl_of_one_lt_rank (by simp)

/-- A universal covering with `p 0` prescribed. -/
lemma CuspChart.exists_univ (h : CuspChart E e p) (hE : IsPathConnected Eᶜ) {v : ℂ} (hv : v ∉ E) :
    ∃ P, Univ Eᶜ P ∧ P 0 = v := by
  obtain ⟨t, ht, ht0, htv⟩ := h.surj hE hv
  have hw : 0 < (-Complex.log t).re := by
    rw [Complex.neg_re, Complex.log_re, neg_pos]
    exact Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht)
  refine ⟨_, h.univ hw, ?_⟩
  simp only [hp_zero, neg_neg]
  rw [Complex.exp_log ht0, htv]

/-! ### The density -/

lemma lam_nonneg (X : Set ℂ) (z : ℂ) : 0 ≤ lam X z :=
  Real.sInf_nonneg (by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity)

lemma lam_bdd (X : Set ℂ) (z : ℂ) : BddBelow {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧ l = 2 / ‖deriv f 0‖} :=
  ⟨0, by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity⟩

/-- Schwarz–Pick for `lam`: holomorphic maps of the disk do not increase the metric. -/
lemma lam_mul_le {X : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) X)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : lam X (f t) * ‖deriv f t‖ ≤ 2 / (1 - ‖t‖ ^ 2) := by
  have ht' := mem_ball_zero_iff.1 ht
  have h1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  rcases eq_or_ne (deriv f t) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; positivity
  have hd : HasDerivAt (fun z => f (mob t z)) (deriv f t * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.comp (h₂ := f) 0 ?_ (hasDerivAt_mob t)
    rw [mob_zero]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have hp := norm_pos_iff.2 h0
  have h2 : lam X (f t) ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) := by
    refine csInf_le (lam_bdd _ _) ⟨fun z => f (mob t z), hf.comp (differentiableOn_mob ht') (mapsTo_mob ht'),
      hm.comp (mapsTo_mob ht'), by simp [mob_zero], ?_, ?_⟩
    · rw [hd.deriv]; exact mul_ne_zero h0 (by exact_mod_cast h1.ne')
    · rw [hd.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]
  calc _ ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) * ‖deriv f t‖ := by gcongr
    _ = _ := by field_simp

lemma lam_nonempty {X : Set ℂ} (hX : IsOpen X) {z : ℂ} (hz : z ∈ X) :
    {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧
      l = 2 / ‖deriv f 0‖}.Nonempty := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hX z hz
  have hd : HasDerivAt (fun w : ℂ => z + ε * w) (ε : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (ε : ℂ)).const_add z
  refine ⟨_, fun w => z + ε * w, by fun_prop, fun w hw => hb ?_, by simp, ?_, rfl⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  · rw [hd.deriv]; exact_mod_cast hε.ne'

/-- `λ_X ≥ λ_Y` for `X ⊆ Y`. -/
lemma lam_anti {X Y : Set ℂ} (hX : IsOpen X) (hXY : X ⊆ Y) {z : ℂ} (hz : z ∈ X) : lam Y z ≤ lam X z :=
  csInf_le_csInf (lam_bdd _ _) (lam_nonempty hX hz)
    (by rintro _ ⟨f, h1, h2, h3, h4, rfl⟩; exact ⟨f, h1, h2.mono_right hXY, h3, h4, rfl⟩)

/-- The universal covering is a local isometry. -/
lemma Univ.lam_mul {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    lam X (P z) * ‖deriv P z‖ = 2 / (1 - ‖z‖ ^ 2) := by
  refine le_antisymm (lam_mul_le h.diff h.maps hz) ?_
  have hp := norm_pos_iff.2 (h.deriv_ne z hz)
  have hz' := mem_ball_zero_iff.1 hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [← div_le_iff₀ hp]
  refine le_csInf (lam_nonempty hX (h.maps hz)) ?_
  rintro _ ⟨f, hf, hm, hf0, hf', rfl⟩
  obtain ⟨F, hF, hFm, hPF, hF0⟩ := h.lift f hf hm 0 h00 z hz hf0.symm
  have h2 := norm_deriv_le_pick hF hFm
  have h3 : deriv f 0 = deriv P z * deriv F 0 := by
    have h6 : HasDerivAt P (deriv P z) (F 0) := by
      rw [hF0]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h7 := h6.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h8 : P ∘ F =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using hPF z hz
    exact (h7.congr_of_eventuallyEq h8.symm).deriv
  rw [hF0] at h2
  have h4 : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hf'
  rw [div_div]
  refine div_le_div_of_nonneg_left (by norm_num) h4 ?_
  rw [h3, norm_mul]
  nlinarith

/-- The cusp charts are local isometries from `|dt| / (|t| log (1/|t|))` to `λ_X |dz|`. -/
theorem CuspChart.lam_mul (h : CuspChart E e p) (hE : IsClosed E) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    lam Eᶜ (p t) * ‖deriv p t‖ = 1 / (‖t‖ * -Real.log ‖t‖) := by
  have hl : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht))
  have hw : (-Complex.log t).re = -Real.log ‖t‖ := by rw [Complex.neg_re, Complex.log_re]
  have hw' : 0 < (-Complex.log t).re := hw ▸ hl
  have h1 := (h.univ hw').lam_mul hE.isOpen_compl h00
  have h2 : Complex.exp (-hp (-Complex.log t) 0) = t := by rw [hp_zero, neg_neg, Complex.exp_log ht0]
  have h3 := (hasDerivAt_hp (-Complex.log t) (z := 0) (by simp)).fun_neg.cexp
  have h4 : HasDerivAt p (deriv p t) (Complex.exp (-hp (-Complex.log t) 0)) := by
    rw [h2]; exact (h.analyticAt ht).differentiableAt.hasDerivAt
  have h5 := HasDerivAt.comp (h₂ := p) (h := fun z => Complex.exp (-hp (-Complex.log t) z)) 0 h4 h3
  rw [Function.comp_def] at h5
  rw [h5.deriv] at h1
  simp only [h2, hw] at h1
  rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  have := norm_pos_iff.2 ht0
  simp at h1
  rw [eq_div_iff (by positivity)]
  linarith

end PartC

section PartD

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 4. Lemma 2.1 -/

/-- Koebe's quarter theorem. -/
theorem quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) :
    ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  intro w hw
  by_contra hcon
  have hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w := fun z hz h => hcon ⟨z, hz, h⟩
  have ha := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hinj h00
  have hw0 : w - f 0 ≠ 0 := sub_ne_zero.2 (hne 0 h00).symm
  have hwz : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz => sub_ne_zero.2 (hne z hz).symm
  set k : ℂ → ℂ := fun z => (w - f z)⁻¹ with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (hf.const_sub w).inv hwz
  have hki : InjOn k (ball 0 1) := fun x hx y hy h => hinj hx hy (sub_right_injective (inv_injective h))
  have h1 := KoebeQuarter.second_coeff hkd hki
  have hk1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt k (deriv f z / (w - f z) ^ 2) z := fun z hz => by
    have := ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_sub w).fun_inv (hwz z hz)
    simpa using this
  have hf' := (hf.deriv isOpen_ball).differentiableAt (ball_mem_nhds _ one_pos)
  have hk2 : deriv (deriv k) 0 = deriv (deriv f) 0 / (w - f 0) ^ 2 + 2 * deriv f 0 ^ 2 / (w - f 0) ^ 3 := by
    have h2 : deriv k =ᶠ[𝓝 0] fun z => deriv f z / (w - f z) ^ 2 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hk1 z hz).deriv
    rw [h2.deriv_eq]
    have h3 := hf'.hasDerivAt.fun_div (((hf.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_sub w).fun_pow 2)
      (pow_ne_zero 2 hw0)
    rw [h3.deriv]; field_simp; ring
  have h4 := KoebeQuarter.second_coeff hf hinj
  rw [hk2, (hk1 0 h00).deriv] at h1
  set A := ‖deriv f 0‖
  set d := ‖w - f 0‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 hw0
  have hA : 0 < A := norm_pos_iff.2 ha
  have h5 : 2 * A ^ 2 / d ^ 3 ≤ 4 * (A / d ^ 2) + 4 * A / d ^ 2 := by
    have h6 := norm_sub_le (deriv (deriv f) 0 / (w - f 0) ^ 2 + 2 * deriv f 0 ^ 2 / (w - f 0) ^ 3)
      (deriv (deriv f) 0 / (w - f 0) ^ 2)
    rw [add_sub_cancel_left] at h6
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat] at h6 h1
    refine h6.trans (add_le_add h1 ?_)
    gcongr
  have h7 : A ≤ 4 * d := by
    have h8 : 2 * A ^ 2 / d ^ 3 * d ^ 3 ≤ (4 * (A / d ^ 2) + 4 * A / d ^ 2) * d ^ 3 := by gcongr
    rw [show (4 * (A / d ^ 2) + 4 * A / d ^ 2) * d ^ 3 = 8 * A * d by field_simp; ring,
      div_mul_cancel₀ _ (by positivity)] at h8
    nlinarith
  have := mem_ball.1 hw
  rw [dist_eq_norm] at this
  linarith

/-- The quarter theorem on an arbitrary disk. -/
theorem quarter' {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hinj : InjOn f (ball a r)) : ball (f a) (r * ‖deriv f a‖ / 4) ⊆ f '' ball a r := by
  have hm : MapsTo (fun z : ℂ => a + r * z) (ball 0 1) (ball a r) := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := quarter (f := fun z => f (a + r * z)) (hf.comp (by fun_prop) hm) (fun x hx y hy h => by
    have := hinj (hm hx) (hm hy) h
    exact mul_left_cancel₀ hr0 (add_left_cancel this))
  have h2 : HasDerivAt (fun z : ℂ => a + r * z) (r : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).const_add a
  have h3 : HasDerivAt f (deriv f a) (a + r * 0) := by
    simpa using (hf.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  have h4 := HasDerivAt.comp (h₂ := f) (0 : ℂ) h3 h2
  rw [Function.comp_def] at h4
  rw [h4.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_zero, add_zero, mul_comm] at h1
  refine h1.trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hm hz, rfl⟩

lemma spacing_nonneg (E : Set ℂ) (e : ℂ) : 0 ≤ spacing E e := infDist_nonneg

lemma diff_nonempty (hE : E.Nontrivial) (e : ℂ) : (E \ {e}).Nonempty := by
  obtain ⟨x, hx, hne⟩ := hE.exists_ne e; exact ⟨x, hx, hne⟩

lemma exists_nearest (hE : E.Finite) (hE' : E.Nontrivial) (e : ℂ) :
    ∃ e' ∈ E, e' ≠ e ∧ spacing E e = ‖e' - e‖ := by
  obtain ⟨x, hx, h⟩ := (hE.sdiff (t := {e})).isCompact.exists_infDist_eq_dist (diff_nonempty hE' e) e
  exact ⟨x, hx.1, hx.2, by rw [spacing, h, dist_comm, dist_eq_norm]⟩

lemma spacing_pos (hE : E.Finite) (hE' : E.Nontrivial) (e : ℂ) : 0 < spacing E e := by
  obtain ⟨x, -, hne, h⟩ := exists_nearest hE hE' e
  rw [h]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)

lemma spacing_le {x : ℂ} (hx : x ∈ E) (hne : x ≠ e) : spacing E e ≤ ‖x - e‖ := by
  rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem ⟨hx, hne⟩

lemma notMem_of_dist {z : ℂ} (hz : z ∈ ball e (spacing E e)) (hne : z ≠ e) : z ∉ E := fun h => by
  have := spacing_le h hne
  rw [mem_ball, dist_eq_norm] at hz; linarith

/-- `C₀`, the cusp radius of `ℂ \ {0, 1}` at `0`. (Its value is `16`.) -/
noncomputable def C₀ : ℝ := rad {0, 1} 0

/-- `u = 1 / (12 C₀)`. -/
noncomputable def u₀ : ℝ := 1 / (12 * C₀)

lemma pair_finite : ({0, 1} : Set ℂ).Finite := by simp
lemma pair_nontrivial : ({0, 1} : Set ℂ).Nontrivial := nontrivial_pair zero_ne_one

/-- Every chart factors, up to an affine map, through the chart of `ℂ \ {0, 1}`. This replaces the normal families
in the proof of Lemma 2.3. -/
lemma CuspChart.normalized (h : CuspChart E e p) (he : e ∈ E) {e' : ℂ} (he' : e' ∈ E) (hne : e' ≠ e)
    {p₀ : ℂ → ℂ} (h₀ : CuspChart {0, 1} 0 p₀) :
    ∃ F : ℂ → ℂ, MapsTo F (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0) ∧ F 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, p z = e + (e' - e) * p₀ (F z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖z‖) ∧ ‖deriv p 0‖ ≤ ‖e' - e‖ * ‖deriv p₀ 0‖ := by
  have hd : e' - e ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨F, -, h2, h3, h4, h5, h6, h7, h8⟩ := h₀.compare (by simp) (f := fun z => (p z - e) / (e' - e))
    ((h.diff.sub_const _).div_const _) (by simp [h.zero]) (fun z hz hz0 hm => by
      rcases hm with h1 | h1
      · rw [div_eq_zero_iff, or_iff_left hd, sub_eq_zero] at h1
        exact h.maps z hz hz0 (h1 ▸ he)
      · rw [mem_singleton_iff, div_eq_one_iff_eq hd, sub_left_inj] at h1
        exact h.maps z hz hz0 (h1 ▸ he'))
  refine ⟨F, h2, h3, h5, fun z hz => ?_, h6, ?_⟩
  · rw [h4 z hz]; field_simp; ring
  · have h9 := ((h.hasDerivAt.sub_const e).div_const (e' - e)).deriv
    rw [h9, div_eq_iff hd] at h8
    rw [h8, norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left h7 (norm_nonneg (deriv p₀ 0)), norm_nonneg (e' - e),
      mul_nonneg (norm_nonneg (deriv p₀ 0)) (norm_nonneg (e' - e))]

/-- The local inverse of the chart on `D(e, s_e)`. -/
lemma CuspChart.exists_inverse (h : CuspChart E e p) (he : e ∈ E) (hs : 0 < spacing E e) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball e (spacing E e)) ∧ MapsTo φ (ball e (spacing E e)) (ball 0 1) ∧
      φ e = 0 ∧ (∀ z ∈ ball e (spacing E e), p (φ z) = z) ∧ ‖deriv φ e‖ = 1 / rad E e ∧
      ∀ z ∈ ball e (spacing E e), ‖φ z‖ ≤ ‖z - e‖ / spacing E e := by
  obtain ⟨φ, h1, h2, -, h3, h4⟩ := h.lift he hs differentiableOn_id rfl fun z hz hne => notMem_of_dist hz hne
  refine ⟨φ, h1, h2, h4, h3, ?_, fun z hz => ?_⟩
  · have h5 : HasDerivAt p (deriv p 0) (φ e) := by rw [h4]; exact h.hasDerivAt
    have h6 := HasDerivAt.comp (h₂ := p) e h5 (h1.differentiableAt (ball_mem_nhds _ hs)).hasDerivAt
    have h7 : p ∘ φ =ᶠ[𝓝 e] id := by filter_upwards [ball_mem_nhds e hs] with z hz using h3 z hz
    have h8 := (h6.congr_of_eventuallyEq h7.symm).unique (hasDerivAt_id e)
    rw [h.rad_eq he, eq_div_iff (norm_pos_iff.2 h.deriv_ne).ne', mul_comm, ← norm_mul, h8, norm_one]
  · have := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 (by rw [h4]; exact h2.mono_right ball_subset_closedBall) hz
    rw [h4, dist_zero_right, dist_eq_norm] at this
    rw [div_mul_eq_mul_div, one_mul] at this; exact this

/-- **Lemma 2.1(a).** -/
theorem lemma_2_1_a (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) (he : e ∈ E) :
    spacing E e ≤ rad E e ∧ rad E e ≤ C₀ * spacing E e := by
  obtain ⟨p, h⟩ := hU.chart E hE hE' e he
  have hs := spacing_pos hE hE' e
  constructor
  · obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := h.exists_inverse he hs
    have h6 := Complex.norm_deriv_le_div_of_mapsTo_ball h1 (by rw [h3]; exact h2.mono_right ball_subset_closedBall) hs
    rw [h5] at h6
    exact (one_div_le_one_div (h.rad_pos he) hs).1 h6
  · obtain ⟨e', he', hne, hs'⟩ := exists_nearest hE hE' e
    obtain ⟨p₀, h₀⟩ := hU.chart {0, 1} pair_finite pair_nontrivial 0 (by simp)
    obtain ⟨F, -, -, -, -, -, h6⟩ := h.normalized he he' hne h₀
    rw [h.rad_eq he, C₀, h₀.rad_eq (by simp), hs', mul_comm]; exact h6

lemma one_le_C₀ (hU : Uniformization) : 1 ≤ C₀ := by
  have h := (lemma_2_1_a hU pair_finite pair_nontrivial (e := 0) (by simp)).1
  obtain ⟨x, hx, hne, hs⟩ := exists_nearest pair_finite pair_nontrivial 0
  rcases hx with rfl | hx
  · exact absurd rfl hne
  · rw [mem_singleton_iff.1 hx] at hs
    rw [hs] at h; simpa [C₀] using h

lemma u₀_pos (hU : Uniformization) : 0 < u₀ := by
  have := one_le_C₀ hU; unfold u₀; positivity

lemma u₀_le (hU : Uniformization) : u₀ ≤ 1 / 12 := by
  have := one_le_C₀ hU
  unfold u₀; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **Lemma 2.1(b)**, for each chart. -/
theorem CuspChart.lemma_2_1_b (h : CuspChart E e p) (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial)
    (he : e ∈ E) : InjOn p (ball 0 u₀) ∧ MapsTo p (ball 0 u₀) (ball e (spacing E e / 3)) := by
  have hs := spacing_pos hE hE' e
  obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := h.exists_inverse he hs
  have hsub : ball e (spacing E e / 3) ⊆ ball e (spacing E e) := ball_subset_ball (by linarith)
  have hinj : InjOn φ (ball e (spacing E e)) := fun x hx y hy hxy => by rw [← h4 x hx, ← h4 y hy, hxy]
  have h6 := quarter' (by linarith) (h1.mono hsub) (hinj.mono hsub)
  have h7 := (lemma_2_1_a hU hE hE' he).2
  have hC := one_le_C₀ hU
  have hR := h.rad_pos he
  have h8 : u₀ ≤ spacing E e / 3 * ‖deriv φ e‖ / 4 := by
    rw [h5, u₀, show spacing E e / 3 * (1 / rad E e) / 4 = spacing E e / (12 * rad E e) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h9 : ∀ x ∈ ball (0 : ℂ) u₀, ∃ z ∈ ball e (spacing E e / 3), φ z = x := fun x hx =>
    h6 (by rw [h3]; exact ball_subset_ball h8 hx)
  constructor
  · intro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := h9 x hx
    obtain ⟨w, hw, rfl⟩ := h9 y hy
    rw [h4 z (hsub hz), h4 w (hsub hw)] at hxy; rw [hxy]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h9 x hx
    rw [h4 z (hsub hz)]; exact hz

/-- **Lemma 2.1(b)**, last clause: the images of `D(0, u)` are pairwise disjoint. -/
theorem lemma_2_1_b_disjoint (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) {e₁ e₂ : ℂ} (h₁ : e₁ ∈ E)
    (h₂ : e₂ ∈ E) (hne : e₁ ≠ e₂) {p₁ p₂ : ℂ → ℂ} (hp₁ : CuspChart E e₁ p₁) (hp₂ : CuspChart E e₂ p₂) :
    Disjoint (p₁ '' ball 0 u₀) (p₂ '' ball 0 u₀) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 := (hp₁.lemma_2_1_b hU hE hE' h₁).2 hx
  have h2 := (hp₂.lemma_2_1_b hU hE hE' h₂).2 hy
  rw [hxy] at h2
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h3 := spacing_le h₂ hne.symm
  have h4 := spacing_le h₁ hne
  rw [norm_sub_rev] at h4
  have h5 := norm_sub_le (p₁ x - e₁) (p₁ x - e₂)
  rw [sub_sub_sub_cancel_left] at h5
  have := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  linarith

/-- **Lemma 2.1(c)** is Hempel's bound [Hem79], quoted by the paper and not used in Sections 2 and 3, here with some constant `C`; Hempel's constant is `Γ(1/4)⁴ / 4π²`.
Only stated here; proved in `MLC/HempelA.lean` (`Gauss.hempel`) from the uniformization theorem. -/
def HempelBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → 1 / (‖z‖ * (C + |Real.log ‖z‖|)) ≤ lam {0, 1}ᶜ z

/-! ## 5. Lemma 2.3 (proved here without normal families) -/

/-- **Lemma 2.3.** -/
theorem lemma_2_3 (hU : Uniformization) {a : ℝ} (ha0 : 0 < a) (ha : a < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ e ∈ E, ∀ p, CuspChart E e p →
      ∀ t : ℂ, ‖t‖ ≤ a → ‖p t - e‖ ≤ C * spacing E e ∧ ∀ e' ∈ E, e' ≠ e → c * ‖e - e'‖ ≤ ‖p t - e'‖ := by
  obtain ⟨p₀, h₀⟩ := hU.chart {0, 1} pair_finite pair_nontrivial 0 (by simp)
  have hsub : closedBall (0 : ℂ) a ⊆ ball 0 1 := closedBall_subset_ball ha
  have hK : IsCompact (closedBall (0 : ℂ) a) := isCompact_closedBall _ _
  have hne : (closedBall (0 : ℂ) a).Nonempty := ⟨0, mem_closedBall_self ha0.le⟩
  have hc := h₀.diff.continuousOn.mono hsub
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMaxOn hne hc.norm
  obtain ⟨y, hy, hym⟩ := hK.exists_isMinOn hne (hc.sub (continuousOn_const (c := (1 : ℂ)))).norm
  have hy1 : 0 < ‖p₀ y - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rcases eq_or_ne y 0 with rfl | h0
    · rw [h₀.zero] at h; exact zero_ne_one h
    · exact h₀.maps y (hsub hy) h0 (by rw [h]; simp)
  refine ⟨max 1 ‖p₀ x‖, ‖p₀ y - 1‖, le_max_left _ _, hy1, fun E hE hE' e he p h t ht => ⟨?_, fun e' he' hne' => ?_⟩⟩
  · obtain ⟨e', he', hne', hs⟩ := exists_nearest hE hE' e
    obtain ⟨F, -, -, -, h4, h5, -⟩ := h.normalized he he' hne' h₀
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub (by simpa using ht)
    have h6 : F t ∈ closedBall (0 : ℂ) a := by simpa using (h5 t ht1).trans ht
    rw [h4 t ht1, add_sub_cancel_left, norm_mul, hs, mul_comm]
    gcongr
    exact (hxm h6).trans (le_max_right _ _)
  · obtain ⟨F, -, -, -, h4, h5, -⟩ := h.normalized he he' hne' h₀
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub (by simpa using ht)
    have h6 : F t ∈ closedBall (0 : ℂ) a := by simpa using (h5 t ht1).trans ht
    rw [h4 t ht1, show e + (e' - e) * p₀ (F t) - e' = (e' - e) * (p₀ (F t) - 1) by ring, norm_mul,
      norm_sub_rev e e', mul_comm]
    gcongr
    exact hym h6

/-! ## 6. The lift of an inclusion; (2.1) -/

lemma cost_nonneg (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (hE' : E'.Finite) (hEE : E ⊆ E') (he : e ∈ E) :
    0 ≤ cost E E' e := by
  obtain ⟨p, h⟩ := hU.chart E hE hEn e he
  obtain ⟨q, h'⟩ := hU.chart E' hE' (hEn.mono hEE) e (hEE he)
  have h1 := h.norm_deriv_le h' hEE he
  refine Real.log_nonneg ?_
  rw [one_le_div (h'.rad_pos (hEE he)), h.rad_eq he, h'.rad_eq (hEE he)]; exact h1

/-- The lift `ι` of the inclusion `ℂ \ E' ⊆ ℂ \ E` to the cusp charts at `e` is `ι t = ζ t exp (-g t)`, `|ζ| = 1`,
`Re g ≥ 0`, and `g 0` is the cost. (The paper rotates the chart so that `ζ = 1`.) -/
theorem CuspChart.exists_incl (h : CuspChart E e p) (h' : CuspChart E' e q) (hEE : E ⊆ E') (he : e ∈ E) :
    ∃ (ζ : ℂ) (g : ℂ → ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (g t).re) ∧
      g 0 = cost E E' e ∧ ∀ t ∈ ball (0 : ℂ) 1, p (ζ * t * Complex.exp (-g t)) = q t := by
  obtain ⟨F, h1, h2, h3, h4, h5, -, -, h8⟩ := h.compare he h'.diff h'.zero fun z hz hne hm => h'.maps z hz hne (hEE hm)
  set k := dslope F 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 h1
  have hFk : ∀ z, F z = z * k z := fun z => by
    have := sub_smul_dslope F 0 z
    simp only [sub_zero, smul_eq_mul, h5] at this
    rw [hk, this]
  have hk0 : k 0 = deriv F 0 := dslope_same F 0
  have hF' : deriv F 0 ≠ 0 := fun h0 => h'.deriv_ne (by rw [h8, h0, mul_zero])
  have hkne : ∀ z ∈ ball (0 : ℂ) 1, k z ≠ 0 := fun z hz h0 => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hF' (hk0 ▸ h0)
    · exact h3 z hz hz0 (by rw [hFk, h0, mul_zero])
  have hk1 : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ 1 := fun z hz => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball h1 (by rw [h5]; exact h2.mono_right ball_subset_closedBall) hz
    simpa using this
  obtain ⟨l, hl0, hl, hle⟩ := KoebeQuarter.exists_log hkd hkne
  have hF0 : 0 < ‖deriv F 0‖ := norm_pos_iff.2 hF'
  have hcost : cost E E' e = -Real.log ‖deriv F 0‖ := by
    have hp := norm_pos_iff.2 h.deriv_ne
    rw [cost, h.rad_eq he, h'.rad_eq (hEE he), h8, norm_mul, ← Real.log_inv]
    congr 1; field_simp
  have hζ : ∀ z ∈ ball (0 : ℂ) 1, deriv F 0 / ‖deriv F 0‖ * Complex.exp (-(cost E E' e - l z)) = k z := fun z hz => by
    have h9 : Complex.exp (-(cost E E' e : ℂ)) = ‖deriv F 0‖ := by
      rw [hcost]; push_cast; rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log hF0]
    have h10 : (‖deriv F 0‖ : ℂ) ≠ 0 := by exact_mod_cast hF0.ne'
    rw [neg_sub, sub_eq_add_neg, Complex.exp_add, h9, hle z hz, hk0]
    field_simp
  refine ⟨deriv F 0 / ‖deriv F 0‖, fun z => cost E E' e - l z, by simp [hF0.ne'],
    fun z hz => ((hl z hz).differentiableAt.const_sub _).differentiableWithinAt, fun z hz => ?_, by simp [hl0],
    fun z hz => ?_⟩
  · have h11 := hk1 z hz
    rw [← hζ z hz, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self hF0.ne', one_mul, Complex.norm_exp,
      Real.exp_le_one_iff] at h11
    simpa using h11
  · rw [mul_right_comm, hζ z hz, mul_comm, ← hFk, h4 z hz]

/-- **Lemma 2.2, (2.1).** -/
theorem lemma_2_2_a (h : CuspChart E e p) (h' : CuspChart E' e q) (hEE : E ⊆ E') (he : e ∈ E) :
    ∃ (ζ : ℂ) (g : ℂ → ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (g t).re) ∧
      g 0 = cost E E' e ∧ (∀ t ∈ ball (0 : ℂ) 1, p (ζ * t * Complex.exp (-g t)) = q t) ∧
      ∀ t : ℂ, ‖t‖ < 1 → ‖g t - cost E E' e‖ ≤ 2 * cost E E' e * ‖t‖ / (1 - ‖t‖) ∧
        ‖deriv g t‖ ≤ 2 * cost E E' e / (1 - ‖t‖) ^ 2 := by
  obtain ⟨ζ, g, h1, h2, h3, h4, h5⟩ := h.exists_incl h' hEE he
  exact ⟨ζ, g, h1, h2, h3, h4, h5, fun t ht => caratheodory h2 h3 h4 ht⟩

/-- The cost is at most the logarithm of the ratio of the spacings, plus `log C₀`. -/
lemma cost_le (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (hE' : E'.Finite) (hEE : E ⊆ E') (he : e ∈ E) :
    cost E E' e ≤ Real.log (C₀ * spacing E e / spacing E' e) := by
  have hEn' := hEn.mono hEE
  have h1 := lemma_2_1_a hU hE hEn he
  have h2 := lemma_2_1_a hU hE' hEn' (hEE he)
  have h3 := spacing_pos hE hEn e
  have h4 := spacing_pos hE' hEn' e
  have : 0 < rad E e := h3.trans_le h1.1
  have : 0 < rad E' e := h4.trans_le h2.1
  refine Real.log_le_log (by positivity) ?_
  have : 0 < C₀ * spacing E e := lt_of_lt_of_le ‹0 < rad E e› h1.2
  gcongr
  · exact h1.2
  · exact h2.1

/-- **Lemma 2.2, second bound of (2.2)** (true for every `e ∈ E`, not only for a nearest point). -/
theorem lemma_2_2_c (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E) {v : ℂ} (hv : v ∉ E) :
    cost E (insert v E) e ≤ Real.log (max 1 (spacing E e / ‖v - e‖)) + Real.log C₀ := by
  have hC := one_le_C₀ hU
  have h1 := cost_le hU hE hEn (hE.insert v) (subset_insert v E) he
  have h3 := spacing_pos hE hEn e
  have hve : 0 < ‖v - e‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hv (h ▸ he))
  have h4 : min (spacing E e) ‖v - e‖ ≤ spacing (insert v E) e := by
    rw [spacing.eq_1 (insert v E), le_infDist (diff_nonempty (hEn.mono (subset_insert v E)) e)]
    rintro x ⟨hx, hne⟩
    rw [dist_comm, dist_eq_norm]
    rcases hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (spacing_le hx hne)
  have h5 : 0 < min (spacing E e) ‖v - e‖ := lt_min h3 hve
  refine h1.trans ?_
  have h6 : C₀ * spacing E e / spacing (insert v E) e ≤ C₀ * max 1 (spacing E e / ‖v - e‖) := by
    rw [mul_div_assoc]
    gcongr
    calc _ ≤ spacing E e / min (spacing E e) ‖v - e‖ := by gcongr
      _ ≤ _ := by
        rcases le_total (spacing E e) ‖v - e‖ with h7 | h7
        · rw [min_eq_left h7, div_self h3.ne']; exact le_max_left _ _
        · rw [min_eq_right h7]; exact le_max_right _ _
  refine (Real.log_le_log (by have := h5.trans_le h4; positivity) h6).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), add_comm]

end PartD

section PartF

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 7. The area comparison: first bound of (2.2) -/

lemma hasFDerivWithinAt_real {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) S z :=
  (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- Change of variables for an injective holomorphic function. -/
lemma lintegral_image_holo {f : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hf : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (hinj : InjOn f S) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in f '' S, g z = ∫⁻ z in S, ENNReal.ofReal (‖deriv f z‖ ^ 2) * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun z hz => hasFDerivWithinAt_real (hf z hz)) hinj g]
  exact lintegral_congr fun z => by rw [abs_det_smulRight]

lemma measurableSet_image_holo {f : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hf : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (hinj : InjOn f S) : MeasurableSet (f '' S) :=
  measurable_image_of_fderivWithin hS (fun z hz => hasFDerivWithinAt_real (hf z hz)) hinj

/-- The band `Y < y < 2 Y`, `y = -log |t|`. -/
def band (Y : ℝ) : Set ℂ := {t | Real.exp (-(2 * Y)) < ‖t‖ ∧ ‖t‖ < Real.exp (-Y)}

lemma isOpen_band (Y : ℝ) : IsOpen (band Y) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The requirements on `Y` in the proof of Lemma 2.2. -/
structure GoodY (Y : ℝ) : Prop where
  pos : 0 < Y
  lt_u : Real.exp (-Y) < u₀
  lt : Real.exp (-Y) < 1 / 8
  small : 24 * Y * Real.exp (-Y) ≤ 1

lemma exists_goodY (hU : Uniformization) : ∃ Y, GoodY Y := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun x : ℝ => 24 * (x ^ 1 * Real.exp (-x))) atTop (𝓝 (24 * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 24
  rw [mul_zero] at h2
  obtain ⟨Y, a, b, c, d⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((h1.eventually_lt_const (u₀_pos hU)).and
    ((h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)).and (h2.eventually_lt_const one_pos)))).exists
  exact ⟨Y, a, b, c, by rw [pow_one, ← mul_assoc] at d; exact d.le⟩

lemma GoodY.two_lt {Y : ℝ} (h : GoodY Y) : 2 < Y := by
  by_contra hc
  have h1 : Real.exp (-2) ≤ Real.exp (-Y) := Real.exp_le_exp.2 (by linarith [not_lt.1 hc])
  have h2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have h3 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h4 : (1 : ℝ) / 8 < (Real.exp 1 ^ 2)⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by positivity) h3
  linarith [h.lt]

lemma band_mem {Y : ℝ} {t : ℂ} (ht : t ∈ band Y) :
    0 < ‖t‖ ∧ t ≠ 0 ∧ Y < -Real.log ‖t‖ ∧ -Real.log ‖t‖ < 2 * Y := by
  have h0 : 0 < ‖t‖ := (Real.exp_pos _).trans ht.1
  refine ⟨h0, norm_pos_iff.1 h0, ?_, ?_⟩
  · have := (Real.log_lt_iff_lt_exp h0).2 ht.2; linarith
  · have := (Real.lt_log_iff_exp_lt h0).2 ht.1; linarith

/-- The ratio of the two densities on the band. -/
lemma band_ratio (h : CuspChart E e p) (h' : CuspChart E' e q) (hc : IsClosed E) (hc' : IsClosed E') (hEE : E ⊆ E')
    (he : e ∈ E) (hκ : 0 ≤ cost E E' e) {Y : ℝ} (hY : GoodY Y) {t : ℂ} (ht : t ∈ band Y) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ lam Eᶜ (q t) = ρ * lam E'ᶜ (q t) ∧ ρ ≤ 1 - min 1 (cost E E' e) / (8 * Y + 2) ∧
      (cost E E' e ≤ 1 → 1 / 4 ≤ ρ) := by
  obtain ⟨ζ, g, hζ, hgd, hgp, -, hpq, hgb⟩ := lemma_2_2_a h h' hEE he
  set κ := cost E E' e
  obtain ⟨ht0, htn, hy1, hy2⟩ := band_mem ht
  have hY2 := hY.two_lt
  have h8 : ‖t‖ < 1 / 8 := ht.2.trans hY.lt
  have ht1 : ‖t‖ < 1 := by linarith
  have htb : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht1
  obtain ⟨hg1, hg2⟩ := hgb t ht1
  set y := -Real.log ‖t‖ with hy
  have hyp : 0 < y := by linarith [hY.pos]
  -- the lift
  set F : ℂ → ℂ := fun t => ζ * t * Complex.exp (-g t) with hF
  have hgt := (hgd.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt
  have hFd : HasDerivAt F (ζ * Complex.exp (-g t) * (1 - t * deriv g t)) t := by
    have := ((hasDerivAt_id' t).const_mul ζ).fun_mul hgt.fun_neg.cexp
    refine this.congr_deriv ?_
    ring
  have hFn : ‖F t‖ = ‖t‖ * Real.exp (-(g t).re) := by
    simp [hF, hζ, Complex.norm_exp]
  have hgp' := hgp t htb
  have hFlt : ‖F t‖ < 1 := by
    rw [hFn]
    have : Real.exp (-(g t).re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hF0 : F t ≠ 0 := mul_ne_zero (mul_ne_zero (norm_pos_iff.1 (by rw [hζ]; norm_num)) htn) (Complex.exp_ne_zero _)
  have hFl : -Real.log ‖F t‖ = y + (g t).re := by
    rw [hFn, Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hqd : deriv q t = deriv p (F t) * (ζ * Complex.exp (-g t) * (1 - t * deriv g t)) := by
    have h1 := HasDerivAt.comp (h₂ := p) t (h.analyticAt (mem_ball_zero_iff.2 hFlt)).differentiableAt.hasDerivAt hFd
    have h2 : p ∘ F =ᶠ[𝓝 t] q := by filter_upwards [isOpen_ball.mem_nhds htb] with z hz using hpq z hz
    exact (h1.congr_of_eventuallyEq h2.symm).deriv
  have hl1 := h.lam_mul hc (mem_ball_zero_iff.2 hFlt) hF0
  have hl2 := h'.lam_mul hc' htb htn
  rw [show p (F t) = q t from hpq t htb, hFl] at hl1
  rw [← hy] at hl2
  have hq0 : 0 < ‖deriv q t‖ := by
    rcases (norm_nonneg (deriv q t)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hl2
      have : 0 < 1 / (‖t‖ * y) := by positivity
      linarith
    · exact h0
  have hyg : 0 < y + (g t).re := by linarith
  have hratio : lam Eᶜ (q t) * ‖deriv q t‖ = ‖1 - t * deriv g t‖ / (‖t‖ * (y + (g t).re)) := by
    rw [hqd, norm_mul, ← mul_assoc, hl1, hFn, norm_mul, norm_mul, hζ, Complex.norm_exp, Complex.neg_re]
    have := Real.exp_pos (-(g t).re)
    field_simp
  -- estimates
  have hb1 : ‖t * deriv g t‖ ≤ 3 * κ * Real.exp (-Y) := by
    rw [norm_mul]
    have h1 : 2 * κ / (1 - ‖t‖) ^ 2 ≤ 3 * κ := by
      rw [div_le_iff₀ (by nlinarith)]
      have : (2 : ℝ) / 3 ≤ (1 - ‖t‖) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ Real.exp (-Y) * (3 * κ) := mul_le_mul ht.2.le (hg2.trans h1) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have hb2 : ‖g t - κ‖ ≤ κ / 3 := by
    refine hg1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb3 := abs_le.1 ((Complex.abs_re_le_norm (g t - κ)).trans hb2)
  simp only [Complex.sub_re, Complex.ofReal_re] at hb3
  have hb4 : ‖1 - t * deriv g t‖ ≤ 1 + 3 * κ * Real.exp (-Y) := by
    have := norm_sub_le (1 : ℂ) (t * deriv g t); rw [norm_one] at this; linarith
  have hb5 : 1 - 3 * κ * Real.exp (-Y) ≤ ‖1 - t * deriv g t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (t * deriv g t); rw [norm_one] at this; linarith
  refine ⟨‖1 - t * deriv g t‖ * y / (y + (g t).re), by positivity, ?_, ?_, fun hκ1 => ?_⟩
  · refine mul_right_cancel₀ hq0.ne' ?_
    rw [hratio, mul_assoc, hl2]
    field_simp
  · have h1 : ‖1 - t * deriv g t‖ * y / (y + (g t).re) ≤ (y + κ / 4) / (y + κ / 2) := by
      rw [div_le_div_iff₀ hyg (by linarith)]
      have h2 : ‖1 - t * deriv g t‖ * y ≤ y + κ / 4 := by
        have h3 : ‖1 - t * deriv g t‖ * y ≤ (1 + 3 * κ * Real.exp (-Y)) * y := by gcongr
        have h4 : 12 * (y * Real.exp (-Y)) ≤ 1 := by
          have : y * Real.exp (-Y) ≤ 2 * Y * Real.exp (-Y) := by gcongr
          linarith [hY.small]
        nlinarith
      have h5 : y + κ / 2 ≤ y + (g t).re := by linarith [hb3.1]
      exact mul_le_mul h2 h5 (by linarith) (by linarith)
    refine h1.trans ?_
    have h6 : (y + κ / 4) / (y + κ / 2) = 1 - (κ / 4) / (y + κ / 2) := by field_simp; ring
    rw [h6]
    have h7 : min 1 κ / (8 * Y + 2) ≤ κ / 4 / (y + κ / 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      rcases le_total 1 κ with h8 | h8
      · rw [min_eq_left h8]
        have : 0 ≤ Y * (κ - 1) := mul_nonneg hY.pos.le (by linarith)
        linarith
      · rw [min_eq_right h8]
        have h9 : κ * y ≤ κ * (2 * Y) := mul_le_mul_of_nonneg_left hy2.le hκ
        have h10 : κ * κ ≤ κ * 1 := mul_le_mul_of_nonneg_left h8 hκ
        linarith
    linarith
  · rw [le_div_iff₀ hyg]
    have h1 : 5 / 8 ≤ ‖1 - t * deriv g t‖ := by
      have : κ * Real.exp (-Y) ≤ 1 * (1 / 8) := mul_le_mul hκ1 hY.lt.le (Real.exp_pos _).le one_pos.le
      linarith
    nlinarith [hb3.2]

/-- The area of the band in the cusp, a lower bound. -/
noncomputable def bandArea (Y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (Real.exp (-Y) * (2 * Y))) ^ 2) * volume (band Y)

lemma bandArea_pos {Y : ℝ} (hY : 0 < Y) : 0 < bandArea Y ∧ bandArea Y ≠ ⊤ := by
  have h1 : 0 < volume (band Y) := by
    refine (isOpen_band Y).measure_pos _ ⟨((Real.exp (-(3 / 2 * Y)) : ℝ) : ℂ), ?_⟩
    simp only [band, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_exp]
    constructor <;> linarith
  have h2 : volume (band Y) ≠ ⊤ :=
    ((measure_mono (t := ball (0 : ℂ) (Real.exp (-Y))) (fun t (ht : t ∈ band Y) =>
      mem_ball_zero_iff.2 ht.2)).trans_lt measure_ball_lt_top).ne
  exact ⟨ENNReal.mul_pos (by simpa using by positivity) h1.ne', ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2⟩

lemma band_subset {Y : ℝ} (hY : GoodY Y) : band Y ⊆ ball 0 u₀ := fun _ ht =>
  mem_ball_zero_iff.2 (ht.2.trans hY.lt_u)

lemma GoodY.sub_one {Y : ℝ} (hY : GoodY Y) : band Y ⊆ ball 0 1 := fun t ht =>
  mem_ball_zero_iff.2 (ht.2.trans (hY.lt.trans (by norm_num)))

lemma bandArea_le (h' : CuspChart E' e q) (hc' : IsClosed E') {Y : ℝ} (hY : GoodY Y) (hinj : InjOn q (band Y)) :
    bandArea Y ≤ ∫⁻ z in q '' band Y, ENNReal.ofReal (lam E'ᶜ z ^ 2) := by
  rw [lintegral_image_holo (isOpen_band Y).measurableSet
    (fun z hz => (h'.analyticAt (hY.sub_one hz)).differentiableAt) hinj, bandArea, ← setLIntegral_const]
  refine setLIntegral_mono' (isOpen_band Y).measurableSet fun t ht => ?_
  obtain ⟨ht0, htn, hy1, hy2⟩ := band_mem ht
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm ‖deriv q t‖, h'.lam_mul hc' (hY.sub_one ht) htn]
  have hY0 := hY.pos
  have h1 : 0 < -Real.log ‖t‖ := by linarith
  have h2 := ht.2
  gcongr

lemma superadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : α → ℝ≥0∞)
    (g : ι → α → ℝ≥0∞) : ∫⁻ a, f a ∂μ + ∑ i ∈ s, ∫⁻ a, g i a ∂μ ≤ ∫⁻ a, (f a + ∑ i ∈ s, g i a) ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    calc _ = ∫⁻ a, g i a ∂μ + (∫⁻ a, f a ∂μ + ∑ i ∈ s, ∫⁻ a, g i a ∂μ) := by abel
      _ ≤ ∫⁻ a, g i a ∂μ + ∫⁻ a, (f a + ∑ i ∈ s, g i a) ∂μ := by gcongr
      _ ≤ ∫⁻ a, (g i a + (f a + ∑ i ∈ s, g i a)) ∂μ := le_lintegral_add _ _
      _ = _ := lintegral_congr fun a => by abel

/-- The area gained in the cusps is at most `2 π`: `∑ c₁ min(1, κ_e) ≤ 2 π`. -/
lemma sum_min_cost (hU : Uniformization) {Y : ℝ} (hY : GoodY Y) (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) {v : ℂ}
    (hv : v ∉ E) :
    ∑ e ∈ E, min 1 (cost E (insert v (E : Set ℂ)) e) / (8 * Y + 2) * (bandArea Y).toReal ≤ 2 * π := by
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  have hEf' : E'.Finite := hEf.insert v
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hEn' := hE.mono hEE
  have hp : ∀ e ∈ E, ∃ p, CuspChart E e p := fun e he => hU.chart E hEf hE e he
  have hq : ∀ e ∈ E, ∃ q, CuspChart E' e q := fun e he => hU.chart E' hEf' hEn' e (hEE he)
  choose! p hp using hp
  choose! q hq using hq
  have hκ : ∀ e ∈ E, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE hEf' hEE he
  set m : ℂ → ℝ := fun e => min 1 (cost E E' e) / (8 * Y + 2) with hm
  have hY0 := hY.pos
  have hm0 : ∀ e ∈ E, 0 ≤ m e ∧ m e ≤ 1 := fun e he => by
    have h1 : 0 ≤ min 1 (cost E E' e) := le_min one_pos.le (hκ e he)
    refine ⟨by positivity, ?_⟩
    rw [hm]; simp only
    rw [div_le_one (by linarith)]
    linarith [min_le_left 1 (cost E E' e)]
  have hinj : ∀ e ∈ E, InjOn (q e) (band Y) := fun e he =>
    ((hq e he).lemma_2_1_b hU hEf' hEn' (hEE he)).1.mono (band_subset hY)
  set A : ℂ → Set ℂ := fun e => q e '' band Y with hA
  have hAm : ∀ e ∈ E, MeasurableSet (A e) := fun e he => measurableSet_image_holo (isOpen_band Y).measurableSet
    (fun z hz => ((hq e he).analyticAt (hY.sub_one hz)).differentiableAt) (hinj e he)
  have hAd : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ z, z ∈ A e₁ → z ∈ A e₂ → e₁ = e₂ := fun e₁ h₁ e₂ h₂ z hz₁ hz₂ => by
    by_contra hne
    exact Set.disjoint_left.1 (lemma_2_1_b_disjoint hU hEf' hEn' (hEE h₁) (hEE h₂) hne (hq _ h₁) (hq _ h₂))
      (image_mono (band_subset hY) hz₁) (image_mono (band_subset hY) hz₂)
  have hAsub : ∀ e ∈ E, A e ⊆ E'ᶜ := fun e he => by
    rintro _ ⟨t, ht, rfl⟩; exact (hq e he).maps t (hY.sub_one ht) (band_mem ht).2.1
  -- pointwise inequality
  have hpt : ∀ z ∈ E'ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) + ∑ e ∈ E, (A e).indicator
      (fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2)) z ≤ ENNReal.ofReal (lam E'ᶜ z ^ 2) := by
    intro z hz
    have hmono : lam (E : Set ℂ)ᶜ z ≤ lam E'ᶜ z := lam_anti hEf'.isClosed.isOpen_compl (compl_subset_compl.2 hEE) hz
    have hl0 := lam_nonneg (E : Set ℂ)ᶜ z
    by_cases hex : ∃ e₀ ∈ E, z ∈ A e₀
    · obtain ⟨e₀, he₀, hz₀⟩ := hex
      rw [Finset.sum_eq_single e₀ (fun e he hne => indicator_of_notMem (fun h => hne (hAd e he e₀ he₀ z h hz₀)) _)
        (fun h => absurd he₀ h), indicator_of_mem hz₀, ← ENNReal.ofReal_mul (hm0 e₀ he₀).1,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (hm0 e₀ he₀).1 (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨t, ht, rfl⟩ := hz₀
      obtain ⟨ρ, h0, h1, h2, -⟩ := band_ratio (hp e₀ he₀) (hq e₀ he₀) hEf.isClosed hEf'.isClosed hEE he₀ (hκ e₀ he₀)
        hY ht
      have h3 : ρ ≤ 1 - m e₀ := h2
      rw [h1, mul_pow]
      have h4 : ρ ^ 2 + m e₀ ≤ 1 := by nlinarith [(hm0 e₀ he₀).1, (hm0 e₀ he₀).2]
      nlinarith [sq_nonneg (lam E'ᶜ (q e₀ t))]
    · push Not at hex
      rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (hex e he) _, add_zero]
      gcongr
  have h1 := superadd (μ := volume.restrict E'ᶜ) E (fun z => ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2))
    (fun e => (A e).indicator fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2))
  have h2 := h1.trans (setLIntegral_mono' hEf'.isClosed.isOpen_compl.measurableSet hpt)
  have h3 : ∫⁻ z in E'ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) = ENNReal.ofReal (2 * π * (E.card - 1)) := by
    rw [← hU.area E hE]
    refine setLIntegral_congr ?_
    have : E'ᶜ = (E : Set ℂ)ᶜ \ {v} := by ext; simp [hE', and_comm]
    rw [this]; exact sdiff_null_ae_eq_self (by simp)
  have h4 : ∫⁻ z in E'ᶜ, ENNReal.ofReal (lam E'ᶜ z ^ 2) = ENNReal.ofReal (2 * π * E.card) := by
    have := hU.area (insert v E) (by rw [Finset.coe_insert]; exact hEn')
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hv] at this
    rw [this]; congr 1; push_cast; ring
  have h5 : ∀ e ∈ E, ENNReal.ofReal (m e) * bandArea Y ≤ ∫⁻ z in E'ᶜ, (A e).indicator
      (fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2)) z := fun e he => by
    rw [setLIntegral_indicator (hAm e he), inter_eq_left.2 (hAsub e he),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact bandArea_le (hq e he) hEf'.isClosed hY (hinj e he)
  have hb := bandArea_pos hY0
  have hcard : (1 : ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_pos.2 (by obtain ⟨x, hx⟩ := hE.nonempty; exact ⟨x, hx⟩)
  have h6 : ENNReal.ofReal (2 * π * (E.card - 1)) + ENNReal.ofReal (∑ e ∈ E, m e * (bandArea Y).toReal) ≤
      ENNReal.ofReal (2 * π * E.card) := by
    rw [← h3, ← h4]
    refine le_trans ?_ h2
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg fun e he => mul_nonneg (hm0 e he).1 ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun e he => ?_
    rw [ENNReal.ofReal_mul (hm0 e he).1, ENNReal.ofReal_toReal hb.2]
    exact h5 e he
  have hs0 : 0 ≤ ∑ e ∈ E, m e * (bandArea Y).toReal :=
    Finset.sum_nonneg fun e he => mul_nonneg (hm0 e he).1 ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add (by have := Real.pi_pos; nlinarith) hs0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  linarith

/-- **Lemma 2.2, first bound of (2.2).** The constant is absolute: independent of `E`, `#E` and `v`. -/
theorem lemma_2_2_b (hU : Uniformization) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (E : Finset ℂ), (E : Set ℂ).Nontrivial → ∀ v ∉ E, ∀ e' ∈ E,
      (∀ x ∈ E, ‖v - e'‖ ≤ ‖v - x‖) → ∑ e ∈ E.erase e', cost E (insert v (E : Set ℂ)) e ≤ C₁ := by
  obtain ⟨Y, hY⟩ := exists_goodY hU
  have hb := bandArea_pos hY.pos
  have hb' : 0 < (bandArea Y).toReal := ENNReal.toReal_pos hb.1.ne' hb.2
  have hY0 := hY.pos
  set M := max 1 (Real.log (2 * C₀)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hC := one_le_C₀ hU
  set c := (bandArea Y).toReal / (8 * Y + 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * π * M / c, by positivity, fun E hE v hv e' he' hnear => ?_⟩
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hκ : ∀ e ∈ E, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE (hEf.insert v) hEE he
  have h1 := sum_min_cost hU hY E hE hv
  have h2 : ∀ e ∈ E.erase e', cost E E' e ≤ M * min 1 (cost E E' e) := fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    have h3 : cost E E' e ≤ Real.log (2 * C₀) := by
      refine (cost_le hU hEf hE (hEf.insert v) hEE he).trans ?_
      have hs := spacing_pos hEf hE e
      have h4 : spacing E e / 2 ≤ spacing E' e := by
        rw [spacing.eq_1 E', le_infDist (diff_nonempty (hE.mono hEE) e)]
        rintro x ⟨hx, hxe⟩
        rw [dist_comm, dist_eq_norm]
        rcases hx with rfl | hx
        · have h5 := spacing_le (e := e) (E := (E : Set ℂ)) he' (Ne.symm hne)
          have h6 := hnear e he
          have h7 := norm_sub_le (x - e) (x - e')
          rw [sub_sub_sub_cancel_left] at h7
          linarith
        · have := spacing_le (e := e) hx hxe; linarith
      refine Real.log_le_log (by have := spacing_pos (hEf.insert v) (hE.mono hEE) e; positivity) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h0 := hκ e he
    rcases le_total 1 (cost E E' e) with h4 | h4
    · rw [min_eq_left h4, mul_one]; exact h3.trans (le_max_right _ _)
    · rw [min_eq_right h4]; nlinarith
  have h3 : ∑ e ∈ E, min 1 (cost E E' e) * c ≤ 2 * π := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) h1
    rw [hc]; ring
  rw [← Finset.sum_mul] at h3
  calc _ ≤ ∑ e ∈ E.erase e', M * min 1 (cost E E' e) := Finset.sum_le_sum h2
    _ ≤ ∑ e ∈ E, M * min 1 (cost E E' e) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun e he _ => mul_nonneg (by linarith) (le_min one_pos.le (hκ e he))
    _ = M * ∑ e ∈ E, min 1 (cost E E' e) := by rw [Finset.mul_sum]
    _ ≤ M * (2 * π / c) := by gcongr; rw [le_div_iff₀ hc0]; exact h3
    _ = _ := by ring

end PartF

end GeneralMultibrot.UnboundedCuspTheory
