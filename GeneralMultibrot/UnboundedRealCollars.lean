/- Degree-d adaptation of Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Collars.lean marked vertex and true real collar movement. -/
module
public import GeneralMultibrot.UnboundedCollarTopology

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a c b : ℝ}

/-- The vertices near the root, [Jas26b, Lemma 15.1 and Section 17.1], as functions of `s = log (μ - 1)`. NEW: all fields are
statements of Lemma 15.1(a), (c) and its proof, for one component; no uniformity in the component is assumed. -/
structure Vert (Z : Cyc C Λ) where
  /-- the vertex `α_i(μ)` to which `w_i` belongs -/
  α : ℤ → ℂ → ℂ
  /-- its limit `W_i(0)` at the root -/
  α₀ : ℤ → ℂ
  /-- `α_{i+h} = α_i`, and the index is modulo `n` -/
  same : ∀ i j, Z.Same i j → α j = α i
  cont : ∀ i, ∀ s : ℂ, s.re < Λ → ContinuousAt (α i) s
  dyn : ∀ i, ∀ s : ℂ, s.re < Λ → f (Z.c s) (α i s) = α (i + 1) s
  /-- the vertices are not in `W` (they form another cycle) -/
  ne_w : ∀ i j, ∀ s : ℂ, s.re < Λ → α i s ≠ Z.w j s
  /-- Lemma 15.1(c), NEW -/
  lim_w : ∀ i, Tendsto (Z.w i) (comap re atBot) (𝓝 (α₀ i))
  lim_α : ∀ i, Tendsto (α i) (comap re atBot) (𝓝 (α₀ i))
  /-- different vertices stay apart at the root -/
  ne₀ : ∀ i j, ¬ Z.Same i j → α₀ i ≠ α₀ j
  /-- proof of Lemma 15.1: for `μ` near `1` the fixed points of the return near a vertex are the vertex and points of `W`, NEW -/
  fix : ∀ i, ∃ ε > 0, ∀ᶠ s in comap re atBot, ∀ z ∈ ball (α₀ i) ε, (f (Z.c s))^[Z.n] z = z → z = α i s ∨ ∃ j, z = Z.w j s

namespace Vert
variable (A : Vert Z)

lemma iter_α (hs : s.re < Λ) (i : ℤ) (l : ℕ) : (f (Z.c s))^[l] (A.α i s) = A.α (i + l) s := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, A.dyn _ s hs]; push_cast; ring_nf

lemma fixed (hs : s.re < Λ) (i : ℤ) : (f (Z.c s))^[Z.n] (A.α i s) = A.α i s := by
  rw [A.iter_α hs, A.same i (i + Z.n) ⟨0, by simp⟩]

end Vert

lemma continuous_X₀_line {lam : ℝ} (hlam : 0 < lam) : Continuous fun χ : ℝ => X₀ (χ + lam * I) := by
  rw [continuous_iff_continuousAt]
  intro χ
  have h1 : 0 < ((χ : ℂ) + lam * I).im := by simpa using hlam
  have h2 : ContinuousAt X₀ ((χ : ℂ) + lam * I) := (hasDerivAt_X₀ h1).continuousAt
  have h3 : ContinuousAt (fun χ : ℝ => (χ : ℂ) + lam * I) χ :=
    (continuous_ofReal.add continuous_const).continuousAt
  exact ContinuousAt.comp_of_eq h2 h3 rfl

/-- the arcs move continuously -/
lemma curve_usc {s₀ : ℂ} (hs₀ : s₀.re < Λ) (i : ℤ) {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 s₀, Z.curve i s lam ⊆ thickening η (Z.curve i s₀ lam) := by
  have hre : ∀ᶠ s : ℂ in 𝓝 s₀, s.re < Λ := (isOpen_lt continuous_re continuous_const).mem_nhds hs₀
  have hw : ∀ j, ContinuousAt (Z.w j) s₀ := fun j => (Z.w_diff j s₀ hs₀).continuousAt
  have hδ : ∀ j, ContinuousAt (Z.δ j) s₀ := fun j => (δ_diff hs₀ j).continuousAt
  have key : ∀ m ∈ Finset.range Z.k, ∀ᶠ s in 𝓝 s₀, ∀ χ ∈ Icc (0 : ℝ) (2 * π),
      dist (Z.w (i + (m : ℤ) * Z.h) s + Z.δ (i + (m : ℤ) * Z.h) s * Z.arc (i + (m : ℤ) * Z.h) s (χ + lam * I))
        (Z.w (i + (m : ℤ) * Z.h) s₀ + Z.δ (i + (m : ℤ) * Z.h) s₀ * Z.arc (i + (m : ℤ) * Z.h) s₀ (χ + lam * I)) < η := by
    intro m _
    set j := i + (m : ℤ) * Z.h
    have harc : ∀ (s : ℂ) (χ : ℝ), Z.arc j s (χ + lam * I) = X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
        (Z.δ (j + Z.h) s / Z.δ j s - 1) * X₀ (lam * I) := fun s χ => by simp [arc]
    have hX := continuous_X₀_line hlam
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun χ _ => ?_
    have hg : ContinuousAt (fun p : ℂ × ℝ => Z.w j p.1 + Z.δ j p.1 * Z.arc j p.1 (p.2 + lam * I)) (s₀, χ) := by
      simp only [harc]
      have f1 : ContinuousAt (fun p : ℂ × ℝ => p.1) (s₀, χ) := continuousAt_fst
      have g1 : ContinuousAt (fun p : ℂ × ℝ => Z.w j p.1) (s₀, χ) := (hw j).comp_of_eq f1 rfl
      have g2 : ContinuousAt (fun p : ℂ × ℝ => Z.δ j p.1) (s₀, χ) := (hδ j).comp_of_eq f1 rfl
      have g3 : ContinuousAt (fun p : ℂ × ℝ => Z.δ (j + Z.h) p.1) (s₀, χ) := (hδ (j + Z.h)).comp_of_eq f1 rfl
      have g4 : ContinuousAt (fun p : ℂ × ℝ => X₀ (p.2 + lam * I)) (s₀, χ) := (hX.comp continuous_snd).continuousAt
      have g5 : ContinuousAt (fun p : ℂ × ℝ => ((p.2 / (2 * π) : ℝ) : ℂ)) (s₀, χ) := by fun_prop
      exact g1.add (g2.mul (g4.add ((g5.mul ((g3.div g2 (δ_ne hs₀ j)).sub continuousAt_const)).mul continuousAt_const)))
    have hg2 : ContinuousAt (fun p : ℂ × ℝ => Z.w j s₀ + Z.δ j s₀ * Z.arc j s₀ (p.2 + lam * I)) (s₀, χ) := by
      have h1 : ContinuousAt (fun p : ℂ × ℝ => ((s₀, p.2) : ℂ × ℝ)) (s₀, χ) := by fun_prop
      exact ContinuousAt.comp_of_eq (f := fun p : ℂ × ℝ => ((s₀, p.2) : ℂ × ℝ)) hg h1 rfl
    have h2 := (hg.dist hg2).eventually_lt (continuousAt_const (y := η)) (by simpa using hη)
    simpa using h2
  filter_upwards [hre, (Filter.eventually_all_finset _).2 key] with s hs h z hz
  rw [curve_eq_arcs hs] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨m, hm, χ, hχ, rfl⟩ := hz
  refine mem_thickening_iff.2 ⟨_, ?_, h m hm χ hχ⟩
  rw [curve_eq_arcs hs₀]
  simp only [mem_iUnion, exists_prop]
  exact ⟨m, hm, χ, hχ, rfl⟩

lemma par_cont_s {s₀ : ℂ} (hs₀ : s₀.re < Λ) (i : ℤ) (ω : ℂ) : ContinuousAt (fun s => Z.par i s ω) s₀ := by
  have hw : ∀ j, ContinuousAt (Z.w j) s₀ := fun j => (Z.w_diff j s₀ hs₀).continuousAt
  have hδ : ∀ j, ContinuousAt (Z.δ j) s₀ := fun j => (δ_diff hs₀ j).continuousAt
  unfold par arc
  exact (hw _).add ((hδ _).mul (continuousAt_const.add ((continuousAt_const.mul (((hδ _).div (hδ _) (δ_ne hs₀ _)).sub
    continuousAt_const)).mul continuousAt_const)))

namespace Vert
variable (A : Vert Z)

lemma neBot_re : (comap re atBot : Filter ℂ).NeBot :=
  comap_neBot fun t ht => by
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
    exact ⟨(r : ℂ), hr _ (by simp)⟩

lemma α₀_same {i j : ℤ} (h : Z.Same i j) : A.α₀ j = A.α₀ i := by
  have := neBot_re
  exact tendsto_nhds_unique (A.lim_α j) (A.same i j h ▸ A.lim_α i)

include A in
lemma δ_lim (i : ℤ) : Tendsto (Z.δ i) (comap re atBot) (𝓝 0) := by
  have := (A.lim_w (i + Z.h)).sub (A.lim_w i)
  rwa [A.α₀_same (i := i) (j := i + Z.h) ⟨1, by simp⟩, sub_self] at this

/-- the curves shrink to the vertex at the root -/
lemma curve_lim (i : ℤ) {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in comap re atBot, Z.curve i s lam ⊆ closedBall (A.α₀ i) η := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := lam) (b := lam) (B := 2 * π) hlam hpi.le
  have key : ∀ m ∈ Finset.range Z.k, ∀ᶠ s in comap re atBot, ‖Z.w (i + (m : ℤ) * Z.h) s - A.α₀ i‖ ≤ η / 2 ∧
      ‖Z.δ (i + (m : ℤ) * Z.h) s‖ ≤ η / (6 * K) ∧ ‖Z.δ (i + (m : ℤ) * Z.h + Z.h) s‖ ≤ η / (6 * K) := by
    intro m _
    have h1 := A.lim_w (i + (m : ℤ) * Z.h)
    rw [A.α₀_same (Same.shift i m)] at h1
    have h2 := (Metric.tendsto_nhds.1 h1 (η / 2) (by positivity))
    have h3 := (Metric.tendsto_nhds.1 (A.δ_lim (i + (m : ℤ) * Z.h)) (η / (6 * K)) (by positivity))
    have h4 := (Metric.tendsto_nhds.1 (A.δ_lim (i + (m : ℤ) * Z.h + Z.h)) (η / (6 * K)) (by positivity))
    filter_upwards [h2, h3, h4] with s h2 h3 h4
    rw [dist_eq_norm_sub] at h2
    rw [dist_zero_right] at h3 h4
    exact ⟨h2.le, h3.le, h4.le⟩
  have hre : ∀ᶠ s : ℂ in comap re atBot, s.re < Λ := tendsto_comap.eventually_lt_atBot Λ
  filter_upwards [hre, (Filter.eventually_all_finset _).2 key] with s hs h z hz
  rw [curve_eq_arcs hs] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨m, hm, χ, hχ, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := h m hm
  set j := i + (m : ℤ) * Z.h
  have e : Z.δ j s * Z.arc j s (χ + lam * I) = Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I)) - ((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)) := by
    have h0 := δ_ne (Z := Z) hs j
    have : Z.arc j s (χ + lam * I) = X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
        (Z.δ (j + Z.h) s / Z.δ j s - 1) * X₀ (lam * I) := by simp [arc]
    have h5 : Z.δ j s * (Z.δ (j + Z.h) s / Z.δ j s - 1) = Z.δ (j + Z.h) s - Z.δ j s := by field_simp
    rw [this]; linear_combination ((χ / (2 * π) : ℝ) : ℂ) * X₀ (lam * I) * h5
  have b1 : ‖X₀ (χ + lam * I)‖ ≤ K := HK _ (by simp) (by simp) (by simpa [abs_of_nonneg hχ.1] using hχ.2)
  have b2 : ‖X₀ (lam * I)‖ ≤ K := HK _ (by simp) (by simp) (by simpa using hpi.le)
  have b3 : ‖((χ / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg hχ.1 hpi.le), div_le_one hpi]; exact hχ.2
  have c1 : ‖Z.δ j s * X₀ (χ + lam * I)‖ ≤ η / 6 := by
    rw [norm_mul]
    calc _ ≤ η / (6 * K) * K := by gcongr
      _ = _ := by field_simp
  have c2 : ‖((χ / (2 * π) : ℝ) : ℂ) * (Z.δ (j + Z.h) s * X₀ (lam * I))‖ ≤ η / 6 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (η / (6 * K) * K) := by gcongr
      _ = _ := by field_simp
  have c3 : ‖((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I))‖ ≤ η / 6 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (η / (6 * K) * K) := by gcongr
      _ = _ := by field_simp
  rw [mem_closedBall_iff_norm]
  simp only
  rw [e, add_sub_right_comm]
  have d1 := norm_add_le (Z.w j s - A.α₀ i) (Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I)) - ((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)))
  have d2 := norm_sub_le (Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I))) (((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)))
  have d3 := norm_add_le (Z.δ j s * X₀ (χ + lam * I)) (((χ / (2 * π) : ℝ) : ℂ) * (Z.δ (j + Z.h) s * X₀ (lam * I)))
  linarith

/-- being inside is constant along the real multipliers -/
lemma inside_const (hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b) (i j : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b)
    {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (h : A.α j (s - τ₀) ∈ Z.inside i (s - τ₀) lam) :
    A.α j (s - τ₁) ∈ Z.inside i (s - τ₁) lam := by
  have h0 := hG 0 le_rfl
  have hlam : 0 < lam := h0.a_pos.trans (h0.ac.trans_le hl.1)
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, h0.ac], hl.2⟩
  let T := Ici (0 : ℝ)
  let σ : T → ℂ := fun t => s - (t : ℝ)
  have hσ : Continuous σ := by fun_prop
  have hσΛ : ∀ t : T, (σ t).re < Λ := fun t => (hG t t.2).hs
  let S : Set T := {t | A.α j (σ t) ∈ Z.inside i (σ t) lam}
  have hoff : ∀ t : T, A.α j (σ t) ∉ Z.curve i (σ t) lam := fun t => (hG t t.2).fixed_off i hl (A.fixed (hσΛ t) j)
  have hα : ∀ t : T, ContinuousAt (fun t => A.α j (σ t)) t := fun t =>
    ContinuousAt.comp_of_eq (A.cont j _ (hσΛ t)) hσ.continuousAt rfl
  have hp : ∀ (ω : ℂ) (t : T), ContinuousAt (fun t => Z.par i (σ t) ω) t := fun ω t =>
    ContinuousAt.comp_of_eq (par_cont_s (hσΛ t) i ω) hσ.continuousAt rfl
  have hΓ : ∀ t : T, ∀ η > 0, ∀ᶠ t' in 𝓝 t, Z.curve i (σ t') lam ⊆ thickening η (Z.curve i (σ t) lam) := fun t η hη =>
    hσ.continuousAt.eventually (curve_usc (hσΛ t) i hlam hη)
  have hup : (b * I : ℂ).im ∈ Ioc lam b := by simpa using hlb
  have hdn : (a * I : ℂ).im ∈ Ico a lam := by simpa using h0.ac.trans_le hl.1
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht => by
    have h1 := (hG t t.2).in_joined i hl hlb ht (hoff t) hup
    filter_upwards [joined_stable ((hG t t.2).isCompact_curve i hl') (hα t) (hp (b * I) t) (hΓ t) (hoff t) h1] with t' h2
    exact fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h2.2
      ((hG t' t'.2).up_in i hl hlb hup) (mem_connectedComponentIn h2.1)
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have h1 := (hG t t.2).out_joined i hl hlb ht hdn
    filter_upwards [joined_stable ((hG t t.2).isCompact_curve i hl') (hα t) (hp (a * I) t) (hΓ t) (hoff t) h1] with t' h2 h3
    exact (hG t' t'.2).dn_out i hl hdn (fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn h2.1) h3 h2.2)
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ici
  have huniv : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨τ₀, hτ₀⟩, h⟩
  have h2 : (⟨τ₁, hτ₁⟩ : T) ∈ S := by rw [huniv]; trivial
  exact h2

/-- **Lemma 17.1(a)**: the vertex of the curve is inside, and no other vertex is. -/
theorem α_inside_iff (hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b) (i j : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) :
    A.α j s ∈ Z.inside i s lam ↔ Z.Same i j := by
  have h0 := hG 0 le_rfl
  have hlam : 0 < lam := h0.a_pos.trans (h0.ac.trans_le hl.1)
  have hlim : Tendsto (fun τ : ℝ => s - τ) atTop (comap re atBot) := by
    rw [tendsto_comap_iff]
    have : re ∘ (fun τ : ℝ => s - τ) = fun τ : ℝ => s.re - τ := by funext τ; simp
    rw [this]
    exact tendsto_atBot_mono (fun τ => le_rfl) (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
  have hback : ∀ τ : ℝ, 0 ≤ τ → (A.α j (s - τ) ∈ Z.inside i (s - τ) lam ↔ A.α j s ∈ Z.inside i s lam) := fun τ hτ => by
    constructor
    · intro h; simpa using A.inside_const hG i j hl hlb hτ (le_refl 0) h
    · intro h; exact A.inside_const hG i j hl hlb (le_refl 0) hτ (by simpa using h)
  constructor
  · intro h
    by_contra hij
    -- far away the other vertex is outside
    have hd : 0 < ‖A.α₀ j - A.α₀ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (A.ne₀ i j hij).symm)
    have h1 := hlim.eventually ((A.curve_lim i hlam (half_pos hd)).and
      (Metric.tendsto_nhds.1 (A.lim_α j) _ (half_pos hd)))
    obtain ⟨T, hT⟩ := eventually_atTop.1 h1
    obtain ⟨h2, h3⟩ := hT (max T 0) (le_max_left _ _)
    have h4 := fill_ball h2 ((hback _ (le_max_right _ _)).2 h)
    rw [mem_closedBall_iff_norm] at h4
    rw [dist_eq_norm_sub] at h3
    have := norm_sub_le (A.α j (s - (max T 0 : ℝ)) - A.α₀ i) (A.α j (s - (max T 0 : ℝ)) - A.α₀ j)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  · intro hij
    classical
    obtain ⟨ε, hε, hfix⟩ := A.fix i
    -- the points of `W` at other vertices stay away
    have hw : ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → ∃ e > 0, ∀ᶠ s in comap re atBot, Z.w (j' : ℤ) s ∉ closedBall (A.α₀ i) e := by
      intro j' _ hj'
      have hd : 0 < ‖A.α₀ j' - A.α₀ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (A.ne₀ i j' hj').symm)
      refine ⟨_, half_pos hd, ?_⟩
      filter_upwards [Metric.tendsto_nhds.1 (A.lim_w j') _ (half_pos hd)] with s h3 h4
      rw [mem_closedBall_iff_norm] at h4
      rw [dist_eq_norm_sub] at h3
      have := norm_sub_le (Z.w j' s - A.α₀ i) (Z.w j' s - A.α₀ j')
      rw [sub_sub_sub_cancel_left] at this
      linarith
    choose! e he hev using hw
    obtain ⟨η, hη, hηε, hηe⟩ : ∃ η > 0, η < ε ∧ ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → η ≤ e j' := by
      have hne : (Finset.range Z.n).Nonempty := ⟨0, Finset.mem_range.2 Z.n_pos⟩
      obtain ⟨j₁, hj₁, hmin⟩ := Finset.exists_min_image (Finset.range Z.n) (fun j' => if Z.Same i j' then 1 else e j') hne
      refine ⟨min (ε / 2) (if Z.Same i j₁ then 1 else e j₁), lt_min (by positivity) ?_, (min_le_left _ _).trans_lt (by linarith),
        fun j' hj' hns => (min_le_right _ _).trans ?_⟩
      · split_ifs with h
        · exact one_pos
        · exact he j₁ hj₁ h
      · have := hmin j' hj'
        simp only [ite_eq_right hns] at this
        exact this
    have hall : ∀ᶠ s in comap re atBot, ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → Z.w (j' : ℤ) s ∉ closedBall (A.α₀ i) (e j') := by
      rw [Filter.eventually_all_finset]
      intro j' hj'
      by_cases h : Z.Same i j'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [hev j' hj' h] with s h1 _ using h1
    have h1 := hlim.eventually ((A.curve_lim i hlam hη).and (hfix.and hall))
    obtain ⟨T, hT⟩ := eventually_atTop.1 h1
    obtain ⟨h2, h3, h4⟩ := hT (max T 0) (le_max_left _ _)
    have hτ : (0 : ℝ) ≤ max T 0 := le_max_right _ _
    refine (hback _ hτ).1 ?_
    obtain ⟨p, hp1, hp2⟩ := (hG _ hτ).exists_fixed i hl hlb
    have hp3 := fill_ball h2 hp1
    rcases h3 p (closedBall_subset_ball hηε hp3) hp2 with h5 | ⟨j', h5⟩
    · rw [A.same i j hij, ← h5]; exact hp1
    · exfalso
      obtain ⟨m, hm, hd⟩ := Cyc.exists_phase Z j' 0
      rw [zero_add] at hd
      rw [w_congr hd] at h5
      by_cases h : Z.Same i m
      · exact (hG _ hτ).w_out i hl h (h5 ▸ hp1)
      · exact h4 m (Finset.mem_range.2 hm) h (closedBall_subset_closedBall (hηe m (Finset.mem_range.2 hm) h) (h5 ▸ hp3))

end Vert

/-- What Section 17.2 gives at one real multiplier. -/
structure Collars (A : Vert Z) (s : ℂ) (a c b : ℝ) : Prop where
  good : Good Z s a c b
  /-- the vertices are inside their own curves and no others -/
  α_iff : ∀ (i j : ℤ) (lam : ℝ), lam ∈ Icc c b → lam < b → (A.α j s ∈ Z.inside i s lam ↔ Z.Same i j)

/-- **Lemma 17.1, existence of the cutoffs**: they do not depend on the component. -/
theorem collars_eventually (hC : 0 < C) (hS : Schottky) {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∀ᶠ x in lim C Λ, (∃ κ : ℝ, 0 < κ ∧ exp x.2.1 = -κ) → ∀ A : Vert x.1, Collars A x.2.1 a c b := by
  obtain ⟨N, r, H⟩ := eventually_lim.1 (good_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  refine eventually_lim.2 ⟨N, r, fun Z s i hk hs hreal A => ?_⟩
  obtain ⟨κ, hκ, hκe⟩ := hreal
  simp only at hκe ⊢
  have hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b := fun τ hτ => by
    refine H Z (s - τ) i hk (by simp; linarith) ⟨κ * Real.exp (-τ), by positivity, ?_⟩
    simp only
    rw [sub_eq_add_neg, exp_add, hκe]; push_cast; ring
  exact ⟨by simpa using hG 0 le_rfl, fun i j lam hl hlb => A.α_inside_iff hG i j hl hlb⟩

namespace Collars
variable {A : Vert Z} (K : Collars A s a c b)
include K

/-- the collar at one vertex is outside the curves at the others -/
lemma other_out {i j : ℤ} (hij : ¬ Z.Same i j) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {ω : ℂ} (hω : ω.im ∈ Icc a b) :
    Z.par j s ω ∉ Z.inside i s lam := by
  intro h
  have G := K.good
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, G.ac], hl.2⟩
  have hoff : Z.par j s '' {ω | ω.im ∈ Icc a b} ⊆ (Z.curve i s lam)ᶜ := by
    rintro _ ⟨ω', hω', rfl⟩ h'
    exact hij (G.level_unique hω' hl' h').2.symm
  have h1 := fill_conn (G.band_conn j ordConnected_Icc Subset.rfl) hoff (mem_image_of_mem _ hω) h
  have h2 : Z.curve j s lam ⊆ fill (Z.curve i s lam) := by
    rintro _ ⟨ω', hω', rfl⟩
    exact h1 (mem_image_of_mem _ (by change ω'.im ∈ Icc a b; rwa [hω']))
  exact hij ((K.α_iff i j lam hl hlb).1 (fill_mono h2 ((K.α_iff j j lam hl hlb).2 (Same.refl j))))

/-- **Lemma 17.1(a)**: the closed insides contain no point of `W` -/
theorem w_notMem (i j : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) : Z.w j s ∉ Z.inside i s lam := by
  have G := K.good
  by_cases hij : Z.Same i j
  · exact G.w_out i hl hij
  · intro hin
    obtain ⟨S, hS, hwS, ⟨ω', hω'S, h1, h2⟩, h3⟩ := G.low j
    have hS' : S ⊆ (Z.curve i s lam)ᶜ := fun z hz ⟨ω₁, h4, h5⟩ => h3 i ω₁ (by rwa [h4]) (h5 ▸ hz)
    exact K.other_out hij hl hlb ⟨h1, by linarith [G.cb]⟩ (fill_conn hS hS' hwS hin hω'S)

/-- **Lemma 17.1(a)**: the closed insides at different vertices are disjoint -/
theorem disjoint {i j : ℤ} (hij : ¬ Z.Same i j) {lam lam' : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) (hl' : lam' ∈ Icc c b)
    (hlb' : lam' < b) : Disjoint (Z.inside i s lam) (Z.inside j s lam') := by
  have G := K.good
  have hac := G.ac
  have hji : ¬ Z.Same j i := fun h => hij h.symm
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 : z ∉ Z.curve j s lam' := by
    rintro ⟨ω, hω, rfl⟩
    exact K.other_out hij hl hlb ⟨by linarith [hω, hl'.1], by linarith [hl'.2]⟩ hz
  have h2 : connectedComponentIn (Z.curve j s lam')ᶜ z ⊆ fill (Z.curve j s lam') :=
    fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn h1) hz'
  have h3 : connectedComponentIn (Z.curve j s lam')ᶜ z ⊆ (Z.curve i s lam)ᶜ := by
    rintro y hy ⟨ω, hω, rfl⟩
    exact K.other_out hji hl' hlb' ⟨by linarith [hω, hl.1], by linarith [hl.2]⟩ (h2 hy)
  have h4 := fill_conn isPreconnected_connectedComponentIn h3 (mem_connectedComponentIn h1) hz
  obtain ⟨p, ⟨ω, hω, rfl⟩, hp2⟩ := exists_frontier (G.isCompact_curve j ⟨by linarith [hl'.1], hl'.2⟩).isClosed
    (Good.curve_nonempty j s lam') h1
  refine K.other_out hij hl hlb ⟨by linarith [hω, hl'.1], by linarith [hl'.2]⟩ ?_
  exact closure_minimal h4 (isClosed_fill (G.isCompact_curve i ⟨by linarith [hl.1], hl.2⟩).isClosed) hp2

omit K in
/-- **Lemma 17.1(a)**: the curves of higher levels lie inside -/
theorem _root_.GeneralMultibrot.UnboundedNearRoot.Cyc.Good.higher (G : Good Z s a c b) (i : ℤ) {lam lam' : ℝ} (hl : lam ∈ Icc c b) (h : lam < lam')
    (hb : lam' ≤ b) : Z.curve i s lam' ⊆ Z.inside i s lam ∧ Z.inside i s lam' ⊆ Z.inside i s lam := by
  have h1 : Z.curve i s lam' ⊆ Z.inside i s lam := by
    rintro _ ⟨ω, hω, rfl⟩
    exact G.up_in i hl (by linarith) ⟨by linarith, by linarith⟩
  exact ⟨h1, fill_mono h1⟩

omit K in
/-- **Lemma 17.1(a)**: the curves of lower levels lie outside -/
theorem _root_.GeneralMultibrot.UnboundedNearRoot.Cyc.Good.lower (G : Good Z s a c b) (i : ℤ) {lam lam' : ℝ} (hl : lam ∈ Icc c b) (h : lam' < lam)
    (ha : a ≤ lam') : Disjoint (Z.curve i s lam') (Z.inside i s lam) := by
  rw [Set.disjoint_left]
  rintro _ ⟨ω, hω, rfl⟩
  exact G.dn_out i hl ⟨by linarith, by linarith⟩

omit K in
/-- the region between two curves is the collar; this replaces the invariance of domain in the proof of Proposition 17.9(a) -/
theorem _root_.GeneralMultibrot.UnboundedNearRoot.Cyc.Good.between (G : Good Z s a c b) (i : ℤ) {l₁ l₂ : ℝ} (h1 : l₁ ∈ Icc c b) (h12 : l₁ < l₂) (h2 : l₂ < b)
    {z : ℂ} (hz : z ∈ Z.inside i s l₁) (hz' : z ∉ Z.inside i s l₂) : ∃ lam ∈ Icc l₁ l₂, z ∈ Z.curve i s lam := by
  by_contra hcon
  push Not at hcon
  have hac := G.ac
  have h2' : l₂ ∈ Icc c b := ⟨by linarith [h1.1], h2.le⟩
  set B := Z.par i s '' {ω | ω.im ∈ Icc l₁ l₂}
  have hzB : z ∉ B := by rintro ⟨ω, hω, rfl⟩; exact hcon ω.im hω ⟨ω, rfl, rfl⟩
  have hsub : ∀ l ∈ Icc l₁ l₂, Z.curve i s l ⊆ B := fun l hl => by
    rintro _ ⟨ω, hω, rfl⟩; exact mem_image_of_mem _ (by change ω.im ∈ Icc l₁ l₂; rwa [hω])
  have hBc : IsCompact B := by
    have e : B = Z.par i s '' ({ω | ω.im ∈ Icc l₁ l₂} ∩ {ω | ω.re ∈ Icc 0 (2 * π * Z.k)}) := by
      refine Subset.antisymm ?_ (image_mono inter_subset_left)
      rintro _ ⟨ω, hω, rfl⟩
      obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red_k Z 0 ω
      rw [zero_add] at hre
      rw [par_period']
      exact mem_image_of_mem _ ⟨by change ω₁.im ∈ Icc l₁ l₂; rw [him]; exact hω, hre.1, hre.2.le⟩
    rw [e]
    refine IsCompact.image_of_continuousOn ?_ ((G.cont i).mono fun ω h => ⟨by linarith [h.1.1, h1.1], by linarith [h.1.2]⟩)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_Icc.preimage continuous_im).inter (isClosed_Icc.preimage continuous_re)
    · refine isBounded_iff_forall_norm_le.2 ⟨2 * π * Z.k + (|l₁| + |l₂|), fun ω hω => ?_⟩
      refine (norm_le_abs_re_add_abs_im ω).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg hω.2.1]; exact hω.2.2
      · rw [abs_le]; constructor
        · linarith [hω.1.1, neg_abs_le l₁, abs_nonneg l₂]
        · linarith [hω.1.2, le_abs_self l₂, abs_nonneg l₁]
  set O := connectedComponentIn Bᶜ z
  have hzO : z ∈ O := mem_connectedComponentIn hzB
  have hOB : O ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hO1 : O ⊆ (Z.curve i s l₁)ᶜ := hOB.trans (compl_subset_compl.2 (hsub l₁ ⟨le_rfl, h12.le⟩))
  have hO2 : O ⊆ (Z.curve i s l₂)ᶜ := hOB.trans (compl_subset_compl.2 (hsub l₂ ⟨h12.le, le_rfl⟩))
  obtain ⟨p, ⟨ω, hω, rfl⟩, hp2⟩ := exists_frontier hBc.isClosed ⟨_, mem_image_of_mem _ (show (l₁ * I : ℂ).im ∈ Icc l₁ l₂ by
    simpa using h12.le)⟩ hzB
  have hω' : ω.im ∈ Icc l₁ l₂ := hω
  obtain ⟨d, hd, H⟩ := G.inv i ω ⟨by linarith [hω'.1, h1.1], by linarith [hω'.2]⟩ (min (c - a) (min (b - l₂) (l₂ - l₁)))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.1 hp2 d hd
  rw [dist_comm, dist_eq_norm_sub] at hy2
  obtain ⟨ω', h3, h4⟩ := H _ hy2
  rw [add_sub_cancel] at h4
  have h5 := (abs_im_le_norm _).trans_lt h3
  rw [sub_im] at h5
  have h6 := abs_lt.1 (h5.trans_le (min_le_left _ _))
  have h7 := abs_lt.1 (h5.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyB : ω'.im ∉ Icc l₁ l₂ := fun h => hOB hy1 (h4 ▸ mem_image_of_mem _ h)
  rw [mem_Icc, not_and_or, not_le, not_le] at hyB
  rcases hyB with h | h
  · refine G.dn_out i h1 (ω := ω') ⟨by linarith [hω'.1, h1.1, h6.1], h⟩ ?_
    rw [h4]; exact fill_conn isPreconnected_connectedComponentIn hO1 hzO hz hy1
  · refine hz' (fill_conn isPreconnected_connectedComponentIn hO2 hy1 ?_ hzO)
    rw [← h4]; exact G.up_in i h2' h2 ⟨h, by linarith [hω'.2, h7.2]⟩

omit K in
/-- a connected set that contains a point of a closed inside and does not meet the curve lies inside -/
lemma conn_inside {i : ℤ} {lam : ℝ} {S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S (Z.curve i s lam)) {z : ℂ}
    (hz : z ∈ S) (h : z ∈ Z.inside i s lam) : S ⊆ Z.inside i s lam :=
  fill_conn hS (Set.disjoint_left.1 hd) hz h

end Collars
end Cyc
end GeneralMultibrot.UnboundedNearRoot

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a c b : ℝ}

/-! ## Real multipliers -/

/-- `s = log (μ - 1)` at `μ = e^{-1/J}`, with the labels continued from the center along `(0, 1)`: `arg (μ - 1) = π` -/
noncomputable def sJ (J : ℝ) : ℂ := Real.log (1 - Real.exp (-1 / J)) + π * I

lemma kap_pos {J : ℝ} (hJ : 0 < J) : 0 < 1 - Real.exp (-1 / J) := by
  have : Real.exp (-1 / J) < 1 := by rw [Real.exp_lt_one_iff, neg_div]; have := one_div_pos.2 hJ; linarith
  linarith

lemma exp_sJ {J : ℝ} (hJ : 0 < J) : exp (sJ J) = -((1 - Real.exp (-1 / J) : ℝ) : ℂ) := by
  rw [sJ, exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (kap_pos hJ)]; ring

lemma sJ_re (J : ℝ) : (sJ J).re = Real.log (1 - Real.exp (-1 / J)) := by simp [sJ]

/-- `J (1 - e^{-1/J}) → 1`, with bounds -/
lemma kap_bounds {J : ℝ} (hJ : 1 ≤ J) : 1 / J - 1 / J ^ 2 ≤ 1 - Real.exp (-1 / J) ∧ 1 - Real.exp (-1 / J) ≤ 1 / J := by
  have hJ0 : 0 < J := by linarith
  have h1 := Real.add_one_le_exp (-1 / J)
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -1 / J) (by rw [abs_div, abs_neg, abs_one, abs_of_pos hJ0, div_le_one hJ0]; exact hJ)
  have h3 := (abs_le.1 h2).2
  have e : (-1 / J) ^ 2 = 1 / J ^ 2 := by rw [div_pow]; norm_num
  have e2 : -1 / J = -(1 / J) := by ring
  rw [e] at h3; rw [e2] at h1 h3 ⊢
  constructor <;> linarith

/-- statements for large `k` and `J`, uniform in the component -/
lemma real_cutoff {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ i, p (Z, sJ J, i) := by
  obtain ⟨N, r, H⟩ := eventually_lim.1 h
  refine ⟨N, max 1 (Real.exp (-r) + 1), le_max_left _ _, fun Z hk J hJ i => H Z _ i hk ?_⟩
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : Real.exp (-r) < J := by linarith [(le_max_right 1 (Real.exp (-r) + 1)).trans hJ]
  have hJ0 : 0 < J := by linarith
  rw [sJ_re, Real.log_lt_iff_lt_exp (kap_pos hJ0)]
  refine (kap_bounds hJ1).2.trans_lt ?_
  rw [div_lt_iff₀ hJ0]
  calc 1 = Real.exp r * Real.exp (-r) := by rw [← Real.exp_add]; simp
    _ < _ := by gcongr

/-- the return `F = f^n` at the parameter with multiplier `e^{-1/J}` -/
noncomputable def ret1 (Z : Cyc C Λ) (J : ℝ) (z : ℂ) : ℂ := (f (Z.c (sJ J)))^[Z.n] z

/-- the collars for large `k` and `J` -/
theorem collars_real (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ A : Vert Z, Collars A (sJ J) a c b := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (collars_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  exact ⟨N, J₀, h1, fun Z hk J hJ A => H Z hk J hJ 0 ⟨_, kap_pos (by linarith), exp_sJ (by linarith)⟩ A⟩

theorem good_real (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → Good Z (sJ J) a c b := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (good_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  exact ⟨N, J₀, h1, fun Z hk J hJ => H Z hk J hJ 0 ⟨_, kap_pos (by linarith), exp_sJ (by linarith)⟩⟩

/-- **Lemma 17.2(b)**, with the place in the collar: a turn takes the parameter `ω = χ + iλ` to `ω - i/J` up to `ε/J`. -/
theorem lemma_17_2_b' (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ) (ω : ℂ), ω.im ∈ Icc a b →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ ω', Z.par i (sJ J) ω' = Z.par i (sJ J) ω + t * (Z.ret1 J (Z.par i (sJ J) ω) - Z.par i (sJ J) ω) ∧
        ‖ω' - (ω - (t / J : ℝ) * I)‖ ≤ ε * (t / J) := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (par_step (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε := ε / 2) ha (by positivity))
  refine ⟨N, max J₀ (2 / ε), h1.trans (le_max_left _ _), fun Z hk J hJ i ω hω t ht => ?_⟩
  have hJ1 : 1 ≤ J := h1.trans ((le_max_left _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [← him] at hω
  obtain ⟨ω', h2, h3⟩ := H Z hk J ((le_max_left _ _).trans hJ) (i + m * Z.h) ω₁ hre hω t (by
    rw [norm_real, Real.norm_of_nonneg ht.1]; exact ht.2)
  simp only at h2 h3
  refine ⟨ω' + 2 * π * m, by rw [par_shift, par_shift, h2, ret1], ?_⟩
  set κ := 1 - Real.exp (-1 / J)
  have hκ : 0 < κ := kap_pos hJ0
  obtain ⟨b1, b2⟩ := kap_bounds hJ1
  rw [exp_sJ hJ0] at h3
  have e1 : ‖-(κ : ℂ) * t‖ = κ * t := by
    rw [norm_mul, norm_neg, norm_real, norm_real, Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg ht.1]
  rw [e1] at h3
  have e2 : ω' + 2 * π * m - (ω₁ + 2 * π * m - (t / J : ℝ) * I) = (ω' - ω₁ - I * -(κ : ℂ) * t) + ((t * (1 / J - κ) : ℝ) : ℂ) * I := by
    push_cast; ring
  have e3 : ‖((t * (1 / J - κ) : ℝ) : ℂ) * I‖ ≤ t * (1 / J ^ 2) := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.1
  have e4 : 1 / J ^ 2 ≤ ε / 2 * (1 / J) := by
    have := (le_max_right _ _).trans hJ
    rw [div_le_iff₀ hε] at this
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  have e5 : ε / 2 * (κ * t) ≤ ε / 2 * (1 / J * t) := by have := ht.1; gcongr
  have e6 : t * (1 / J ^ 2) ≤ t * (ε / 2 * (1 / J)) := by have := ht.1; gcongr
  have e7 : ε * (t / J) = ε / 2 * (1 / J * t) + t * (ε / 2 * (1 / J)) := by ring
  linarith

/-- **Lemma 17.2(b)**. For `z` of level `λ ∈ [a, b]` the point `z + t(F(z) - z)` has level `λ - t(1 + o(1))/J`. -/
theorem lemma_17_2_b (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ), ∀ lam ∈ Icc a b,
      ∀ z ∈ Z.curve i (sJ J) lam, ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam', |lam' - (lam - t / J)| ≤ ε * (t / J) ∧
        z + t * (Z.ret1 J z - z) ∈ Z.curve i (sJ J) lam' := by
  obtain ⟨N, J₀, h1, H⟩ := lemma_17_2_b' (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hε
  refine ⟨N, J₀, h1, fun Z hk J hJ i lam hl z hz t ht => ?_⟩
  obtain ⟨ω, hω, rfl⟩ := hz
  obtain ⟨ω', h2, h3⟩ := H Z hk J hJ i ω (by rwa [hω]) t ht
  refine ⟨ω'.im, ?_, ω', rfl, h2.symm⟩
  have h4 := (abs_im_le_norm _).trans h3
  have : (ω' - (ω - (t / J : ℝ) * I)).im = ω'.im - (lam - t / J) := by
    rw [sub_im, sub_im, im_ofReal_mul, I_im, mul_one, hω]
  rwa [this] at h4

/-- **Lemma 17.2(c)**: `F(Δ̄_λ) ⊂ Δ̄_{λ'}` with `λ' = λ - (1 + ε)/J`. -/
theorem lemma_17_2_c (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ), ∀ lam ∈ Icc a b,
      Z.ret1 J '' Z.inside i (sJ J) lam ⊆ Z.inside i (sJ J) (lam - (1 + ε) / J) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 1, le_rfl, fun Z _ J _ i lam hl => absurd (hl.1.trans hl.2) (not_le.2 hba)⟩
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_2_b (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hε
  obtain ⟨N₂, J₂, h2, H2⟩ := good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2) (b := b + a) (by linarith) (by linarith) (by linarith)
  refine ⟨max N₁ N₂, max J₁ (max J₂ (2 * (1 + ε) / a)), h1.trans (le_max_left _ _), fun Z hk J hJ i lam hl => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  rw [div_le_iff₀ ha] at g3
  have G := H2 Z ((le_max_right _ _).trans hk) J g2
  have g4 : (1 + ε) / J ≤ a / 2 := by rw [div_le_div_iff₀ hJ0 (by norm_num)]; linarith
  have g5 : 0 < (1 + ε) / J := by positivity
  set l := lam - (1 + ε) / J
  have hl1 : l ∈ Icc (a / 2) (b + a) := ⟨by simp only [l]; linarith [hl.1], by simp only [l]; linarith [hl.2]⟩
  have hcurve : Z.ret1 J '' Z.curve i (sJ J) lam ⊆ Z.inside i (sJ J) l := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨lam', h3, h4⟩ := H1 Z ((le_max_left _ _).trans hk) J g1 i lam hl z hz 1 ⟨zero_le_one, le_rfl⟩
    rw [ofReal_one, one_mul, add_sub_cancel] at h4
    have h5 := abs_le.1 h3
    have h6 : 0 < 1 / J := by positivity
    have e : (1 + ε) / J = 1 / J + ε * (1 / J) := by ring
    rcases (show l ≤ lam' by simp only [l]; linarith [h5.1]).eq_or_lt with h | h
    · rw [h]; exact subset_fill _ h4
    · refine (G.higher i hl1 h ?_).1 h4
      have : ε * (1 / J) ≤ a / 2 := by linarith
      linarith [h5.2, hl.2]
  have hF : Differentiable ℂ (Z.ret1 J) := fun z => (hasDerivAt_iterate Z.n _ z).differentiableAt
  refine (fill_map hF ?_ (G.isCompact_curve i ⟨by linarith [hl.1], by linarith [hl.2]⟩)).trans (fill_mono hcurve)
  rintro ⟨w, hw⟩
  have hs := G.hs
  refine Z.ne 0 Z.h (sJ J) hs (by simpa using Z.not_dvd_h) ?_
  have e1 : Z.ret1 J (Z.w 0 (sJ J)) = Z.w 0 (sJ J) := by rw [ret1, iter_w hs, Z.per]
  have e2 : Z.ret1 J (Z.w Z.h (sJ J)) = Z.w Z.h (sJ J) := by rw [ret1, iter_w hs, Z.per]
  rw [← e1, ← e2, hw, hw]

/-! ## The depth test -/

end Cyc
end GeneralMultibrot.UnboundedNearRoot
