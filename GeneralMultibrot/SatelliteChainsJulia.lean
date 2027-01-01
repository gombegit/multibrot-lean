/- Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Chains.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). Incremental port. -/
module
public import Mathlib.Topology.Algebra.Order.Floor
public import GeneralMultibrot.SatelliteChainsRoot
@[expose] public section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real
namespace GeneralMultibrot.SatelliteChains
open GeneralMultibrot.SatelliteChainArea

/-- Facts on the filled Julia set and on the outgoing function near the vertex `α` that the proof of Lemma 21.1 uses.
`compact` and `full` are ACCEPTED (textbook facts for polynomials, [Mil06, §9, §18]); the others are NEW.
PROVED where used (`RootActual.root_actual`); the labels give the origin. -/
structure Julia (f : ℂ → ℂ) (n : ℕ) (Ψ : ℂ → ℂ) (D₀ : Set ℂ) : Prop where
  compact : IsCompact {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}
  full : IsPreconnected {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}ᶜ
  /-- the definition of `D₀`, Section 18.1 -/
  comp : D₀ = connectedComponentIn (interior {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}) 0
  /-- `α` is a fixed point of `F` with `F'(α) = 1` (18.1(a)); 18.4(c) and 18.4(d) -/
  vertex : ∃ α, f^[n] α = α ∧ deriv f^[n] α = 1 ∧ ∃ c > 0,
    (∃ l₀ : ℕ, ∀ l ≥ l₀, InjOn Ψ (ball (l : ℂ) (c * l)) ∧ ∀ y ∈ ball (l : ℂ) (c * l), deriv Ψ y ≠ 0) ∧
    ∀ ε > 0, ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ y ∈ ball (l : ℂ) (c * l), ‖Ψ y - α‖ < ε

/-- the filled Julia set -/
def fill (f : ℂ → ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}

/-- the band `|Im z| < H`, `Re z > X` -/
def band (H X : ℝ) : Set ℂ := {z | |z.im| < H ∧ X < z.re}

lemma band_open (H X : ℝ) : IsOpen (band H X) :=
  (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).inter (isOpen_lt continuous_const continuous_re)

lemma band_convex (H X : ℝ) : Convex ℝ (band H X) := by
  have : band H X = {z : ℂ | z.im < H} ∩ {z : ℂ | -H < z.im} ∩ {z : ℂ | X < z.re} := by
    ext z; simp only [band, mem_ofPred_eq, mem_inter_iff, abs_lt]; tauto
  rw [this]
  exact ((convex_halfSpace_im_lt H).inter (convex_halfSpace_im_gt (-H))).inter (convex_halfSpace_re_gt X)

lemma band_ball {c H : ℝ} (hc : 0 < c) (l₀ : ℕ) : ∃ X, ∀ z ∈ band H X, ∃ l ≥ l₀, z ∈ ball (l : ℂ) (c * l) := by
  refine ⟨max (l₀ + 1) ((H + 1) / c + 1), fun z hz => ?_⟩
  have h1 := (le_max_left _ _).trans hz.2.le
  have h2 := (le_max_right _ _).trans_lt hz.2
  have h0 : 0 ≤ z.re := le_trans (by positivity) h1
  have h3 := Nat.lt_floor_add_one z.re
  have h4 := Nat.floor_le h0
  refine ⟨⌊z.re⌋₊, Nat.le_floor (by linarith), ?_⟩
  rw [mem_ball_iff_norm]
  have h5 := norm_le_abs_re_add_abs_im (z - (⌊z.re⌋₊ : ℂ))
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero] at h5
  rw [abs_of_nonneg (by linarith)] at h5
  have h6 : (H + 1) / c < ⌊z.re⌋₊ := by linarith
  rw [div_lt_iff₀ hc] at h6
  linarith [hz.1]

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

/-- The outgoing function near `α` (the paragraph "Injectivity on the right"). -/
lemma right (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (H : ℝ) :
    ∃ α X, α ∉ D₀ ∧ InjOn Ψ (band H X) ∧ (∀ z ∈ band H X, deriv Ψ z ≠ 0 ∧ Ψ z ≠ α) ∧
      ∀ ε > 0, ∃ X', ∀ z ∈ band H X', ‖Ψ z - α‖ < ε := by
  obtain ⟨α, hα, hα', c, hc, ⟨l₀, hl₀⟩, hlim⟩ := J.vertex
  have hlim' : ∀ ε > 0, ∃ X', ∀ z ∈ band H X', ‖Ψ z - α‖ < ε := fun ε hε => by
    obtain ⟨l₁, hl₁⟩ := hlim ε hε
    obtain ⟨X, hX⟩ := band_ball (H := H) hc l₁
    exact ⟨X, fun z hz => by obtain ⟨l, hl, hzl⟩ := hX z hz; exact hl₁ l hl z hzl⟩
  have hαD : α ∉ D₀ := fun h => by
    have := T.φ_add α h
    rw [hα] at this
    exact one_ne_zero (left_eq_add.1 this)
  -- `F` is injective near `α`
  have hst : HasStrictDerivAt f^[n] 1 α := by
    have h1 := ((T.F_diff 1).contDiff (n := 1)).contDiffAt (x := α) |>.hasStrictDerivAt_deriv one_ne_zero
    simpa [hα'] using h1
  have hst' : HasStrictFDerivAt f^[n] ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) α := by
    convert hst.hasStrictFDerivAt using 1
    ext; simp
  obtain ⟨S, hS, hSi⟩ : ∃ S ∈ 𝓝 α, InjOn f^[n] S :=
    ⟨_, (hst'.toOpenPartialHomeomorph f^[n]).open_source.mem_nhds hst'.mem_toOpenPartialHomeomorph_source,
      (hst'.toOpenPartialHomeomorph f^[n]).injOn⟩
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨X₁, hX₁⟩ := hlim' ε hε
  obtain ⟨X₂, hX₂⟩ := band_ball (H := H) hc l₀
  set X := max X₁ X₂
  have hsub1 : ∀ z ∈ band H X, ∀ k : ℕ, Ψ (z + k) ∈ S := fun z hz k => hεS (by
    rw [mem_ball_iff_norm]
    refine hX₁ _ ⟨by simpa using hz.1, ?_⟩
    have := (le_max_left X₁ X₂).trans_lt hz.2
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have hsem : ∀ (z : ℂ) (k : ℕ), f^[n] (Ψ (z + (k + 1 : ℕ))) = Ψ (z + k) := fun z k => by
    rw [← T.Ψ_semi (z + k)]; push_cast; rw [add_assoc]
  have hinj : InjOn Ψ (band H X) := by
    intro z hz w hw hzw
    have h1 : ∀ k : ℕ, Ψ (z + k) = Ψ (w + k) := fun k => by
      induction k with
      | zero => simpa using hzw
      | succ k ih => exact hSi (hsub1 z hz _) (hsub1 w hw _) (by rw [hsem, hsem, ih])
    obtain ⟨M, hM⟩ := exists_nat_gt (max (max (‖z‖ / c) (‖w‖ / c)) l₀)
    have hM1 := (le_max_left _ _).trans_lt hM
    have hM2 := (le_max_left _ _).trans_lt hM1
    have hM3 := (le_max_right _ _).trans_lt hM1
    rw [div_lt_iff₀ hc] at hM2 hM3
    have hM4 : l₀ ≤ M := by exact_mod_cast ((le_max_right _ _).trans_lt hM).le
    have := (hl₀ M hM4).1 (show z + M ∈ _ by rw [mem_ball_iff_norm, add_sub_cancel_right]; linarith)
      (show w + M ∈ _ by rw [mem_ball_iff_norm, add_sub_cancel_right]; linarith) (h1 M)
    exact add_right_cancel this
  refine ⟨α, X, hαD, hinj, fun z hz => ⟨?_, fun h => ?_⟩, hlim'⟩
  · obtain ⟨l, hl, hzl⟩ := hX₂ z ⟨hz.1, (le_max_right _ _).trans_lt hz.2⟩
    exact (hl₀ l hl).2 z hzl
  · have h1 : Ψ (z + 1) = α := by
      refine hSi (by simpa using hsub1 z hz 1) (mem_of_mem_nhds hS) ?_
      rw [T.Ψ_semi, h, hα]
    have h2 : z + 1 ∈ band H X := ⟨by simpa using hz.1, by simp only [add_re, one_re]; linarith [hz.2]⟩
    have := hinj h2 hz (h1.trans h.symm)
    simp at this

lemma iter_mem_fill (z : ℂ) (k : ℕ) : f^[k] z ∈ fill f ↔ z ∈ fill f := by
  have h1 : (range fun j : ℕ => f^[j] (f^[k] z)) ⊆ range fun j : ℕ => f^[j] z := by
    rintro _ ⟨j, rfl⟩; exact ⟨j + k, by simp only [Function.iterate_add_apply]⟩
  constructor
  · intro h
    have h2 : (range fun j : ℕ => f^[j] z) ⊆ (range fun j : ℕ => f^[j] (f^[k] z)) ∪ (fun j : ℕ => f^[j] z) '' (Iio k) := by
      rintro _ ⟨j, rfl⟩
      rcases lt_or_ge j k with hj | hj
      · exact Or.inr ⟨j, hj, rfl⟩
      · left; refine ⟨j - k, ?_⟩
        simp only [← Function.iterate_add_apply]; rw [Nat.sub_add_cancel hj]
    exact (Bornology.IsBounded.union (show Bornology.IsBounded (range fun j : ℕ => f^[j] (f^[k] z)) from h) ((finite_Iio k).image _).isBounded).subset h2
  · intro h; exact Bornology.IsBounded.subset (show Bornology.IsBounded (range fun j : ℕ => f^[j] z) from h) h1

lemma Fiter_mem_fill (z : ℂ) (k : ℕ) : (f^[n])^[k] z ∈ fill f ↔ z ∈ fill f := by
  rw [← Function.iterate_mul]; exact iter_mem_fill z _

lemma F_open (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (k : ℕ) {U : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ interior (fill f)) : (f^[n])^[k] '' U ⊆ interior (fill f) := by
  refine interior_maximal ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact (Fiter_mem_fill z k).2 (interior_subset (hUK hz))
  · have h1 : AnalyticOnNhd ℂ (f^[n])^[k] univ := (T.F_diff k).differentiableOn.analyticOnNhd isOpen_univ
    rcases h1.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · exfalso
      have h2 : fill f = univ ∨ fill f = ∅ := by
        by_cases hwK : w ∈ fill f
        · left; ext z; simp only [mem_univ, iff_true]
          rw [← Fiter_mem_fill (n := n) z k, hw z trivial]; exact hwK
        · right; ext z; simp only [mem_empty_iff_false, iff_false]
          rw [← Fiter_mem_fill (n := n) z k, hw z trivial]; exact hwK
      rcases h2 with h2 | h2
      · exact noncompact_univ ℂ (h2 ▸ J.compact)
      · have := T.zero_mem
        rw [J.comp] at this
        have := interior_subset (connectedComponentIn_subset _ _ this)
        change (0:ℂ) ∈ fill f at this
        rw [h2] at this; exact this
    · exact h U (subset_univ _) hU

lemma D₀_sub (J : Julia f n Ψ D₀) : D₀ ⊆ interior (fill f) := by
  rw [J.comp]; exact connectedComponentIn_subset _ _

lemma sub_D₀ (J : Julia f n Ψ D₀) {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ interior (fill f)) {z : ℂ}
    (hz : z ∈ S) (hzD : z ∈ D₀) : S ⊆ D₀ := by
  have h := J.comp
  rw [h] at hzD
  rw [h, connectedComponentIn_eq hzD]
  exact hS.subset_connectedComponentIn hz hSK

/-- An open connected set whose image under `Ψ` lies in the filled Julia set and that meets `E` lies in `E`. -/
lemma sub_E (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {A : Set ℂ} (hA : IsPreconnected A)
    (hAK : Ψ '' A ⊆ interior (fill f)) {z : ℂ} (hz : z ∈ A) (hzE : z ∈ hornDom f^[n] Ψ D₀) :
    A ⊆ hornDom f^[n] Ψ D₀ := by
  obtain ⟨j, hj⟩ := hzE
  have h1 : IsPreconnected ((f^[n])^[j] '' (Ψ '' A)) :=
    (hA.image _ T.Ψ_diff.continuous.continuousOn).image _ (T.F_diff j).continuous.continuousOn
  have h2 : (f^[n])^[j] '' (Ψ '' A) ⊆ interior (fill f) := (image_mono hAK).trans (J.F_open T j isOpen_interior Subset.rfl)
  have h3 := J.sub_D₀ h1 h2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hj
  exact fun w hw => ⟨j, h3 ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩

lemma E_fill (J : Julia f n Ψ D₀) {z : ℂ} (hz : z ∈ hornDom f^[n] Ψ D₀) : Ψ z ∈ fill f := by
  obtain ⟨j, hj⟩ := hz
  exact (Fiter_mem_fill _ j).1 (interior_subset (J.D₀_sub hj))

lemma nonconst (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {U : Set ℂ} (hU : IsOpen U) : IsOpen (Ψ '' U) := by
  have h1 : AnalyticOnNhd ℂ Ψ univ := T.Ψ_diff.differentiableOn.analyticOnNhd isOpen_univ
  rcases h1.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨α, X, -, hinj, -, -⟩ := J.right T 1
    have h2 : ((X + 1 : ℝ) : ℂ) ∈ band 1 X := ⟨by simp, by simp⟩
    have h3 : ((X + 2 : ℝ) : ℂ) ∈ band 1 X := ⟨by simp, by simp⟩
    have h4 := hinj h2 h3 ((hw _ trivial).trans (hw _ trivial).symm)
    have h5 : X + 1 = X + 2 := by exact_mod_cast h4
    linarith
  · exact h U (subset_univ _) hU

/-- "The images of the lines": `Ψ(Γ) ⊆ D₀`. -/
lemma line_D₀ (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m)
    (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) (t : ℝ) : Ψ (Γ t) ∈ D₀ := by
  have hEo : IsOpen (hornDom f^[n] Ψ D₀) := T.horn.isOpen
  have hΨE : Ψ '' hornDom f^[n] Ψ D₀ ⊆ interior (fill f) :=
    interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact J.E_fill hz) (J.nonconst T hEo)
  set S := Ψ '' range Γ
  have hS : IsPreconnected S := (isPreconnected_range h.cont).image _ T.Ψ_diff.continuous.continuousOn
  have hSK : S ⊆ interior (fill f) := (image_mono (by rintro _ ⟨t, rfl⟩; exact hE t)).trans hΨE
  have hFS : ∀ k : ℕ, (f^[n])^[m * k] (Ψ (Γ (t + k))) = Ψ (Γ t) := fun k => by
    rw [h.add_nat]
    have := T.semi (m * k) (Γ t)
    rwa [Nat.cast_mul] at this
  obtain ⟨j, hj⟩ := hE t
  -- the point `F^{mj}(Ψ(Γ t))` lies in `D₀` and in `S`
  have h1 : (f^[n])^[m * j] (Ψ (Γ t)) ∈ D₀ := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j h.pos)
    rw [hi, add_comm, Function.iterate_add_apply]
    exact (T.φ_iter i hj).1
  have h2 : (f^[n])^[m * j] (Ψ (Γ t)) = Ψ (Γ (t - j)) := by
    have := h.add_nat (t - j) j
    rw [sub_add_cancel] at this
    rw [this]
    have := T.semi (m * j) (Γ (t - j))
    rwa [Nat.cast_mul] at this
  rw [h2] at h1
  exact J.sub_D₀ hS hSK ⟨_, mem_range_self _, rfl⟩ h1 ⟨_, mem_range_self _, rfl⟩

/-- A point outside `E` is on the same side of `Γ` as some point that `Ψ` maps outside the filled Julia set. -/
lemma escape (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m)
    (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) {b : ℂ} (hb : b ∉ hornDom f^[n] Ψ D₀) :
    ∃ b', Ψ b' ∉ fill f ∧ Same Γ b b' := by
  have hbΓ : b ∈ (range Γ)ᶜ := by rintro ⟨t, rfl⟩; exact hb (hE t)
  set A := connectedComponentIn (range Γ)ᶜ b
  have hbA : b ∈ A := mem_connectedComponentIn hbΓ
  have hAo : IsOpen A := h.isClosed_range.isOpen_compl.connectedComponentIn
  by_contra hcon
  push Not at hcon
  have hAK : Ψ '' A ⊆ interior (fill f) := by
    refine interior_maximal ?_ (J.nonconst T hAo)
    rintro _ ⟨z, hz, rfl⟩
    by_contra hz'
    exact hcon z hz' (h.same_of_preconnected isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hbA hz)
  obtain ⟨g, hg⟩ : (frontier A).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨b, hbA⟩, fun hu => ?_⟩
    exact connectedComponentIn_subset _ _ (hu ▸ mem_univ (Γ 0) : Γ 0 ∈ A) (mem_range_self 0)
  have hgA : g ∉ A := fun h => by rw [hAo.frontier_eq] at hg; exact hg.2 h
  have hgΓ : g ∈ range Γ := by
    by_contra hgΓ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_range.isOpen_compl g hgΓ
    obtain ⟨w, hw, hwg⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hg) δ hδ
    have h1 : ball g δ ⊆ connectedComponentIn (range Γ)ᶜ w :=
      (convex_ball g δ).isPreconnected.subset_connectedComponentIn (by rwa [mem_ball, dist_comm]) hball
    rw [← connectedComponentIn_eq hw] at h1
    exact hgA (h1 (mem_ball_self hδ))
  obtain ⟨t, rfl⟩ := hgΓ
  obtain ⟨w, hwE, hwA⟩ := mem_closure_iff.1 (frontier_subset_closure hg) _ T.horn.isOpen (hE t)
  exact hb (J.sub_E T isPreconnected_connectedComponentIn hAK hwA hwE hbA)

end Julia

/-- One line in the proof of `Julia.transfer`: the logarithm along the line, shifted by `N`, is the sum of the
logarithm `L` in the dynamical plane and of the logarithms of the divided differences, up to a constant. -/
lemma line_log {Ψ : ℂ → ℂ} {K U : Set ℂ} {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) (hΨ : Continuous Ψ) {L : ℂ → ℂ}
    {ℓ₁ : ℝ → ℂ} {H : ℂ × ℂ → ℂ} {b d : ℂ} {N : ℕ} {T₀ : ℝ}
    (hH : ContinuousOn H (U ×ˢ U)) (hHe : ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w)
    (hU : ∀ t ≥ T₀, Γ t ∈ U) (hb : b + m * N ∈ U) (hd : d + m * N ∈ U)
    (hbK : Ψ (b + m * N) ∉ K) (hdK : Ψ (d + m * N) ∉ K) (hK : ∀ t, Ψ (Γ t) ∈ K)
    (hL : ContinuousOn L K) (hLe : ∀ z ∈ K, exp (L z) = (z - Ψ (b + m * N)) / (z - Ψ (d + m * N)))
    (hℓ : Continuous ℓ₁) (hℓe : ∀ t, exp (ℓ₁ t) = (Γ t - b) / (Γ t - d)) :
    ∀ t ≥ T₀, ℓ₁ (t - N) - L (Ψ (Γ t)) + (H (Γ t, b + m * N) - H (Γ t, d + m * N)) =
      ℓ₁ (T₀ - N) - L (Ψ (Γ T₀)) + (H (Γ T₀, b + m * N) - H (Γ T₀, d + m * N)) := by
  intro t ht
  have hHc : ∀ w ∈ U, ContinuousOn (fun t => H (Γ t, w)) (Ici T₀) := fun w hw =>
    hH.comp (h.cont.continuousOn.prodMk continuousOn_const) fun t ht => ⟨hU t ht, hw⟩
  refine log_const (S := Ici T₀) isPreconnected_Ici (g := fun t => ℓ₁ (t - N) - L (Ψ (Γ t)) +
    (H (Γ t, b + m * N) - H (Γ t, d + m * N))) ?_ ?_ t ht T₀ self_mem_Ici
  · exact ((hℓ.comp (continuous_id.sub continuous_const)).continuousOn.sub
      (hL.comp (hΨ.comp h.cont).continuousOn fun t _ => hK t)).add ((hHc _ hb).sub (hHc _ hd))
  · intro t ht
    have hs : Γ (t - N) = Γ t - m * N := by
      have := h.add_nat (t - N) N; rw [sub_add_cancel] at this; rw [this]; ring
    have h1 : Ψ (Γ t) - Ψ (b + m * N) ≠ 0 := sub_ne_zero.2 fun h => hbK (h ▸ hK t)
    have h2 : Ψ (Γ t) - Ψ (d + m * N) ≠ 0 := sub_ne_zero.2 fun h => hdK (h ▸ hK t)
    have h3 := hHe _ (hU t ht) _ hb
    have h4 := hHe _ (hU t ht) _ hd
    have h5 : Γ t - (b + m * N) ≠ 0 := right_ne_zero_of_mul (h3 ▸ h1)
    have h6 : Γ t - (d + m * N) ≠ 0 := right_ne_zero_of_mul (h4 ▸ h2)
    rw [exp_add, exp_sub, exp_sub, hℓe, hLe _ (hK t), hs, eq_div_of_mul_eq h5 h3, eq_div_of_mul_eq h6 h4,
      show Γ t - m * N - b = Γ t - (b + m * N) by ring, show Γ t - m * N - d = Γ t - (d + m * N) by ring]
    field_simp

/-- the difference of the two logarithms of divided differences has a small variation where the quotient is nearly
constant -/
lemma h_var {Ψ : ℂ → ℂ} {U S : Set ℂ} (hS : IsPreconnected S) (hSU : S ⊆ U) {H : ℂ × ℂ → ℂ} {b d c : ℂ}
    (hH : ContinuousOn H (U ×ˢ U)) (hHe : ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w)
    (hb : b ∈ U) (hd : d ∈ U) (hΨ : Continuous Ψ) (hc : c ≠ 0)
    (hbS : ∀ z ∈ S, z - b ≠ 0) (hdS : ∀ z ∈ S, z - d ≠ 0) (hdS' : ∀ z ∈ S, Ψ z - Ψ d ≠ 0)
    (h1 : ∀ z ∈ S, ‖(Ψ z - Ψ b) / (Ψ z - Ψ d) / c - 1‖ ≤ 1 / 20) (h2 : ∀ z ∈ S, ‖(z - d) / (z - b) - 1‖ ≤ 1 / 20) :
    ∀ z ∈ S, ∀ w ∈ S, ‖(H (z, b) - H (z, d)) - (H (w, b) - H (w, d))‖ ≤ 1 / 2 := by
  have hHc : ∀ w ∈ U, ContinuousOn (fun z => H (z, w)) S := fun w hw =>
    hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨hSU ht, hw⟩
  refine log_var hS (g := fun z => H (z, b) - H (z, d))
    (u := fun z => (Ψ z - Ψ b) / (Ψ z - Ψ d) / c * ((z - d) / (z - b))) (c := c) ((hHc b hb).sub (hHc d hd)) ?_ ?_ ?_
  · have e1 : ContinuousOn (fun z => (Ψ z - Ψ b) / (Ψ z - Ψ d)) S :=
      ContinuousOn.div₀ (hΨ.continuousOn.sub continuousOn_const) (hΨ.continuousOn.sub continuousOn_const) hdS'
    have e2 : ContinuousOn (fun z : ℂ => (z - d) / (z - b)) S :=
      ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub continuousOn_const) hbS
    exact (e1.div_const c).mul e2
  · intro z hz
    exact (near_one_mul (h1 z hz) (h2 z hz)).trans (by norm_num)
  · intro z hz
    have h3 := hHe _ (hSU hz) _ hb
    have h4 := hHe _ (hSU hz) _ hd
    have h5 := hbS z hz; have h6 := hdS z hz; have h7 := hdS' z hz
    rw [exp_sub, eq_div_of_mul_eq h5 h3, eq_div_of_mul_eq h6 h4]
    field_simp

lemma log_exists {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) {b d : ℂ} (hb : ∀ t, Γ t ≠ b) (hd : ∀ t, Γ t ≠ d) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = (Γ t - b) / (Γ t - d)) ∧ Tendsto ℓ atBot (𝓝 0) ∧
      ∃ k : ℤ, Tendsto ℓ atTop (𝓝 (k * (2 * π * I))) := by
  have hc : Continuous (fun t => (Γ t - b) / (Γ t - d)) :=
    (h.cont.sub continuous_const).div₀ (h.cont.sub continuous_const) fun t => sub_ne_zero.2 (hd t)
  have hsc : IsSimplyConnected (univ : Set ℝ) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
    show SimplyConnectedSpace _
    infer_instance
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_univ (g := fun t => (Γ t - b) / (Γ t - d))
    hc.continuousOn (by
      rintro ⟨t, -, ht⟩
      exact div_ne_zero (sub_ne_zero.2 (hb t)) (sub_ne_zero.2 (hd t)) ht)
  have hlim := h.tendsto_ratio b d
  have hnear := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (ge_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hnear.filter_mono atTop_le_cocompact)
  obtain ⟨r, hr⟩ := eventually_atBot.1 (hnear.filter_mono atBot_le_cocompact)
  obtain ⟨k, hk⟩ := log_lim (Ici_mem_atTop s) isPreconnected_Ici nonempty_Ici (hg.mono (subset_univ _)) hc.continuousOn hs
    (fun x _ => hge trivial) (hlim.mono_left atTop_le_cocompact)
  obtain ⟨k', hk'⟩ := log_lim (Iic_mem_atBot r) isPreconnected_Iic nonempty_Iic (hg.mono (subset_univ _)) hc.continuousOn hr
    (fun x _ => hge trivial) (hlim.mono_left atBot_le_cocompact)
  refine ⟨fun t => g t - k' * (2 * π * I), (continuousOn_univ.1 hg).sub continuous_const, fun t => ?_, ?_, k - k', ?_⟩
  · rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one]; exact hge trivial
  · simpa using hk'.sub_const (k' * (2 * π * I))
  · have := hk.sub_const (k' * (2 * π * I))
    rwa [← sub_mul, ← Int.cast_sub] at this

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

set_option maxHeartbeats 1000000 in
/-- Two points that `Ψ` maps outside the filled Julia set and that lie on the same side of one line in `E` lie on
the same side of every other. This replaces the paragraphs "A Jordan curve" and "The region between the lines". -/
lemma transfer (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ Γ' : ℝ → ℂ} {m : ℕ} (h : Line Γ m)
    (h' : Line Γ' m) (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) (hE' : ∀ t, Γ' t ∈ hornDom f^[n] Ψ D₀) {b d : ℂ}
    (hb : Ψ b ∉ fill f) (hd : Ψ d ∉ fill f) (hs : Same Γ' b d) : Same Γ b d := by
  have hΨc := T.Ψ_diff.continuous
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast h.pos
  have hbΓ : ∀ t, Γ t ≠ b := fun t e => hb (e ▸ J.E_fill (hE t))
  have hdΓ : ∀ t, Γ t ≠ d := fun t e => hd (e ▸ J.E_fill (hE t))
  obtain ⟨ℓ, hℓc, hℓe, hℓbot, k, hℓtop⟩ := log_exists h hbΓ hdΓ
  obtain ⟨ℓ', hℓc', hℓe', hℓtop', hℓbot'⟩ := hs
  obtain ⟨M, hM0, hM⟩ := h.bound
  obtain ⟨M', hM0', hM'⟩ := h'.bound
  -- the band
  set HH := M + M' + |b.im| + |d.im| + 1 with hHH
  have hbi := abs_nonneg b.im
  have hdi := abs_nonneg d.im
  obtain ⟨α, X, hαD, hinj, hder, hlim⟩ := J.right T HH
  have hl_mem : ∀ (Γ : ℝ → ℂ) (M : ℝ), (∀ t, ‖Γ t - m * t‖ ≤ M) → M < HH → ∀ X' t : ℝ, X' + M < m * t →
      Γ t ∈ band HH X' := by
    intro Γ M hM hMH X' t ht
    have h1 := (abs_im_le_norm _).trans (hM t)
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans (hM t))).1
    simp only [sub_im, sub_re, mul_im, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
      add_zero, sub_zero] at h1 h2
    exact ⟨h1.trans_lt hMH, by linarith⟩
  have hp_mem : ∀ (b : ℂ), |b.im| < HH → ∀ (X' : ℝ) (N : ℕ), X' + ‖b‖ < N → b + m * N ∈ band HH X' := by
    intro b hb X' N hN
    refine ⟨by simpa using hb, ?_⟩
    have h1 := (abs_le.1 (abs_re_le_norm b)).1
    have h2 : (N:ℝ) ≤ m * N := le_mul_of_one_le_left (Nat.cast_nonneg N) hm1
    simp only [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    linarith
  obtain ⟨H, hH, hHe⟩ := exists_log_ddiff T.Ψ_diff (band_open HH X) (band_convex HH X)
    ⟨_, hp_mem b (by rw [hHH]; linarith) X (⌊|X| + ‖b‖⌋₊ + 1) (by
      have := Nat.lt_floor_add_one (|X| + ‖b‖); push_cast; linarith [le_abs_self X])⟩ hinj fun z hz => (hder z hz).1
  -- the starting parameter
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, ∀ t ≥ T₀, Γ t ∈ band HH X ∧ Γ' t ∈ band HH X := by
    refine ⟨(X + M + M' + 1) / m, fun t ht => ?_⟩
    have ht' : X + M + M' + 1 ≤ m * t := by rwa [ge_iff_le, div_le_iff₀ hm, mul_comm] at ht
    exact ⟨hl_mem Γ M hM (by linarith) X t (by linarith), hl_mem Γ' M' hM' (by linarith) X t (by linarith)⟩
  have hK : ∀ t, Ψ (Γ t) ∈ fill f := fun t => J.E_fill (hE t)
  have hK' : ∀ t, Ψ (Γ' t) ∈ fill f := fun t => J.E_fill (hE' t)
  -- the arc `κ` in `D₀`
  obtain ⟨κ, hκc, hκp, hκD, hκ1, hκ2⟩ : ∃ κ : Set ℂ, IsCompact κ ∧ IsPreconnected κ ∧ κ ⊆ D₀ ∧ Ψ (Γ T₀) ∈ κ ∧ Ψ (Γ' T₀) ∈ κ := by
    have hD : IsConnected D₀ := ⟨⟨0, T.zero_mem⟩, by rw [J.comp]; exact isPreconnected_connectedComponentIn⟩
    obtain ⟨γ, hγ⟩ := (T.isOpen_D₀.isConnected_iff_isPathConnected.1 hD).joinedIn _ (J.line_D₀ T h hE T₀) _
      (J.line_D₀ T h' hE' T₀)
    exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous, by rintro _ ⟨t, rfl⟩; exact hγ t,
      ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
  -- the segment between the lines
  set σ := segment ℝ (Γ T₀) (Γ' T₀) with hσ
  have hσU : σ ⊆ band HH X := (band_convex HH X).segment_subset (hT₀ T₀ le_rfl).1 (hT₀ T₀ le_rfl).2
  have hσc : IsCompact σ := by rw [hσ, segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  -- distance from `α`
  obtain ⟨δ, hδ, hδκ, hδσ⟩ : ∃ δ > 0, (∀ w ∈ κ, δ ≤ ‖w - α‖) ∧ ∀ z ∈ σ, δ ≤ ‖Ψ z - α‖ := by
    have hc := hκc.union (hσc.image hΨc)
    have hα : α ∈ (κ ∪ Ψ '' σ)ᶜ := by
      rintro (h | ⟨z, hz, h⟩)
      · exact hαD (hκD h)
      · exact (hder z (hσU hz)).2 h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl α hα
    refine ⟨δ, hδ, fun w hw => ?_, fun z hz => ?_⟩ <;> by_contra hcon <;> push Not at hcon
    · exact hball (mem_ball_iff_norm.2 hcon) (Or.inl hw)
    · exact hball (mem_ball_iff_norm.2 hcon) (Or.inr ⟨z, hz, rfl⟩)
  obtain ⟨X₁, hX₁⟩ := hlim (δ / 128) (by positivity)
  obtain ⟨B, hB⟩ := hσc.isBounded.exists_norm_le
  -- the choice of `N`
  have hN1 : ∀ᶠ N : ℕ in atTop, ‖ℓ (T₀ - N)‖ < 1 / 2 := by
    have h1 : Tendsto (fun N : ℕ => ℓ (T₀ - N)) atTop (𝓝 0) :=
      hℓbot.comp (tendsto_atBot_add_const_left _ T₀ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simpa using h1.eventually (ball_mem_nhds 0 (show (0:ℝ) < 1 / 2 by norm_num))
  have hN2 : ∀ᶠ N : ℕ in atTop, ‖ℓ' (T₀ - N)‖ < 1 / 2 := by
    have h1 : Tendsto (fun N : ℕ => ℓ' (T₀ - N)) atTop (𝓝 0) :=
      hℓbot'.comp (tendsto_atBot_add_const_left _ T₀ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simpa using h1.eventually (ball_mem_nhds 0 (show (0:ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN1, hN2, hN3⟩ := (hN1.and (hN2.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (|X| + |X₁| + B + 41 * ‖b‖ + 41 * ‖d‖ + 1)))).exists
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (left_mem_segment ℝ _ _))
  have hXa := le_abs_self X; have hXb := abs_nonneg X; have hXc := le_abs_self X₁; have hXd := abs_nonneg X₁
  have hbn := norm_nonneg b; have hdn := norm_nonneg d
  have hbH : |b.im| < HH := by rw [hHH]; linarith
  have hdH : |d.im| < HH := by rw [hHH]; linarith
  set bN := b + m * N with hbN
  set dN := d + m * N with hdN
  have hbU : bN ∈ band HH X := hp_mem b hbH X N (by linarith)
  have hdU : dN ∈ band HH X := hp_mem d hdH X N (by linarith)
  have hbα := (hX₁ bN (hp_mem b hbH X₁ N (by linarith))).le
  have hdα := (hX₁ dN (hp_mem d hdH X₁ N (by linarith))).le
  have hbK : Ψ bN ∈ (fill f)ᶜ := fun h1 => hb (by
    rw [← T.semi (m * N) b, Nat.cast_mul]; exact (Fiter_mem_fill _ _).2 h1)
  have hdK : Ψ dN ∈ (fill f)ᶜ := fun h1 => hd (by
    rw [← T.semi (m * N) d, Nat.cast_mul]; exact (Fiter_mem_fill _ _).2 h1)
  obtain ⟨L, hLc, hLe⟩ := log_on_full (K := fill f) J.compact J.full hbK hdK
  have e1 := line_log h hΨc (K := fill f) (U := band HH X) hH hHe (fun t ht => (hT₀ t ht).1)
    hbU hdU hbK hdK hK hLc hLe hℓc hℓe
  have e2 := line_log h' hΨc (K := fill f) (U := band HH X) hH hHe (fun t ht => (hT₀ t ht).2)
    hbU hdU hbK hdK hK' hLc hLe hℓc' hℓe'
  rw [← hbN, ← hdN] at e1 e2
  -- the part at `T₀`
  have hκK : κ ⊆ fill f := hκD.trans (J.D₀_sub.trans interior_subset)
  have v1 : ‖L (Ψ (Γ T₀)) - L (Ψ (Γ' T₀))‖ ≤ 1 / 2 := by
    refine log_var hκp (u := fun w => (w - Ψ bN) / (w - Ψ dN)) (c := 1) (hLc.mono hκK) ?_ (fun w hw => ?_)
      (fun w hw => by rw [one_mul]; exact hLe w (hκK hw)) _ hκ1 _ hκ2
    · exact ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub continuousOn_const)
        fun w hw => (ratio_near hδ hbα hdα (hδκ w hw)).2.1
    · exact (ratio_near hδ hbα hdα (hδκ w hw)).2.2.trans (by norm_num)
  have hfar : ∀ z ∈ σ, ∀ a : ℂ, 41 * ‖b‖ + 41 * ‖d‖ + 1 - ‖a‖ < ‖z - (a + m * N)‖ := by
    intro z hz a
    have h2 : (N:ℝ) ≤ m * N := le_mul_of_one_le_left (Nat.cast_nonneg N) hm1
    have h3 : ‖(m * N : ℂ)‖ = m * N := by simp
    have h4 : ‖(m * N : ℂ)‖ ≤ ‖z - (a + m * N)‖ + ‖z‖ + ‖a‖ := by
      have : (m * N : ℂ) = -(z - (a + m * N)) + z - a := by ring
      calc ‖(m * N : ℂ)‖ = ‖-(z - (a + m * N)) + z - a‖ := by rw [← this]
        _ ≤ ‖-(z - (a + m * N)) + z‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ ‖-(z - (a + m * N))‖ + ‖z‖ + ‖a‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith [hB z hz]
  have hbd : ‖dN - bN‖ ≤ ‖b‖ + ‖d‖ := by
    rw [hbN, hdN, add_sub_add_right_eq_sub]; linarith [norm_sub_le d b]
  have v2 := h_var (convex_segment (𝕜 := ℝ) (Γ T₀) (Γ' T₀)).isPreconnected hσU (c := 1) hH hHe hbU hdU hΨc one_ne_zero
    (fun z hz => norm_pos_iff.1 (by linarith [hfar z hz b])) (fun z hz => norm_pos_iff.1 (by linarith [hfar z hz d]))
    (fun z hz => (ratio_near hδ hbα hdα (hδσ z hz)).2.1)
    (fun z hz => by rw [div_one]; exact (ratio_near hδ hbα hdα (hδσ z hz)).2.2.trans (by norm_num))
    (fun z hz => by
      have h1 : 0 < ‖z - bN‖ := by linarith [hfar z hz b]
      rw [ratio_sub_one (norm_pos_iff.1 h1), div_le_iff₀ h1]
      linarith [hfar z hz b]) _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
  -- the part at the right end
  have hαK : α ∈ fill f := by
    have hcl : IsClosed (fill f) := J.compact.isClosed
    refine hcl.mem_of_tendsto (f := fun t : ℝ => Ψ (Γ t)) (b := atTop) ?_ (Eventually.of_forall hK)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X', hX'⟩ := hlim ε hε
    refine ⟨(X' + M + 1) / m, fun t ht => ?_⟩
    rw [ge_iff_le, div_le_iff₀ hm, mul_comm] at ht
    rw [dist_eq_norm]; exact hX' _ (hl_mem Γ M hM (by linarith) X' t (by linarith))
  have hαb : α - Ψ bN ≠ 0 := sub_ne_zero.2 fun h => hbK (h ▸ hαK)
  have hαd : α - Ψ dN ≠ 0 := sub_ne_zero.2 fun h => hdK (h ▸ hαK)
  obtain ⟨δ', hδ', hδb, hδd, hδL⟩ : ∃ δ' > 0, δ' ≤ ‖α - Ψ bN‖ / 100 ∧ δ' ≤ ‖α - Ψ dN‖ / 100 ∧
      ∀ w ∈ fill f, ‖w - α‖ < δ' → ‖L w - L α‖ < 1 / 4 := by
    obtain ⟨δ₁, h1, h2⟩ := Metric.continuousWithinAt_iff.1 (hLc α hαK) (1 / 4) (by norm_num)
    have := norm_pos_iff.2 hαb; have := norm_pos_iff.2 hαd
    refine ⟨min δ₁ (min (‖α - Ψ bN‖ / 100) (‖α - Ψ dN‖ / 100)), by positivity,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), fun w hw hwα => ?_⟩
    have := h2 hw (by rw [dist_eq_norm]; exact hwα.trans_le (min_le_left _ _))
    rwa [dist_eq_norm] at this
  obtain ⟨X₂, hX₂⟩ := hlim δ' hδ'
  set X₃ := max X (max X₂ (bN.re + 41 * (‖b‖ + ‖d‖) + |dN.re| + |bN.re| + 1)) with hX₃
  have w1 : ∀ t : ℝ, X₃ + M + M' + 1 ≤ m * t →
      ‖L (Ψ (Γ t)) - L (Ψ (Γ' t))‖ ≤ 1 / 2 ∧
      ‖(H (Γ t, bN) - H (Γ t, dN)) - (H (Γ' t, bN) - H (Γ' t, dN))‖ ≤ 1 / 2 := by
    intro t ht
    have h1 := hl_mem Γ M hM (by linarith) X₃ t (by linarith)
    have h2 := hl_mem Γ' M' hM' (by linarith) X₃ t (by linarith)
    have hsub : segment ℝ (Γ t) (Γ' t) ⊆ band HH X₃ := (band_convex HH X₃).segment_subset h1 h2
    have hΨα : ∀ z ∈ band HH X₃, ‖Ψ z - α‖ < δ' := fun z hz =>
      hX₂ z ⟨hz.1, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz.2⟩
    constructor
    · have h3 := hδL _ (hK t) (hΨα _ h1)
      have h4 := hδL _ (hK' t) (hΨα _ h2)
      have h5 := norm_sub_le (L (Ψ (Γ t)) - L α) (L (Ψ (Γ' t)) - L α)
      rw [sub_sub_sub_cancel_right] at h5
      linarith
    · have hre : ∀ z ∈ band HH X₃, bN.re + 41 * (‖b‖ + ‖d‖) + |dN.re| + |bN.re| + 1 < z.re := fun z hz =>
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz.2
      have hzb : ∀ z ∈ band HH X₃, 41 * (‖b‖ + ‖d‖) + 1 ≤ ‖z - bN‖ := fun z hz => by
        have := (le_abs_self _).trans (abs_re_le_norm (z - bN))
        rw [sub_re] at this
        linarith [hre z hz, abs_nonneg dN.re, abs_nonneg bN.re]
      have hzd : ∀ z ∈ band HH X₃, z - dN ≠ 0 := fun z hz h0 => by
        have h3 := congrArg re h0
        rw [sub_re, zero_re] at h3
        linarith [hre z hz, le_abs_self dN.re, neg_abs_le bN.re]
      have hq : ∀ z ∈ band HH X₃, ∀ c : ℂ, δ' ≤ ‖α - c‖ / 100 → α - c ≠ 0 →
          ‖(Ψ z - c) / (α - c) - 1‖ ≤ 1 / 100 := fun z hz c hc hc0 => by
        have h0 := norm_pos_iff.2 hc0
        rw [div_sub_one hc0, norm_div, sub_sub_sub_cancel_right, div_le_iff₀ h0]
        linarith [hΨα z hz]
      have hzd' : ∀ z ∈ band HH X₃, Ψ z - Ψ dN ≠ 0 := fun z hz h0 => by
        have := hq z hz _ hδd hαd
        rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
        norm_num at this
      refine h_var (convex_segment (𝕜 := ℝ) (Γ t) (Γ' t)).isPreconnected (U := band HH X)
        (hsub.trans fun z hz => ⟨hz.1, (le_max_left _ _).trans_lt hz.2⟩) (c := (α - Ψ bN) / (α - Ψ dN)) hH hHe hbU hdU
        hΨc (div_ne_zero hαb hαd) (fun z hz => norm_pos_iff.1 (by linarith [hzb z (hsub hz)])) (fun z hz => hzd z (hsub hz))
        (fun z hz => hzd' z (hsub hz)) (fun z hz => ?_) (fun z hz => ?_) _ (left_mem_segment ℝ _ _) _
        (right_mem_segment ℝ _ _)
      · have h3 := hq z (hsub hz) _ hδb hαb
        have h4 := hq z (hsub hz) _ hδd hαd
        set v := (Ψ z - Ψ dN) / (α - Ψ dN) with hv
        have hv0 : v ≠ 0 := div_ne_zero (hzd' z (hsub hz)) hαd
        have h5 : 99 / 100 ≤ ‖v‖ := by
          have := norm_sub_norm_le (1:ℂ) v
          rw [norm_one, norm_sub_rev] at this; linarith
        have h6 : (Ψ z - Ψ bN) / (Ψ z - Ψ dN) / ((α - Ψ bN) / (α - Ψ dN)) = (Ψ z - Ψ bN) / (α - Ψ bN) / v := by
          rw [hv]; have := hzd' z (hsub hz); field_simp
        rw [h6, div_sub_one hv0, norm_div, div_le_iff₀ (by linarith)]
        have h7 := norm_sub_le ((Ψ z - Ψ bN) / (α - Ψ bN) - 1) (v - 1)
        rw [sub_sub_sub_cancel_right] at h7
        linarith
      · have h1 := hzb z (hsub hz)
        have h3 : 0 < ‖z - bN‖ := by linarith
        rw [ratio_sub_one (norm_pos_iff.1 h3), div_le_iff₀ h3]
        linarith
  -- the limit
  have hsh : ∀ {g : ℝ → ℂ} {c : ℂ}, Tendsto g atTop (𝓝 c) → Tendsto (fun t : ℝ => g (t - N)) atTop (𝓝 c) := fun hg =>
    hg.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hfin : ‖(k * (2 * π * I) : ℂ) - 0‖ ≤ 3 := by
    refine le_of_tendsto ((hsh hℓtop).sub (hsh hℓtop')).norm ?_
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop ((X₃ + M + M' + 1) / m)] with t ht1 ht2
    rw [div_le_iff₀ hm, mul_comm] at ht2
    obtain ⟨w1, w2⟩ := w1 t ht2
    have e : ℓ (t - N) - ℓ' (t - N) = ℓ (T₀ - N) - ℓ' (T₀ - N) - (L (Ψ (Γ T₀)) - L (Ψ (Γ' T₀)))
        + ((H (Γ T₀, bN) - H (Γ T₀, dN)) - (H (Γ' T₀, bN) - H (Γ' T₀, dN))) + (L (Ψ (Γ t)) - L (Ψ (Γ' t)))
        - ((H (Γ t, bN) - H (Γ t, dN)) - (H (Γ' t, bN) - H (Γ' t, dN))) := by
      linear_combination e1 t ht1 - e2 t ht1
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) w2).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) w1) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) v2) le_rfl) le_rfl).trans ?_
    linarith [norm_sub_le (ℓ (T₀ - N)) (ℓ' (T₀ - N))]
  have hk : k = 0 := by
    by_contra hk
    have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_intCast, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hfin
    simp only [Complex.norm_ofNat, mul_one] at hfin
    nlinarith [Real.pi_gt_three]
  rw [hk, Int.cast_zero, zero_mul] at hℓtop
  exact ⟨ℓ, hℓc, hℓe, hℓtop, hℓbot⟩

end Julia

/-! ### The part of the cylinder below a loop -/

lemma cylMap_add_int (z : ℂ) (k : ℤ) : cylMap (z + k) = cylMap z := by
  rw [cylMap, cylMap, exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; ring⟩

lemma cylMap_eq {z w : ℂ} (h : cylMap z = cylMap w) : ∃ k : ℤ, z = w + k := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨-k, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
  push_cast
  linear_combination -hk

lemma norm_cylMap (z : ℂ) : ‖cylMap z‖ = Real.exp (2 * π * z.im) := by
  rw [cylMap, norm_exp]; congr 1; simp

lemma cylMap_cont : Continuous cylMap := by unfold cylMap; fun_prop

lemma cylMap_open : IsOpenMap cylMap := by
  have h0 : (-2 * π * I : ℂ) ≠ 0 := by
    have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
  exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ h0).isOpenMap

/-- A point of the component of the lower end of the cylinder in the complement of the image of `Γ` is on the same side
of `Γ` as the points far below. -/
lemma same_of_component {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) {K₀ : Set ℂ} (hK₀ : IsClosed K₀) (h0 : (0:ℂ) ∉ K₀)
    (hΓ : ∀ t, cylMap (Γ t) ∈ K₀) {c : ℂ} (hc : ∀ t, c.im < (Γ t).im) {b : ℂ}
    (hb : cylMap b ∈ connectedComponentIn K₀ᶜ 0) : Same Γ b c := by
  set W := connectedComponentIn K₀ᶜ 0
  have hWK : W ⊆ K₀ᶜ := connectedComponentIn_subset _ _
  have hball : ∀ z₀, ∀ δ, ball z₀ δ ⊆ cylMap ⁻¹' K₀ᶜ → ∀ w ∈ ball z₀ δ, ∀ k : ℤ,
      Same Γ (z₀ + k) (w + k) ∧ Same Γ (w + k) (z₀ + k) := by
    intro z₀ δ hb w hw k
    have hsub : ball (z₀ + k) δ ⊆ (range Γ)ᶜ := by
      rintro _ hv ⟨t, rfl⟩
      have h1 : Γ t - k ∈ ball z₀ δ := by
        rw [mem_ball_iff_norm] at hv ⊢; rwa [sub_sub, add_comm (k:ℂ)]
      have h2 := hb h1
      rw [mem_preimage, ← cylMap_add_int _ k, sub_add_cancel] at h2
      exact h2 (hΓ t)
    have h1 : w + k ∈ ball (z₀ + k) δ := by
      rw [mem_ball_iff_norm] at hw ⊢; rwa [add_sub_add_right_eq_sub]
    have h2 : z₀ + k ∈ ball (z₀ + k) δ := mem_ball_self ((norm_nonneg _).trans_lt (mem_ball_iff_norm.1 hw))
    exact ⟨h.same_of_preconnected (convex_ball _ _).isPreconnected hsub h2 h1,
      h.same_of_preconnected (convex_ball _ _).isPreconnected hsub h1 h2⟩
  have hne : ∀ {z}, cylMap z ∈ K₀ᶜ → ∀ t, Γ t ≠ z := fun hz t e => hz (e ▸ hΓ t)
  have key := isPreconnected_connectedComponentIn.induction₂ (s := W)
    (fun ξ ξ' => (∀ z, cylMap z = ξ → Same Γ z c) ↔ (∀ z, cylMap z = ξ' → Same Γ z c)) ?_
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) (mem_connectedComponentIn h0) hb
  · exact key.1 (fun z hz => absurd hz (exp_ne_zero _)) b rfl
  · intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      -- points far below
      have h1 : ball (0:ℂ) (Real.exp (2 * π * c.im)) ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (Real.exp_pos _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with ξ' hξ'
      refine ⟨fun _ z hz => ?_, fun _ z hz => absurd hz (exp_ne_zero _)⟩
      rw [mem_ball_zero_iff, ← hz, norm_cylMap, Real.exp_lt_exp] at hξ'
      have h2 : z.im < c.im := lt_of_mul_lt_mul_left hξ' (by positivity)
      refine h.same_of_preconnected (A := {z | z.im ≤ c.im}) (convex_halfSpace_im_le c.im).isPreconnected ?_ h2.le (show c.im ≤ c.im from le_rfl)
      rintro _ hv ⟨t, rfl⟩
      exact absurd (hc t) (not_lt.2 hv)
    · obtain ⟨z₀, rfl⟩ : ∃ z₀, cylMap z₀ = ξ := by
        refine ⟨log ξ / (-2 * π * I), ?_⟩
        have h0 : (-2 * π * I : ℂ) ≠ 0 := by
          have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
        rw [cylMap, mul_div_cancel₀ _ h0, exp_log hξ0]
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hK₀.isOpen_compl.preimage cylMap_cont) z₀ (hWK hξ)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cylMap_open.image_mem_nhds (ball_mem_nhds z₀ hδ))] with ξ' hξ'
      obtain ⟨w, hw, rfl⟩ := hξ'
      constructor
      · intro hQ z hz
        obtain ⟨k, rfl⟩ := cylMap_eq hz
        exact (hball z₀ δ hb w hw k).2.trans (hne (by rw [cylMap_add_int]; exact hWK hξ)) (hQ _ (cylMap_add_int _ _))
      · intro hQ z hz
        obtain ⟨k, rfl⟩ := cylMap_eq hz
        exact (hball z₀ δ hb w hw k).1.trans (hne (by rw [cylMap_add_int]; exact hb hw)) (hQ _ (cylMap_add_int _ _))

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

lemma below_pos (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {p : ℝ → ℂ} {m : ℕ} (hm : 0 < m)
    (hp : ContinuousOn p (Icc 0 1)) (hpE : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ hornDom f^[n] Ψ D₀) (h01 : p 1 = p 0 + m) :
    connectedComponentIn (cylMap ∘ p '' Icc (0:ℝ) 1)ᶜ 0 ⊆ cyl (hornDom f^[n] Ψ D₀) := by
  set E := hornDom f^[n] Ψ D₀ with hE
  set K₀ := cylMap ∘ p '' Icc (0:ℝ) 1 with hK₀
  set Γ : ℝ → ℂ := fun t => (p (Int.fract t) - m * ((Int.fract t : ℝ) : ℂ)) + m * t with hΓ
  have hΓe : ∀ t, Γ t = p (Int.fract t) + ((m * ⌊t⌋ : ℤ) : ℂ) := fun t => by
    have : (t : ℂ) = ((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ) := by
      have := Int.fract_add_floor t
      exact_mod_cast this.symm
    simp only [hΓ]
    conv_lhs => rw [this]
    push_cast
    rw [show ((Int.fract t : ℝ) : ℂ) = (Int.fract t : ℝ) from rfl]
    simp only [← ofReal_intCast, ← ofReal_add, Int.fract_add_floor]
    push_cast
    linear_combination (m : ℂ) * this
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0:ℝ) 1 := fun t => ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hL : Line Γ m := by
    refine ⟨?_, hm, fun t => ?_⟩
    · refine Continuous.add ?_ (by fun_prop)
      exact ContinuousOn.comp_fract'' (f := fun s : ℝ => p s - m * (s : ℂ)) (hp.sub (by fun_prop)) (by simp [h01])
    · simp only [hΓ, Int.fract_add_one]; push_cast; ring
  have hΓE : ∀ t, Γ t ∈ E := fun t => by rw [hΓe]; exact (T.horn.add_int _ _).2 (hpE _ (hfr t))
  have hΓK : ∀ t, cylMap (Γ t) ∈ K₀ := fun t => by rw [hΓe, cylMap_add_int]; exact ⟨_, hfr t, rfl⟩
  have hK₀c : IsClosed K₀ := (isCompact_Icc.image_of_continuousOn (cylMap_cont.comp_continuousOn hp)).isClosed
  have h0 : (0:ℂ) ∉ K₀ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  intro ξ hξ
  by_contra hξE
  have hξ0 : ξ ≠ 0 := fun h => hξE (Or.inl h)
  obtain ⟨b, rfl⟩ : ∃ z₀, cylMap z₀ = ξ := by
    refine ⟨log ξ / (-2 * π * I), ?_⟩
    have h0 : (-2 * π * I : ℂ) ≠ 0 := by
      have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
    rw [cylMap, mul_div_cancel₀ _ h0, exp_log hξ0]
  have hbE : b ∉ E := fun h => hξE (Or.inr ⟨b, h, rfl⟩)
  obtain ⟨M, hM0, hM⟩ := hL.bound
  have hMi : ∀ t, |(Γ t).im| ≤ M := fun t => by
    have := (abs_im_le_norm _).trans (hM t)
    simpa using this
  have hY := T.one_le
  set c : ℂ := (-(M + Y + 1) : ℝ) * I with hc
  set d : ℂ := ((M + Y + 1 : ℝ) : ℂ) * I with hd
  have hci : c.im = -(M + Y + 1) := by simp [hc]
  have hdi : d.im = M + Y + 1 := by simp [hd]
  have hdE : d ∉ E := T.upper d (by rw [hdi]; linarith)
  have hcΓ : ∀ t, c.im < (Γ t).im := fun t => by rw [hci]; linarith [(abs_le.1 (hMi t)).1]
  have hdΓ : ∀ t, (Γ t).im < d.im := fun t => by rw [hdi]; linarith [(abs_le.1 (hMi t)).2]
  have hbc : Same Γ b c := same_of_component hL hK₀c h0 hΓK hcΓ hξ
  have hne : ∀ {z}, z ∉ E → ∀ t, Γ t ≠ z := fun hz t e => hz (e ▸ hΓE t)
  obtain ⟨b', hb', hbb⟩ := J.escape T hL hΓE hbE
  obtain ⟨d', hd', hdd⟩ := J.escape T hL hΓE hdE
  have hb'E : b' ∉ E := fun h => hb' (J.E_fill h)
  have hd'E : d' ∉ E := fun h => hd' (J.E_fill h)
  -- the line `Γ'` far below
  set h₁ := Y + |b'.im| + |d'.im| + 1 with hh₁
  have hL' : Line (fun t : ℝ => (m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I) m :=
    ⟨by fun_prop, hm, fun t => by push_cast; ring⟩
  have him : ∀ t : ℝ, ((m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I).im = -h₁ := fun t => by simp
  have hs' : Same (fun t : ℝ => (m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I) b' d' := by
    refine hL'.same_of_preconnected (A := {z | -h₁ < z.im}) (convex_halfSpace_im_gt _).isPreconnected ?_ ?_ ?_
    · rintro _ hv ⟨t, rfl⟩
      rw [mem_ofPred_eq, him] at hv; exact lt_irrefl _ hv
    · rw [mem_ofPred_eq]; linarith [neg_abs_le b'.im, abs_nonneg d'.im]
    · rw [mem_ofPred_eq]; linarith [neg_abs_le d'.im, abs_nonneg b'.im]
  have hs := J.transfer T hL hL' hΓE (fun t => (T.lower _ (by
    rw [him]; linarith [abs_nonneg d'.im, abs_nonneg b'.im])).1) hb' hd' hs'
  have hbd : Same Γ b d := (hbb.trans (hne hb'E) hs).trans (hne hd'E) hdd.symm
  exact hL.not_same hcΓ hdΓ (hbc.symm.trans (hne hbE) hbd)

/-- **The topological step of Lemma 21.1** ("We show that the part of the plane below `Γ` lies in `E`"). -/
theorem below (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) : Below (hornDom f^[n] Ψ D₀) := by
  intro p m hp hpE hm h01
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k := ⟨m.natAbs, by omega⟩
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := J.below_pos T (p := fun t => p (1 - t)) (m := k) (by omega) (hp.comp (by fun_prop) hr)
      (fun t ht => hpE _ (hr ht)) (by simp only [sub_self, sub_zero, h01]; push_cast; ring)
    convert this using 3
    ext ξ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hr ht, by simp [cylMap]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hr ht, by simp [cylMap]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.natAbs, by omega⟩
    exact J.below_pos T (m := k) (by omega) hp hpE (by simpa using h01)

end Julia

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

/-- **Lemma 21.1** for the horn map at the root: `V` is the component of `z₀` in `{z ∈ E : Re G(z) > 1}` or in
`{z ∈ E : Re G(z) < -1}`. -/
theorem lemma_21_1 (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {V : Set ℂ} {z₀ : ℂ}
    (hV : V = connectedComponentIn {z ∈ hornDom f^[n] Ψ D₀ | 1 < (hornG f^[n] Ψ φ D₀ z).re} z₀ ∨
      V = connectedComponentIn {z ∈ hornDom f^[n] Ψ D₀ | (hornG f^[n] Ψ φ D₀ z).re < -1} z₀) :
    (∀ z ∈ V, ∀ z' ∈ V, ∀ m : ℤ, z' - z = m → z' = z) ∧ (∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) ∧
      volume V ≤ ENNReal.ofReal (2 * Y) :=
  T.horn.lemma_21_1 (J.below T) hV

/-- **Lemma 21.2** for the objects at the root. `A` and `j₀` depend only on `cΩ, aΩ, CΩ, Y`. -/
theorem lemma_21_2 (cΩ aΩ CΩ Y : ℝ) (hc : 0 < cΩ) (hc' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, ∃ j₀ : ℕ, 0 < A ∧ ∀ (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Julia f n Ψ D₀ → InvLemma f n Ψ φ Ω cΩ A j₀ := by
  obtain ⟨A, j₀, hA, h⟩ := Root.lemma_21_2 cΩ aΩ CΩ Y hc hc' hCΩ
  exact ⟨A, j₀, hA, fun f n Ψ φ D₀ Ω T J => h f n Ψ φ D₀ Ω T (J.below T)⟩

end Julia

end GeneralMultibrot.SatelliteChains


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
