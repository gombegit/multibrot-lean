/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/ArmLoop.lean winding section,
AnnulC.lean free homotopy definition, AnnulD.lean winding square and homotopy,
Apache-2.0. Actual winding via lifted logarithms and actual homotopy invariance.
-/
module
public import GeneralMultibrot.CanonicalIdealA
public import Mathlib.Analysis.Complex.BranchLogRoot
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalIdeal
lemma exp_inj_near (z : ℂ) : ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn exp V := by
  have h1 := ((hasStrictDerivAt_exp z).hasStrictFDerivAt_equiv (exp_ne_zero z)).eventually_left_inverse
  obtain ⟨V, hV, hVo, hz⟩ := _root_.eventually_nhds_iff.1 h1
  exact ⟨V, hVo, hz, fun x hx y hy hxy => by rw [← hV x hx, ← hV y hy, hxy]⟩

/-- Two branches of a logarithm differ by a constant. -/
lemma log_unique {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S) {L₁ L₂ : T → ℂ} (h₁ : ContinuousOn L₁ S)
    (h₂ : ContinuousOn L₂ S) (he : ∀ t ∈ S, exp (L₁ t) = exp (L₂ t)) {x y : T} (hx : x ∈ S) (hy : y ∈ S) :
    L₁ y - L₁ x = L₂ y - L₂ x := by
  have h0 : exp (L₁ x - L₂ x) = 1 := by rw [exp_sub, he x hx, div_self (exp_ne_zero _)]
  have := local_lift_eq hS (q := exp) h₁ (g := fun t => L₂ t + (L₁ x - L₂ x)) (h₂.add continuousOn_const) (fun t _ => exp_inj_near _)
    (fun t ht => by rw [exp_add, h0, mul_one, he t ht]) hx (by ring) y hy
  rw [this]; ring

lemma two_pi_le {z : ℂ} (h : exp z = 1) (h0 : z ≠ 0) : 2 * π ≤ ‖z‖ := by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
  have hm0 : m ≠ 0 := fun h => h0 (by rw [hm, h]; simp)
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have h2 : ‖z‖ = |(m : ℝ)| * (2 * π) := by
    rw [hm, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [h2]; nlinarith [Real.pi_pos]

lemma simply_univ : IsSimplyConnected (univ : Set ℝ) := by
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  unfold IsSimplyConnected; infer_instance

lemma exists_log_path {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {q : ℂ} (hq : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q := by
  set g : ℝ → ℂ := IccExtend (zero_le_one' ℝ) ((Icc 0 1).domRestrict J) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.1 hJ).Icc_extend'
  have hge : ∀ t ∈ Icc (0 : ℝ) 1, g t = J t := fun t ht => IccExtend_of_mem _ _ ht
  have hne : ∀ t, g t - q ≠ 0 := fun t => sub_ne_zero.2 (hq _ (projIcc 0 1 zero_le_one t).2)
  obtain ⟨L, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ) (U := univ) simply_univ isOpen_univ
    (g := fun t => g t - q) (by fun_prop) (by rintro ⟨t, -, ht⟩; exact hne t ht)
  exact ⟨L, h1.mono (subset_univ _), fun t ht => by rw [← hge t ht]; exact h2 (mem_univ t)⟩

/-- The winding number about `q` of a closed path `J` on `[0, 1]` that omits `q`. -/
noncomputable def wind (J : ℝ → ℂ) (q : ℂ) : ℂ :=
  open Classical in if h : ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q then
    (h.choose 1 - h.choose 0) / (2 * π * I) else 0

lemma wind_eq {J : ℝ → ℂ} {q : ℂ} {L : ℝ → ℂ} (h1 : ContinuousOn L (Icc 0 1)) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q) :
    L 1 - L 0 = 2 * π * I * wind J q := by
  have h : ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q := ⟨L, h1, h2⟩
  rw [wind, dite_eq_left h, mul_div_cancel₀ _ two_pi_I_ne_zero]
  exact log_unique isPreconnected_Icc h1 h.choose_spec.1 (fun t ht => by rw [h2 t ht, h.choose_spec.2 t ht])
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- the winding number is locally constant off the curve -/
lemma wind_const {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : ∀ q ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : wind J x = wind J y := by
  have hloc : ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, wind J q' = wind J q := fun q hq => by
    have hc : IsCompact (J '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hJ
    have hq' : q ∉ J '' Icc 0 1 := by rintro ⟨t, ht, h⟩; exact hd q hq t ht h
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl q hq'
    have hfar : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖J t - q‖ := fun t ht => by
      by_contra! h
      exact hb (by rwa [mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
    obtain ⟨L, h1, h2⟩ := exists_log_path hJ (hd q hq)
    filter_upwards [ball_mem_nhds q hδ] with q' hq'
    rw [mem_ball, dist_eq_norm] at hq'
    -- `log (1 - (q' - q) / (J - q))`
    have hs : ∀ t ∈ Icc (0 : ℝ) 1, J t - q ≠ 0 ∧ 1 - (q' - q) / (J t - q) ∈ slitPlane := fun t ht => by
      have h3 := hfar t ht
      refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
      have h4 : ‖(q' - q) / (J t - q)‖ < 1 := by rw [norm_div, div_lt_one (by linarith)]; linarith
      left
      have := re_le_norm ((q' - q) / (J t - q))
      rw [sub_re, one_re]; linarith
    have h5 : ContinuousOn (fun t => L t + log (1 - (q' - q) / (J t - q))) (Icc 0 1) := by
      have k1 : ContinuousOn (fun t => J t - q) (Icc 0 1) := hJ.sub continuousOn_const
      have k2 : ContinuousOn (fun t => (q' - q) / (J t - q)) (Icc 0 1) :=
        ContinuousOn.div (f := fun _ => q' - q) continuousOn_const k1 fun t ht => (hs t ht).1
      have k3 : ContinuousOn (fun t => 1 - (q' - q) / (J t - q)) (Icc 0 1) :=
        ContinuousOn.sub (f := fun _ => (1 : ℂ)) continuousOn_const k2
      exact h1.add (ContinuousOn.clog k3 fun t ht => (hs t ht).2)
    have h8 : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t + log (1 - (q' - q) / (J t - q))) = J t - q' := fun t ht => by
      rw [exp_add, exp_log (slitPlane_ne_zero (hs t ht).2), h2 t ht, mul_sub, mul_div_cancel₀ _ (hs t ht).1]; ring
    have h6 := wind_eq (J := J) (q := q') (L := fun t => L t + log (1 - (q' - q) / (J t - q))) h5 h8
    have h7 := wind_eq h1 h2
    simp only [h01] at h6
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [← h6, ← h7]; ring
  have key : IsLocallyConstant fun q : S => wind J q := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨q, hq⟩
    have := (hloc q hq).filter_mono (nhdsWithin_le_nhds (s := S))
    rw [nhdsWithin_eq_map_subtype_coe hq] at this
    exact this
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact key.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩


/-- `γ₀` and `γ₁` are freely homotopic in `Y`, as closed curves on `[0, 1]`. -/
def FreeHtpy (Y : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) : Prop := ∃ H : ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1) ∧ MapsTo H (Icc 0 1 ×ℂ Icc 0 1) Y ∧
  (∀ t ∈ Icc (0 : ℝ) 1, H (t * I) = γ₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (1 + t * I) = γ₁ t) ∧ ∀ s ∈ Icc (0 : ℝ) 1, H (s + I) = H s


lemma z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
lemma z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

lemma wind_far {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {q : ℂ} (hq : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ < ‖q‖) : wind J q = 0 := by
  have hq0 : q ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hq 0 z0))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - J t / q ∈ slitPlane := fun t ht => by
    left
    have h1 : ‖J t / q‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hq0)]; exact hq t ht
    have := re_le_norm (J t / q)
    rw [sub_re, one_re]; linarith
  have h := wind_eq (J := J) (q := q) (L := fun t => log (-q) + log (1 - J t / q))
    (continuousOn_const.add ((continuousOn_const.sub (hJ.div_const q)).clog hs)) (fun t ht => by
      rw [exp_add, exp_log (neg_ne_zero.2 hq0), exp_log (slitPlane_ne_zero (hs t ht))]; field_simp; ring)
  simp only [h01, sub_self] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_pi_I_ne_zero

/-- a logarithm on the square -/
lemma exists_log_square {H : ℂ → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1)) (h0 : ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, H z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (Icc 0 1 ×ℂ Icc 0 1) ∧ ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, exp (L z) = H z := by
  set cl : ℂ → ℂ := fun z => ((projIcc (0 : ℝ) 1 zero_le_one z.re : ℝ) : ℂ) + ((projIcc (0 : ℝ) 1 zero_le_one z.im : ℝ) : ℂ) * I with hcl
  have hc : Continuous cl := by
    have a1 : Continuous fun z : ℂ => ((projIcc (0 : ℝ) 1 zero_le_one z.re : ℝ) : ℂ) := continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_re))
    have a2 : Continuous fun z : ℂ => ((projIcc (0 : ℝ) 1 zero_le_one z.im : ℝ) : ℂ) := continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_im))
    exact a1.add (a2.mul continuous_const)
  have hm : ∀ z, cl z ∈ Icc 0 1 ×ℂ Icc 0 1 := fun z => ⟨by simp [hcl], by simp [hcl]⟩
  have hid : ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, cl z = z := fun z hz => by
    simp only [hcl, projIcc_of_mem zero_le_one hz.1, projIcc_of_mem zero_le_one hz.2, re_add_im]
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ (g := fun z => H (cl z)) (hH.comp_continuous hc hm).continuousOn
    (by rintro ⟨z, -, h⟩; exact h0 _ (hm z) h)
  exact ⟨L, h1.mono (subset_univ _), fun z hz => by have := h2 (mem_univ z); simp only [Function.comp, hid z hz] at this; exact this⟩

lemma sq_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : (s + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := ⟨by simpa using hs, by simpa using ht⟩

/-- the winding number is invariant under free homotopy -/
lemma FreeHtpy.wind_eq {Y : Set ℂ} {a b : ℝ → ℂ} (h : FreeHtpy Y a b) {x : ℂ} (hx : x ∉ Y) : wind a x = wind b x := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L, k1, k2⟩ := exists_log_square (H := fun z => H z - x) (h1.sub continuousOn_const) fun z hz h0 => hx (sub_eq_zero.1 h0 ▸ h2 hz)
  have m0 : ∀ t ∈ Icc (0 : ℝ) 1, (t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by simpa using sq_mem z0 ht
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by simpa using sq_mem z1 ht
  have ms : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by simpa using sq_mem hs z0
  have ms' : ∀ s ∈ Icc (0 : ℝ) 1, (s + I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by simpa using sq_mem hs z1
  have e1 := GeneralMultibrot.CanonicalWinding.wind_eq (J := a) (q := x) (L := fun t : ℝ => L (t * I)) (k1.comp (by fun_prop) m0) fun t ht => by rw [k2 _ (m0 t ht), h3 t ht]
  have e2 := GeneralMultibrot.CanonicalWinding.wind_eq (J := b) (q := x) (L := fun t : ℝ => L (1 + t * I)) (k1.comp (by fun_prop) m1) fun t ht => by rw [k2 _ (m1 t ht), h4 t ht]
  have e3 := log_unique (S := Icc (0 : ℝ) 1) isPreconnected_Icc (L₁ := fun s : ℝ => L (s + I)) (L₂ := fun s : ℝ => L s) (k1.comp (by fun_prop) ms')
    (k1.comp (by fun_prop) ms) (fun s hs => by rw [k2 _ (ms' s hs), k2 _ (ms s hs), h5 s hs]) z0 z1
  simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, zero_add] at e1 e2 e3
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [← e1, ← e2]; linear_combination -e3

end GeneralMultibrot.CanonicalWinding
