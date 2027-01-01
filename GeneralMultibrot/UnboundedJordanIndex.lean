/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296
MLC/ContainB.lean and PlaneRestA.lean.
Actual Jordan winding sign from proved Schoenflies and conformal disk
chart; no assumed JordanIndex. -/
module
public import GeneralMultibrot.UnboundedPLYNetLoop

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedJordanIndex
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedOuterBoundaryGraph (wind_int)
open GeneralMultibrot.UnboundedPLYEnclosingLoop (jordan_disk_sides)
open GeneralMultibrot.UnboundedPLYNetLoop (exists_log_disk)
set_option maxHeartbeats 2000000
lemma cont_inv {K : Set ℂ} (hK : IsCompact K) {G : ℂ → ℂ} (hG : ContinuousOn G K) (hi : InjOn G K) : ContinuousOn (invFunOn G K) (G '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨G '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (hG.mono inter_subset_left)).isClosed, ?_⟩
  ext w; constructor
  · rintro ⟨h, t, ht, rfl⟩
    have h : invFunOn G K (G t) ∈ C := h
    rw [hi.leftInvOn_invFunOn ht] at h; exact ⟨⟨t, ⟨ht, h⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨by change invFunOn G K (G t) ∈ C; rw [hi.leftInvOn_invFunOn ht.1]; exact ht.2, h⟩

lemma wind_circle_ne {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1) : wind u 0 ≠ 0 := by
  intro h
  obtain ⟨L, h1, h2⟩ := exists_log_path hu (q := 0) fun t ht h0 => by have := hn t ht; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h3 := wind_eq h1 h2
  rw [h, mul_zero, sub_eq_zero] at h3
  simp only [sub_zero] at h2
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (L t).re = 0 := fun t ht => by
    have := hn t ht; rwa [← h2 t ht, Complex.norm_exp, Real.exp_eq_one_iff] at this
  set g : ℝ → ℝ := fun t => (L t).im with hg
  have hgc : ContinuousOn g (Icc 0 1) := continuous_im.comp_continuousOn h1
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = g t → u s = u t := fun s hs t ht he => by
    rw [← h2 s hs, ← h2 t ht]; congr 1; exact Complex.ext (by rw [hre s hs, hre t ht]) he
  have hg01 : g 0 = g 1 := by simp only [hg]; rw [h3]
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : g 0 ≠ g (1 / 2) := fun he => by
    have := hi (by norm_num) (by norm_num) (key 0 (by norm_num) _ hm he); norm_num at this
  set m := (g 0 + g (1 / 2)) / 2 with hmd
  have hs1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hs2 : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hu1 : m ∈ uIcc (g 0) (g (1 / 2)) := by
    rw [mem_uIcc]; rcases le_total (g 0) (g (1 / 2)) with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hu2 : m ∈ uIcc (g (1 / 2)) (g 1) := by rw [← hg01, uIcc_comm]; exact hu1
  obtain ⟨s, hs, e1⟩ := intermediate_value_uIcc (hgc.mono (by rw [uIcc_of_le (by norm_num)]; exact hs1)) hu1
  obtain ⟨t, ht, e2⟩ := intermediate_value_uIcc (hgc.mono (by rw [uIcc_of_le (by norm_num)]; exact hs2)) hu2
  rw [uIcc_of_le (by norm_num)] at hs ht
  have hsm : s ≠ 1 / 2 := fun h => hne (by rw [h] at e1; linarith)
  have htm : t ≠ 1 := fun h => hne (by rw [h, ← hg01] at e2; linarith)
  have hs' : s < 1 / 2 := lt_of_le_of_ne hs.2 hsm
  have h5 := hi ⟨hs.1, by linarith⟩ ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htm⟩ (key s (hs1 hs) t (hs2 ht) (by rw [e1, e2]))
  linarith [ht.1]

/-- a simple closed curve in the unit circle winds once about `0` -/
lemma wind_circle {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (h01 : u 0 = u 1) (hi : InjOn u (Ico 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1) : wind u 0 = 1 ∨ wind u 0 = -1 := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := fun t ht h0 => by have := hn t ht; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨n, hN⟩ := wind_int hu h01 hoff
  have hne := wind_circle_ne hu hi hn
  obtain ⟨L, h1, h2⟩ := exists_log_path hu (q := 0) hoff
  have h3 := wind_eq h1 h2
  simp only [sub_zero] at h2
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (L t).re = 0 := fun t ht => by
    have := hn t ht; rwa [← h2 t ht, Complex.norm_exp, Real.exp_eq_one_iff] at this
  have hp := Real.pi_pos
  have h4 : (L 1).im - (L 0).im = 2 * π * n := by
    have := congrArg Complex.im h3; rw [hN] at this; simpa using this
  have hn0 : n ≠ 0 := fun h => hne (by rw [hN, h, Int.cast_zero])
  -- a value one turn after the start is not taken before the end
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → (L 0).im + 2 * π * e ∈ uIcc (L 0).im (L 1).im → (L 0).im + 2 * π * e = (L 1).im := fun e he hm => by
    obtain ⟨t, ht, e1⟩ := intermediate_value_uIcc (f := fun t => (L t).im) (by rw [uIcc_of_le zero_le_one]; exact continuous_im.comp_continuousOn h1) hm
    rw [uIcc_of_le zero_le_one] at ht
    beta_reduce at e1
    have h5 : L t = L 0 + 2 * π * e * I := Complex.ext (by simp [hre t ht, hre 0 h00]) (by simp [e1])
    have h6 : u t = u 0 := by
      rw [← h2 t ht, ← h2 0 h00, h5, exp_add]
      rcases he with rfl | rfl
      · rw [ofReal_one, mul_one, exp_two_pi_mul_I, mul_one]
      · rw [show (2 * π * ((-1 : ℝ) : ℂ) * I : ℂ) = -(2 * π * I) by push_cast; ring, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    rcases ht.2.lt_or_eq with h7 | h7
    · have := hi ⟨ht.1, h7⟩ ⟨le_rfl, one_pos⟩ h6
      rw [this] at e1
      rcases he with rfl | rfl <;> · exfalso; linarith
    · rw [← e1, h7]
  rcases lt_or_gt_of_ne hn0 with h | h
  · right
    have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have h5 := key (-1) (Or.inr rfl) (by rw [mem_uIcc]; right; constructor <;> nlinarith)
    have h6 : (n : ℝ) = -1 := by
      have : 2 * π * ((n : ℝ) + 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
    rw [hN]; exact_mod_cast h6
  · left
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
    have h5 := key 1 (Or.inl rfl) (by rw [mem_uIcc]; left; constructor <;> nlinarith)
    have h6 : (n : ℝ) = 1 := by
      have : 2 * π * ((n : ℝ) - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
    rw [hN]; exact_mod_cast h6


/-- All omitted points have winding zero or a single common sign. -/
def JordanIndex : Prop := ∀ J : ℝ → ℂ, ContinuousOn J (Icc 0 1) → J 0 = J 1 → InjOn J (Ico 0 1) →
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ q : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) → wind J q = 0 ∨ wind J q = ε

/-- The actual Jordan index theorem. -/
theorem jordan_index : JordanIndex := by
  intro J hJ h01 hi
  have hC:=TauCeti.isJordanCurve_image_Icc one_pos hJ h01 hi
  obtain ⟨g,hg,hgb,_⟩:=hC.exists_homeomorph_image_sphere
  obtain ⟨hoff,hout,hin⟩:=jordan_disk_sides hJ h01 hg
  have hp : g 0 ∈ TauCeti.filledHull (J '' Icc 0 1) \ (J '' Icc 0 1):=hgb ▸ mem_image_of_mem g (mem_ball_self one_pos)
  obtain ⟨G,g1,g3,_,gS,g4,e,he⟩:=hC.exists_homeomorph_closedBall_filledHull hp
  have g2 : InjOn G (closedBall (0:ℂ) 1):=by
    intro u hu v hv h
    have h' : e ⟨u,hu⟩ = e ⟨v,hv⟩ := Subtype.ext (by rw [he,he];exact h)
    exact congrArg Subtype.val (e.injective h')
  have g6 : G '' sphere 0 1=J '' Icc 0 1:=gS.image_eq
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hsub : (sphere (0 : ℂ) 1) ⊆ closedBall 0 1 := sphere_subset_closedBall
  set v : ℝ → ℂ := fun t => invFunOn G (closedBall 0 1) (J t) with hv
  have hJm : MapsTo J (Icc 0 1) (G '' closedBall 0 1) := fun t ht => image_mono hsub (g6 ▸ mem_image_of_mem J ht)
  have hvc : ContinuousOn v (Icc 0 1) := (cont_inv (isCompact_closedBall _ _) g1 g2).comp hJ hJm
  have hGv : ∀ t ∈ Icc (0 : ℝ) 1, G (v t) = J t := fun t ht => invFunOn_eq (hJm ht)
  have hvn : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ = 1 := fun t ht => by
    obtain ⟨y, hy, he⟩ : J t ∈ G '' sphere 0 1 := g6 ▸ mem_image_of_mem J ht
    have : v t = y := by simp only [hv]; rw [← he]; exact g2.leftInvOn_invFunOn (hsub hy)
    rw [this]; simpa using hy
  have hvw := wind_circle hvc (by simp only [hv]; rw [h01]) (fun s hs t ht h => hi hs ht (by rw [← hGv s (Ico_subset_Icc_self hs), ← hGv t (Ico_subset_Icc_self ht)]; exact congrArg G h)) hvn
  -- `G u - G 0 = u k(u)`
  have hkc : ContinuousOn (dslope G 0) (closedBall 0 1) := fun u hu => by
    rcases eq_or_ne u 0 with rfl | h
    · exact (continuousAt_dslope_same.2 (g3.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).continuousWithinAt
    · exact ((continuousWithinAt_dslope_of_ne h).2 (g1 u hu))
  have hk0 : ∀ u ∈ closedBall (0 : ℂ) 1, dslope G 0 u ≠ 0 := fun u hu h => by
    rcases eq_or_ne u 0 with rfl | hne
    · rw [dslope_same] at h
      exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball g3 (g2.mono ball_subset_closedBall) (mem_ball_self one_pos) h
    · rw [dslope_of_ne _ hne, slope_def_field, div_eq_zero_iff] at h
      rcases h with h | h
      · exact hne (g2 hu h00 (sub_eq_zero.1 h))
      · exact hne (by simpa using h)
  have hku : ∀ u, G u - G 0 = u * dslope G 0 u := fun u => by have := sub_smul_dslope G 0 u; rw [sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨M,m1,m2⟩:=exists_log_disk hkc (w:=0) (fun u hu=>hk0 u (mem_closedBall_zero_iff.mpr hu))
  simp only [sub_zero] at m2
  obtain ⟨L, l1, l2⟩ := exists_log_path hvc (q := 0) fun t ht h0 => by have := hvn t ht; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hvm : MapsTo v (Icc 0 1) (closedBall 0 1) := fun t ht => by rw [mem_closedBall_zero_iff, hvn t ht]
  have e1 := wind_eq l1 l2
  have e2 := wind_eq (J := J) (q := g 0) (L := fun t => L t + M (v t)) (l1.add (m1.comp hvc hvm)) fun t ht => by
    rw [exp_add, l2 t ht, m2 (v t) (mem_closedBall_zero_iff.mp (hvm ht)), sub_zero, ← hku, hGv t ht, g4]
  have hv01 : v 1 = v 0 := by simp only [hv]; rw [h01]
  beta_reduce at e2
  rw [hv01] at e2
  have hw : wind J (g 0) = wind v 0 := mul_left_cancel₀ two_pi_I_ne_zero (by rw [← e1, ← e2]; ring)
  refine ⟨wind J (g 0), by rw [hw]; exact hvw, fun q hq => ?_⟩
  rcases lt_trichotomy ‖g.symm q‖ 1 with h | h | h
  · right; have := hin (g.symm q) 0 h (by simp); rwa [g.apply_symm_apply] at this
  · obtain ⟨t, ht, he⟩ : q ∈ J '' Icc 0 1 := hg ▸ ⟨g.symm q, by simpa using h, g.apply_symm_apply q⟩
    exact absurd he (hq t ht)
  · left; have := hout _ h; rwa [g.apply_symm_apply] at this


end GeneralMultibrot.UnboundedJordanIndex
