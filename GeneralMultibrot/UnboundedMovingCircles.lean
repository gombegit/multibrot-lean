/- Degree-neutral comparison of images of all buffered circles
under genuine based lifts. Source Kurik Moving §8 (Apache-2.0).
The analytic lifted-motion QI and annular modulus estimates remain
explicit premises; no actual motion theorem is postulated. -/
module
public import GeneralMultibrot.UnboundedMotionDisplaceAux
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.UnboundedCenterPick
namespace GeneralMultibrot.UnboundedMovingCircles
set_option maxHeartbeats 2500000
lemma preconn_ball (r:ℝ):IsPreconnected (ball (0:ℂ) r):=(convex_ball _ _).isPreconnected

lemma dD_pick_sub {f : ℂ → ℂ} {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hf : DifferentiableOn ℂ f (ball 0 (1 - ε)))
    (hm : MapsTo f (ball 0 (1 - ε)) (ball 0 1)) {u v : ℂ} (hu : ‖u‖ ≤ 1 - 2 * ε) (hv : ‖v‖ ≤ 1 - 2 * ε)
    (h : dD u v ≤ M) : dD (f u) (f v) ≤ Real.log (4 * (1 + 64 * Real.exp M)) := by
  have hρ : 0 < 1 - ε := by linarith
  have hin : ∀ z : ℂ, ‖z‖ < 1 → ((1 - ε : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (1 - ε) := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  have hg : DifferentiableOn ℂ (fun z => f (((1 - ε : ℝ) : ℂ) * z)) (ball 0 1) :=
    hf.comp (by fun_prop) fun z hz => hin z (by simpa using hz)
  have hc : ((1 - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hn : ∀ w : ℂ, ‖w / ((1 - ε : ℝ) : ℂ)‖ = ‖w‖ / (1 - ε) := fun w => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hs : ∀ w : ℂ, ‖w‖ ≤ 1 - 2 * ε → ‖w / ((1 - ε : ℝ) : ℂ)‖ < 1 ∧
      1 - ‖w‖ ^ 2 ≤ 4 * (1 - ‖w / ((1 - ε : ℝ) : ℂ)‖ ^ 2) := fun w hw => by
    have h0 := norm_nonneg w
    rw [hn]
    have h1 : ‖w‖ / (1 - ε) < 1 := by rw [div_lt_one hρ]; linarith
    refine ⟨h1, ?_⟩
    have h2 : (1 - ‖w‖) / 2 ≤ 1 - ‖w‖ / (1 - ε) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hρ]; nlinarith
    have h3 : 0 ≤ ‖w‖ / (1 - ε) := by positivity
    nlinarith
  obtain ⟨u1, u2⟩ := hs u hu
  obtain ⟨v1, v2⟩ := hs v hv
  have h1 := dD_pick hg (fun z hz => by simpa using hm (hin z hz)) u1 v1
  simp only [mul_div_cancel₀ _ hc] at h1
  refine h1.trans (dD_of_sq u1 v1 (by positivity) ?_)
  have h2 := sq_of_dD (by linarith) (by linarith) h
  rw [← sub_div, hn, div_pow]
  have h3 : ‖u - v‖ ^ 2 ≤ 16 * Real.exp M * ((1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2) * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) := by
    refine h2.trans ?_
    have := (GeneralMultibrot.UnboundedCenterPick.pos u1).le; have := (GeneralMultibrot.UnboundedCenterPick.pos v1).le
    have := (GeneralMultibrot.UnboundedCenterPick.pos (show ‖v‖ < 1 by linarith)).le
    calc _ ≤ Real.exp M * ((4 * (1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) * (4 * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2))) := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  have h4 : (1 : ℝ) / 4 ≤ (1 - ε) ^ 2 := by nlinarith
  refine h3.trans ?_
  have h5 : 0 ≤ Real.exp M * ((1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2) * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) :=
    mul_nonneg (Real.exp_pos M).le (mul_nonneg (GeneralMultibrot.UnboundedCenterPick.pos u1).le (GeneralMultibrot.UnboundedCenterPick.pos v1).le)
  nlinarith


structure Circles (C C₁ ε b : ℝ) (nm : ℕ) (h g : ℤ → ℂ → ℂ) : Prop where
  nm_pos : 0 < nm
  cont : ∀ i, ContinuousOn (h i) (ball 0 1)
  maps : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, h i u ∈ ball (0 : ℂ) 1
  gcont : ∀ i, ContinuousOn (g i) (ball 0 1)
  gmaps : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, g i u ∈ ball (0 : ℂ) 1
  hg : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, h i (g i u) = u
  gh : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, g i (h i u) = u
  zero : ∀ i, h i 0 = 0
  per : ∀ i i', (nm : ℤ) ∣ i' - i → EqOn (h i) (h i') (ball 0 1)
  qi : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
    dD (h i u) (h i v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (h i u) (h i v))
  modulus : ∀ i, ∀ ρ t : ℝ, 0 < ρ → ρ < 1 → 0 < t → t < 1 →
    ((∀ u : ℂ, ‖u‖ = ρ → t ≤ ‖h i u‖) → Real.log (1 / ρ) ≤ 3 * Real.log (1 / t)) ∧
    ((∀ u : ℂ, ‖u‖ = ρ → ‖h i u‖ ≤ t) → Real.log (1 / t) ≤ 3 * Real.log (1 / ρ))
  net : ∀ (i i' : ℤ) (u w : ℂ), ‖u‖ = 1 - b → ‖w‖ = 1 - b → ∃ (j : ℤ) (I I' : ℂ → ℂ), (nm : ℤ) ∣ i' - j ∧ dD (I u) w ≤ 1 ∧
    DifferentiableOn ℂ I (ball 0 (1 - ε)) ∧ MapsTo I (ball 0 (1 - ε)) (ball 0 1) ∧
    DifferentiableOn ℂ I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} ∧
    MapsTo I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} (ball 0 1) ∧ I' 0 = 0 ∧
    (∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h j (I x)) ≤ C₁) ∧
    ∀ x ∈ ball (0 : ℂ) (1 - ε), ∀ y ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (I' (h i y)) ≤ C * (1 + dD (I x) (I y))

namespace Circles
variable {C C₁ ε b : ℝ} {nm : ℕ} {h g : ℤ → ℂ → ℂ} (T : Circles C C₁ ε b nm h g)
include T

lemma g_zero (i : ℤ) : g i 0 = 0 := by
  have := T.gh i 0 zero_D; rwa [T.zero] at this

/-- the circle point nearest to the origin -/
lemma exists_min (hb : 0 < b) (hb1 : b ≤ 1 / 2) : ∃ (i₀ : ℤ) (u₀ : ℂ), ‖u₀‖ = 1 - b ∧ ∀ i u, ‖u‖ = 1 - b → ‖h i₀ u₀‖ ≤ ‖h i u‖ := by
  have hsub : sphere (0 : ℂ) (1 - b) ⊆ ball 0 1 := fun u hu => by
    rw [mem_sphere_zero_iff_norm] at hu; rw [mem_ball_zero_iff, hu]; linarith
  have h1 : ∀ i : ℤ, ∃ u ∈ sphere (0 : ℂ) (1 - b), ∀ v ∈ sphere (0 : ℂ) (1 - b), ‖h i u‖ ≤ ‖h i v‖ := fun i => by
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) (1 - b)).exists_isMinOn (NormedSpace.sphere_nonempty.2 (by linarith))
      ((T.cont i).mono hsub).norm
    exact ⟨u, hu, fun v hv => hmin hv⟩
  choose m hm hmin using h1
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.range nm) (fun i => ‖h i (m i)‖) ⟨0, Finset.mem_range.2 T.nm_pos⟩
  refine ⟨i₀, m i₀, by simpa using hm i₀, fun i u hu => ?_⟩
  have hnm : (0 : ℤ) < nm := by exact_mod_cast T.nm_pos
  obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hnm.ne')
  have hi1 : i' < nm := by have := Int.emod_lt_of_pos i hnm; rw [hi'] at this; exact_mod_cast this
  have hu' : u ∈ sphere (0 : ℂ) (1 - b) := by simpa using hu
  have h3 := T.per i i' ⟨-(i / nm), by have := Int.emod_add_mul_ediv i nm; rw [← hi']; linear_combination this⟩ (hsub hu')
  rw [h3]
  exact (hi₀ i' (Finset.mem_range.2 hi1)).trans (hmin i' u hu')

/-- the disk inside the nearest point is covered by the moved disks -/
lemma inside (_hb1 : b ≤ 1 / 2) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) (i : ℤ) (hmin : ∀ u : ℂ, ‖u‖ = 1 - b → R ≤ ‖h i u‖) {v : ℂ}
    (hv : ‖v‖ < R) : ‖g i v‖ < 1 - b := by
  by_contra! hcon
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have h1 : IsPreconnected ((fun v => ‖g i v‖) '' ball 0 R) := (preconn_ball R).image _ ((T.gcont i).mono hsub).norm
  obtain ⟨x, hx, hx1⟩ := h1.Icc_subset ⟨0, mem_ball_self hR, by simp [T.g_zero]⟩ ⟨v, by simpa using hv, rfl⟩
    (show 1 - b ∈ Icc (0 : ℝ) ‖g i v‖ from ⟨by linarith, hcon⟩)
  have h2 := hmin _ hx1
  rw [T.hg i x (hsub hx)] at h2
  rw [mem_ball_zero_iff] at hx; linarith

/-- **The maximum principle**, proof of [Jas26b, Lemma 7.2(b)] -/
lemma near_id {i : ℤ} {R C₂ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hεb : ε < b) (hb1 : b ≤ 1 / 2)
    (hR : ∀ u, ‖u‖ = 1 - b → R ≤ ‖h i u‖) (hRb : 1 - R ≤ C₂ * b) (hins : ∀ v, ‖v‖ < R → ‖g i v‖ < 1 - b) {I I' : ℂ → ℂ}
    (hI : ∀ x, ‖x‖ = 1 - b → I x ∈ ball (0 : ℂ) 1 ∧ dD (I x) x ≤ 1)
    (hd : DifferentiableOn ℂ I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)})
    (hm : MapsTo I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} (ball 0 1))
    (hII : ∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h i (I x)) ≤ C₁) {v : ℂ} (hv : ‖v‖ < R) (hv1 : ‖v‖ < 1) :
    ‖I' v - v‖ ≤ (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ * b := by
  set Ω : Set ℂ := {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - b)} with hΩ
  set K : Set ℂ := h i '' closedBall 0 (1 - b) with hK
  have hcb : closedBall (0 : ℂ) (1 - b) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn ((T.cont i).mono hcb)
  have hΩK : Ω ⊆ K := fun y hy => ⟨g i y, ball_subset_closedBall hy.2, T.hg i y hy.1⟩
  have hclK : closure Ω ⊆ K := closure_minimal hΩK hKc.isClosed
  have hKU : K ⊆ {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T.maps i x (hcb hx), ?_⟩
    rw [T.gh i x (hcb hx)]; exact closedBall_subset_ball (by linarith) hx
  have hΩo : IsOpen Ω := (T.gcont i).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hdc : DiffContOnCl ℂ (fun v => I' v - v) Ω :=
    ⟨(hd.mono (hΩK.trans hKU)).sub differentiableOn_id, (hd.continuousOn.mono (hclK.trans hKU)).sub continuousOn_id⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (hKc.isBounded.subset hΩK) hdc (fun y hy => ?_)
    (subset_closure ⟨mem_D.2 hv1, by simpa using hins v hv⟩)
  rw [frontier, hΩo.interior_eq] at hy
  obtain ⟨x, hx, rfl⟩ := hclK hy.1
  have hxD := hcb hx
  have hxn : ‖x‖ = 1 - b := by
    refine le_antisymm (by simpa using hx) ?_
    by_contra! hcon
    exact hy.2 ⟨T.maps i x hxD, by rw [T.gh i x hxD]; simpa using hcon⟩
  obtain ⟨a1, a2⟩ := hI x hxn
  have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  have h1 := T.maps i x hxD
  have h2 := T.maps i _ a1
  have h3 : I' (h i x) ∈ ball (0 : ℂ) 1 := hm ⟨h1, by rw [T.gh i x hxD]; exact hxε⟩
  have h4 := dD_tri (mem_D.1 h3) (mem_D.1 h2) (mem_D.1 h1)
  have h5 := (T.qi i _ a1 x hxD).1
  have h6 : C * (1 + dD (I x) x) ≤ C * 2 := by gcongr; linarith
  have h7 := dD_norm (mem_D.1 h3) (mem_D.1 h1) (h4.trans (add_le_add (hII x hxε) (h5.trans h6)))
  refine h7.trans ?_
  rw [mul_assoc]
  gcongr
  linarith [hR x hxn]

end Circles

/-- **The circles**, proof of [Jas26b, Lemma 7.2(a)]: all moved circles lie at comparable depth, comparable to `b`. The constants
`C₂`, `b₀` depend only on the constants `C`, `C₁` of Lemma 7.1. -/
theorem circles {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 ≤ C₁) : ∃ C₂ b₀ : ℝ, 1 ≤ C₂ ∧ 0 < b₀ ∧ b₀ ≤ 1 / 2 ∧
    ∀ (ε b : ℝ) (nm : ℕ) (h g : ℤ → ℂ → ℂ), Circles C C₁ ε b nm h g → 0 < ε → 2 * ε ≤ b → b ≤ b₀ →
      ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧ b ≤ C₂ * (1 - R) ∧ 1 - R ≤ C₂ * b ∧
        (∀ i u, ‖u‖ = 1 - b → R ≤ ‖h i u‖ ∧ 1 - R ≤ C₂ * (1 - ‖h i u‖)) ∧ ∀ i v, ‖v‖ < R → ‖g i v‖ < 1 - b := by
  set C₃ := Real.log (4 * (1 + 64 * Real.exp (2 * C))) with hC₃
  set C₄ := 8 * Real.exp (C * 2 + C₁ + C * (1 + C₃)) with hC₄
  have hC₃0 : 0 ≤ C₃ := Real.log_nonneg (by linarith [Real.exp_pos (2 * C)])
  have hC₄1 : 8 ≤ C₄ := by
    have := Real.one_le_exp (show 0 ≤ C * 2 + C₁ + C * (1 + C₃) by positivity)
    linarith
  refine ⟨6 * C₄, 1 / (12 * C₄), by linarith, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  intro ε b nm h g T hε hεb hb
  have hbC : b * (12 * C₄) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hb
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 / 2 := by nlinarith
  obtain ⟨i₀, u₀, hu₀, hmin⟩ := T.exists_min hb0 hb1
  set R := ‖h i₀ u₀‖ with hRdef
  have hu₀D : u₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu₀]; linarith
  have hR1 : R < 1 := mem_D.1 (T.maps i₀ u₀ hu₀D)
  have hR0 : 0 < R := norm_pos_iff.2 fun h0 => by
    have h1 := T.gh i₀ u₀ hu₀D
    rw [h0, T.g_zero] at h1
    rw [← h1, norm_zero] at hu₀; linarith
  have hins : ∀ i v, ‖v‖ < R → ‖g i v‖ < 1 - b := fun i v hv => T.inside hb1 hR0 hR1 i (fun u hu => hmin i u hu) hv
  -- the point one unit closer to the origin
  set q : ℝ := 1 - (1 - R) / 4 with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  set v : ℂ := (q : ℂ) * h i₀ u₀ with hv
  have hvn : ‖v‖ = q * R := by rw [hv, norm_mul, norm_real, Real.norm_of_nonneg hq0.le]
  have hvR : ‖v‖ < R := by rw [hvn]; nlinarith
  have hvD : v ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have d1 : dD v (h i₀ u₀) ≤ 1 := by
    refine dD_of_near (mem_D.1 hvD) hR1 le_rfl ?_
    have e1 : v - h i₀ u₀ = ((q - 1 : ℝ) : ℂ) * h i₀ u₀ := by rw [hv]; push_cast; ring
    rw [e1, norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), ← hRdef]
    nlinarith
  set x := g i₀ v with hx
  have hxn : ‖x‖ < 1 - b := hins i₀ v hvR
  have hxD : x ∈ ball (0 : ℂ) 1 := T.gmaps i₀ v hvD
  have hhx : h i₀ x = v := T.hg i₀ v hvD
  have d2 : dD x u₀ ≤ 2 * C := by
    have := (T.qi i₀ x hxD u₀ hu₀D).2
    rw [hhx] at this
    nlinarith
  have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  have hu₀ε : u₀ ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  -- all circles lie outside `r` and inside `r + C`
  have hall : ∀ i w, ‖w‖ = 1 - b → 1 - R ≤ C₄ * (1 - ‖h i w‖) := by
    intro i w hw
    have hwD : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw]; linarith
    obtain ⟨j, I, I', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := T.net i₀ i u₀ w hu₀ hw
    have e1 : dD (I x) (I u₀) ≤ C₃ := dD_pick_sub hε (by linarith) a3 a4 (by linarith) (by rw [hu₀]; linarith) d2
    have hIu : I u₀ ∈ ball (0 : ℂ) 1 := a4 hu₀ε
    have hsub : ball (0 : ℂ) R ⊆ {v ∈ ball (0 : ℂ) 1 | g i₀ v ∈ ball (0 : ℂ) (1 - ε)} := fun y hy => by
      rw [mem_ball_zero_iff] at hy
      exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith [hins i₀ y hy]⟩
    have e2 : ‖I' v‖ ≤ q := by
      have e3 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (a5.mono hsub)
        (by rw [a7]; exact (a6.mono_left hsub).mono_right ball_subset_closedBall) (z := v) (by simpa using hvR)
      rw [a7, dist_zero_right, dist_zero_right, hvn] at e3
      calc _ ≤ _ := e3
        _ = q := by field_simp
    have hI'v : I' v ∈ ball (0 : ℂ) 1 := a6 (hsub (by simpa using hvR))
    have hhu₀ : h i₀ u₀ ∈ {v ∈ ball (0 : ℂ) 1 | g i₀ v ∈ ball (0 : ℂ) (1 - ε)} :=
      ⟨T.maps _ _ hu₀D, by rw [T.gh _ _ hu₀D]; exact hu₀ε⟩
    have hI'h := a6 hhu₀
    have e4 := (dD_zero_bounds (mem_D.1 hI'v)).2
    have e5 : Real.log (2 / (1 - ‖I' v‖)) ≤ Real.log (8 / (1 - R)) := by
      have := mem_D.1 hI'v
      apply Real.log_le_log (div_pos two_pos (by linarith))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have e6 := a9 u₀ hu₀ε x hxε
    rw [hhx, dD_comm (I u₀)] at e6
    have e7 := a8 u₀ hu₀ε
    rw [dD_comm] at e7
    have hhj : h j (I u₀) ∈ ball (0 : ℂ) 1 := T.maps _ _ hIu
    have e8 := (T.qi j w hwD (I u₀) hIu).1
    rw [dD_comm w] at e8
    have hhw := T.maps j w hwD
    have e9 : h i w = h j w := (T.per j i a1 hwD).symm
    have t1 := dD_tri (mem_D.1 hhw) (mem_D.1 hhj) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t2 := dD_tri (mem_D.1 hhj) (mem_D.1 hI'h) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t3 := dD_tri (mem_D.1 hI'h) (mem_D.1 hI'v) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t4 := (dD_zero_bounds (mem_D.1 hhw)).1
    have hC0 : 0 ≤ C := by linarith
    have t5 : Real.log (1 / (1 - ‖h j w‖)) ≤ (C * 2 + C₁ + C * (1 + C₃)) + Real.log (8 / (1 - R)) := by
      have b1 : C * (1 + dD (I u₀) w) ≤ C * 2 := by gcongr; linarith
      have b2 : C * (1 + dD (I x) (I u₀)) ≤ C * (1 + C₃) := by gcongr
      linarith
    have hpos : 0 < 1 - ‖h j w‖ := by have := mem_D.1 hhw; linarith
    have hRpos : 0 < 1 - R := by linarith
    rw [← Real.log_exp (C * 2 + C₁ + C * (1 + C₃)), ← Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_le_log_iff (by positivity) (by positivity), ← mul_div_assoc, div_le_div_iff₀ hpos hRpos] at t5
    rw [e9, hC₄]; linarith
  -- the modulus
  have hbpos : (0 : ℝ) < 1 - b := by linarith
  have m1 := (T.modulus i₀ (1 - b) R hbpos (by linarith) hR0 hR1).1 fun u hu => hmin i₀ u hu
  set t := 1 - (1 - R) / C₄ with ht
  have htq : (1 - R) / C₄ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have htq0 : 0 < (1 - R) / C₄ := div_pos (by linarith) (by positivity)
  have m2 := (T.modulus i₀ (1 - b) t hbpos (by linarith) (by linarith) (by linarith)).2 fun u hu => by
    have := hall i₀ u hu
    rw [ht, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith
  have l1 : ∀ y : ℝ, 0 < y → 1 - y ≤ Real.log (1 / y) := fun y hy => by
    rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hy]
  have l2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → Real.log (1 / y) ≤ 2 * (1 - y) := fun y hy hy1 => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / y by positivity)
    refine h1.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; nlinarith
  have hRb : 1 - R ≤ 6 * C₄ * b := by
    have h1 := l1 t (by linarith)
    have h2 := l2 (1 - b) (by linarith) (by linarith)
    have h3 : (1 - R) / C₄ ≤ 6 * b := by linarith
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have hR2 : 1 / 2 ≤ R := by nlinarith
  refine ⟨R, hR2, hR1, ?_, hRb, fun i u hu => ⟨hmin i u hu, ?_⟩, hins⟩
  · have h1 := l1 (1 - b) hbpos
    have h2 := l2 R hR2 hR1.le
    nlinarith
  · have h1 := hall i u hu
    have h2 : 0 < 1 - R := by linarith
    nlinarith


end GeneralMultibrot.UnboundedMovingCircles
