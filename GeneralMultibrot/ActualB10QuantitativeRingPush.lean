/- Actual B10 projection path pushed into the low ring, bounded in
the target physical region, retaining the original disk endpoints.
Degree-neutral Kurik BuT, with genuine canonical level separation. -/
module
public import GeneralMultibrot.ActualB10RingLevelSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 4500000

theorem actual_ring_push_bridge {K Cx t Ls : ℝ} (hK : 0 < K) (ht : 0 < t) (C : ℝ)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls) : ∃ L ≥ (0 : ℝ), ∀ (X Ω : Set ℂ) (p : ℂ → ℂ) (R:RingCoordinates (ball (0:ℂ) 1) X),
      IsCompact X → X.Nonempty → X⊆ball 0 1 → Ecv X Ω p R → R.h ≤ Cx → t < R.h → 1 / K ≤ Metric.diam X → ∀ (Φ : ℂ → ℂ) (O : Set ℂ), DifferentiableOn ℂ Φ (ball 0 1) →
    (∀ x, ‖x‖ < 1 → p x ∈ Lower X R.P t → (dd 0 x ≤ C + 1 ∨ ∃ z ∈ S R.h, t / 8 ≤ z.im ∧ p x = R.P z) → Φ x ∈ O) →
    ∀ a b, ‖a‖ < 1 → ‖b‖ < 1 → dd 0 a ≤ C → dd 0 b ≤ C → p a ∈ Lower X R.P (t / 2) → p b ∈ Lower X R.P (t / 2) → Br Φ O L a b := by
  -- the constants
  set d := 1 / 2 * Real.exp (-(32 * Real.pi * Ls^2 / (t / 4)+1)) * (1 / K) with hd
  have d0 : 0 < d := by positivity
  set s := min (d / 5) (1 / 2) with hs
  have s0 : 0 < s := lt_min (by positivity) (by norm_num)
  have s1 : s ≤ 1 / 2 := min_le_right _ _
  have sd4 : 4 * s < d := by have := min_le_left (d / 5) (1 / 2 : ℝ); linarith
  obtain ⟨L₁, L10, hL₁⟩ := br_of (s / 4) (ε := s / 4) (by positivity)
  obtain ⟨D₁, hD₁⟩ := sd_bdd (τ := 7 * t / 8) (x₀ := Cx) (a := t / 8) (b := 3 * t / 8) (by positivity) (by positivity) (by linarith)
  obtain ⟨L₂, L20, hL₂⟩ := br_of D₁ one_pos
  obtain ⟨k, hk⟩ := br_chain C (c₀ := s / 4) (by positivity)
  refine ⟨k * max L₁ L₂, by positivity, fun X Ω p R hXc hXn hXD V hH htH hX Φ O hΦ hO a b ha hb hac hbc hpa hpb => ?_⟩
  have h2 : t / 2 ≤ R.h := by linarith
  refine hk Φ O (Mv X p R.P R.h (t / 2)) (max L₁ L₂) (le_max_of_le_left L10) (fun x hx => V.mv_ex _ hx) ?_ a b a b ha hb hac hbc (.inl ⟨hpa, rfl⟩) (.inl ⟨hpb, rfl⟩)
  intro x y x' y' hx hy hxc hyc hxy mx my
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  -- the disk around `x`
  have mm : Self (mob x) := ⟨differentiableOn_mob hx, mapsTo_mob hx⟩
  have hsz : ∀ z : ℂ, ‖z‖ < 1 → ‖(s : ℂ) * z‖ < s := fun z hz => by rw [norm_mul, norm_real, Real.norm_of_nonneg s0.le]; nlinarith
  have sB : Self fun z : ℂ => (s : ℂ) * z := ⟨by fun_prop, fun z hz => mem_ball1.2 ((hsz z (mem_ball1.1 hz)).trans (by linarith))⟩
  have pl : ∀ z, ‖z‖ < 1 → ‖p z‖ < 1 := fun z hz => mem_ball1.1 (V.sub (V.univ.maps (mem_ball1.2 hz)))
  have rep : ∀ z, ‖z‖ < 1 → dd x z < s → ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ mob x (s * ζ) = z ∧ ‖ζ‖ ≤ dd x z / s := fun z hz h => by
    have h1 := norm_mob_lt hx' hz
    have h3 := le_dd h1
    rw [← dd_mob] at h3
    have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
    have h4 : ‖mob (-x) z / s‖ ≤ dd x z / s := by rw [norm_div, norm_real, Real.norm_of_nonneg s0.le]; exact div_le_div_of_nonneg_right h3 s0.le
    exact ⟨mob (-x) z / s, h4.trans_lt ((div_lt_one s0).2 h), by rw [mul_div_cancel₀ _ sc, mob_neg_mob hx hz], h4⟩
  set A : ℂ → ℂ := fun ζ => mob x (s * ζ) with hA
  have sA : Self A := ⟨mm.1.comp sB.1 sB.2,mm.2.comp sB.2⟩
  have A0 : A 0 = x := by simp only [A, mul_zero, mob_zero]
  have pA : DifferentiableOn ℂ (fun ζ => p (A ζ)) (ball 0 1) := V.univ.diff.comp sA.1 sA.2
  -- the image of the disk is small
  have small : ∀ ζ ζ' : ℂ, ‖ζ‖ < 1 → ‖ζ'‖ < 1 → ‖p (A ζ) - p (A ζ')‖ < d := by
    have h1 : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖p (A ζ) - p x‖ ≤ 2 * s := fun ζ hζ => by
      have g1 : DifferentiableOn ℂ (fun w => p (mob x w)) (ball 0 1) := V.univ.diff.comp mm.1 mm.2
      have g2 : MapsTo (fun w => p (mob x w)) (ball 0 1) (ball (p (mob x 0)) 2) := fun w hw => by
        rw [mob_zero, mem_ball, dist_eq_norm]
        exact (norm_sub_le _ _).trans_lt (by linarith [pl _ (mem_ball1.1 (mm.2 hw)), pl x hx])
      have h2 := hsz ζ hζ
      have h3 := dist_le_div_mul_dist_of_mapsTo_ball g1 (g2.mono_right ball_subset_closedBall) (mem_ball1.2 (h2.trans (by linarith)) : (s : ℂ) * ζ ∈ ball (0 : ℂ) 1)
      rw [mob_zero, dist_eq_norm, dist_zero_right] at h3
      exact h3.trans (by rw [div_one]; linarith)
    intro ζ ζ' h h'
    have e : p (A ζ) - p (A ζ') = (p (A ζ) - p x) - (p (A ζ') - p x) := by ring
    rw [e]; exact (norm_sub_le _ _).trans_lt (by linarith [h1 ζ h, h1 ζ' h'])
  obtain ⟨ζy, y1, y2, y3⟩ := rep y hy (hxy.trans_lt (by linarith))
  have y4 : ‖ζy‖ ≤ 1 / 4 := y3.trans (by rw [div_le_iff₀ s0]; linarith)
  by_cases hc : ∀ ζ, ‖ζ‖ < 1 → p (A ζ) ∈ Lower X R.P (t / 2)
  · -- nothing is moved
    have low : ∀ {u u' : ℂ}, Mv X p R.P R.h (t / 2) u u' → p u ∈ Lower X R.P (t / 2) → u' = u := fun {u u'} hu hp => by
      rcases hu with ⟨-, h⟩ | ⟨lam, l1, l2, l3, w, hw, rfl, rfl⟩
      · exact h
      · exact (V.mv_uq (by positivity) h2 (.inl ⟨hp, rfl⟩) l1 l2 l3 hw rfl).symm
    have ex := low mx (by have := hc 0 (by simp); rwa [A0] at this)
    have ey := low my (by have := hc ζy y1; simp only [A] at this; rwa [y2] at this)
    rw [ex, ey]
    have hl : Self (fun z : ℂ => z) := ⟨differentiableOn_id, fun _ h => h⟩
    refine (hL₁ Φ O hΦ _ hl x y hx hy hxy fun z hz hz' => ?_).le (le_max_left _ _)
    obtain ⟨ζ, z1, z2, -⟩ := rep z hz (hz'.trans (by linarith))
    refine hO z hz (Lower.mono (show t / 2 ≤ t by linarith) (by have := hc ζ z1; simp only [A] at this; rwa [z2] at this)) (.inl ?_)
    have := dd_tri (a := 0) (by simp) hx hz
    linarith
  · -- everything is in the ring
    push Not at hc
    obtain ⟨ζ₀, q1, q2⟩ := hc
    have hi : ∀ ζ, ‖ζ‖ < 1 → p (A ζ) ∉ closure (Lower X R.P (t / 4)) := by
      intro ζ hζ h
      have H:=actual_ring_level_separation hXc hXn hXD R (a:=t/4) (b:=t/2)
        (by positivity) (by linarith) (by linarith) hLs0 hLs _ h _ q2
      have H':d≤dist (p (A ζ)) (p (A ζ₀)):=by
        have h₀:0≤Real.exp (-(32 * Real.pi * Ls^2 / (t / 4)+1)):=(Real.exp_pos _).le
        have H'' :=mul_le_mul_of_nonneg_right hX h₀
        change Metric.diam X*Real.exp (-(32*Real.pi*Ls^2/(t/2-t/4)+1))/2≤_ at H
        rw[show t/2-t/4=t/4 by ring] at H
        dsimp[d]
        nlinarith
      rw[dist_comm,dist_eq_norm] at H'
      exact (not_lt_of_ge H') (small ζ₀ ζ q1 hζ)
    have hh := R.chart.af.h_pos
    have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have mR : MapsTo (fun ζ => p (A ζ)) (ball 0 1) (ball 0 1 \ X) := fun ζ hζ => ⟨mem_ball1.2 (pl _ (mem_ball1.1 (sA.2 hζ))), fun h => hi ζ (mem_ball1.1 hζ) (subset_closure (Or.inl h))⟩
    obtain ⟨z₀, hz₀, ez⟩ := R.chart.af.surj _ (mR b0)
    obtain ⟨g, gd, g2, g3, g4⟩ := R.chart.af.lift (ball 0 1) isOpen_ball (convex_ball _ _) _ pA mR 0 b0 z₀ hz₀ ez
    have g1:=gd.continuousOn
    have gi : ∀ ζ, ‖ζ‖ < 1 → t / 4 < (g ζ).im := fun ζ hζ => by
      by_contra! h
      apply hi ζ hζ
      obtain ⟨M⟩:=marked_ring_height_exists isOpen_ball hXc hXD R
      have hE:=lower_level R M (s:=t/4) (by positivity) (by linarith)
      rw[hE,(actual_level_inside_jordan isOpen_ball isBounded_ball R M (s:=(t/4)/R.h)
        (by positivity) ((div_lt_one hh).2 (by linarith))).2.1]
      change M.u (p (A ζ)) ≤ (t/4)/R.h
      rw[←g3 ζ (mem_ball1.2 hζ),M.strip _ (g2 (mem_ball1.2 hζ))]
      exact (div_le_div_iff_of_pos_right hh).2 h
    obtain ⟨lam, l1, l2, l3, l4⟩ := V.rl (z₀ := g 0) (u := x) (g2 b0) hx (by rw [g3 0 b0, A0])
    have lg : ∀ ζ ∈ ball (0 : ℂ) 1, lam (g ζ) = A ζ := lift_eq (q := p) (convex_ball _ _).isPreconnected (l1.continuousOn.comp g1 g2) sA.1.continuousOn (fun ζ hζ => V.univ.inj_near (mem_ball1.1 (l2 (g2 hζ)))) (fun ζ hζ => by rw [l3 _ (g2 hζ), g3 ζ hζ]) b0 (by rw [l4, A0])
    have ex := V.mv_uq (by positivity) h2 mx l1 l2 l3 (g2 b0) l4
    have ey := V.mv_uq (by positivity) h2 my l1 l2 l3 (g2 (mem_ball1.2 y1)) (by rw [lg _ (mem_ball1.2 y1)]; exact y2)
    have mv := strip_move hh gd g2 y4
    -- the strip `t / 8 < Im z < t`
    set c : ℂ := (t / 8 : ℝ) * I with hc
    have τ0 : 0 < 7 * t / 8 := by positivity
    have c1 : ∀ z : ℂ, (z + c).im = z.im + t / 8 := fun z => by simp [c]
    have cS : ∀ z ∈ S (7 * t / 8), z + c ∈ S R.h := fun z hz => ⟨by rw [c1]; linarith [hz.1], by rw [c1]; linarith [hz.2]⟩
    set Q : ℂ → ℂ := fun x => lam (ds (7 * t / 8) x + c) with hQ
    have sQ : Self Q := ⟨l1.comp ((ds_diff _).add_const c) fun x hx => cS _ (ds_mem τ0 hx), fun x hx => l2 (cS _ (ds_mem τ0 hx))⟩
    have pos : ∀ ζ, ‖ζ‖ < 1 → (dn (t / 2) (g ζ) - c).im ∈ Icc (t / 8) (3 * t / 8) := fun ζ hζ => by
      have e : (dn (t / 2) (g ζ) - c).im = min (g ζ).im (t / 2) - t / 8 := by rw [sub_im, dn_im]; simp [c]
      rw [e]; exact ⟨by have := le_min (gi ζ hζ).le (show t / 4 ≤ t / 2 by linarith); linarith, by have := min_le_right (g ζ).im (t / 2); linarith⟩
    have inS : ∀ {z : ℂ}, z.im ∈ Icc (t / 8) (3 * t / 8) → z ∈ S (7 * t / 8) := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    have b0' : ‖(0 : ℂ)‖ < 1 := by simp
    have D1 := hD₁ _ _ (pos 0 b0') (pos ζy y1) (by
      have e : (dn (t / 2) (g 0) - c).re - (dn (t / 2) (g ζy) - c).re = -((g ζy - g 0).re) := by simp only [sub_re, dn_re]; ring
      rw [e, abs_neg]; exact (abs_re_le_norm _).trans (mv.trans hH))
    have fin := hL₂ Φ O hΦ Q sQ (cs (7 * t / 8) (dn (t / 2) (g 0) - c)) (cs (7 * t / 8) (dn (t / 2) (g ζy) - c)) (mem_ball1.1 (cs_mem τ0 (inS (pos 0 b0')))) (mem_ball1.1 (cs_mem τ0 (inS (pos ζy y1)))) D1 fun z hz _ => by
      have h5 := ds_mem τ0 (mem_ball1.2 hz)
      have h6 : (ds (7 * t / 8) z + c).im < t := by rw [c1]; linarith [h5.2]
      have h7 : t / 8 ≤ (ds (7 * t / 8) z + c).im := by rw [c1]; linarith [h5.1]
      exact hO _ (mem_ball1.1 (sQ.2 (mem_ball1.2 hz))) (.inr ⟨_, ⟨by linarith, h6⟩, (l3 _ (cS _ h5)).symm⟩) (.inr ⟨_, cS _ h5, h7, l3 _ (cS _ h5)⟩)
    simp only [Q, ds_cs τ0 (inS (pos 0 b0')), ds_cs τ0 (inS (pos ζy y1)), sub_add_cancel] at fin
    rw [ex, ey]; exact fin.le (le_max_right _ _)

end GeneralMultibrot.ActualB10BoundedPathClass


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
