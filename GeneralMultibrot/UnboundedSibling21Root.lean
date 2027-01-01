/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21Carry
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.SatelliteTwoCoordsAssembly
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot (f)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp)
open GeneralMultibrot.ActualSibling20
open GeneralMultibrot.FiniteRootSheets
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
open GeneralMultibrot.Passage (C0 cw)
open GeneralMultibrot.SatelliteTwoCoords (Loc Big Om cOm Root)
/-- The value `b` of `y ↦ b_J(Ψ(J + y)) = y + O(1/J)` (proof of Lemma 20.2; the paper uses Rouché's theorem). -/
lemma root_solve {Rt : Root} {c : Comp} {C : ℝ} {j₀ J : ℕ} (L : Loc Rt c C j₀) (hJ : Big C j₀ J) {b : ℂ} (hb : ‖b‖ ≤ J / 4000) :
    ∃ x, ‖x‖ < J / 2000 ∧ c.Bi J x = b ∧ ‖x - b‖ ≤ 8 * C / J := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hJ
  obtain ⟨-, d2, d3⟩ := L.Bi_est hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have e8 : 8 * C / J = 8 * (C / J) := by ring
  have e4 : 4 * C / J = 4 * (C / J) := by ring
  have hCJ : 0 < C / J := by positivity
  have hsub : ∀ x ∈ closedBall b (8 * C / J), ‖x‖ < J / 2000 := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x b
    linarith
  obtain ⟨x, hx, hxb⟩ := Passage.solve (f := c.Bi J) (c := b) (m := 1) (β := b) (r := 8 * C / J) (by positivity) one_ne_zero
    (fun x hx y hy => by
      have h1 := d3 x y (hsub x hx) (hsub y hy)
      rw [show c.Bi J x - c.Bi J y - 1 * (x - y) = (c.Bi J x - x) - (c.Bi J y - y) by ring]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_one]
      have : 16000 * C / (J : ℝ) ^ 2 = 16000 * (C / J ^ 2) := by ring
      linarith) (by
      have := d2 b (by linarith)
      rw [norm_one]; linarith)
  refine ⟨x, hsub x hx, hxb, ?_⟩
  rwa [mem_closedBall, dist_eq_norm] at hx

/-- the coordinates at `v = 0` depend only on the return map and on the two starting points -/
lemma comp_congr {c c' : Comp} (hF : c.F 0 = c'.F 0) (h0 : c.z0 0 = c'.z0 0) (hh : c.zh 0 = c'.zh 0) (j : ℕ) :
    c.u j 0 = c'.u j 0 ∧ c.e j 0 = c'.e j 0 ∧ c.ch j 0 = c'.ch j 0 ∧ c.A j 0 = c'.A j 0 ∧ c.b j 0 = c'.b j 0 := by
  have h1 : c.u j 0 = c'.u j 0 := by rw [Comp.u, Comp.u, hF, h0]
  have h2 : c.e j 0 = c'.e j 0 := by rw [Comp.e, Comp.e, h1, Comp.uh, Comp.uh, hF, hh]
  have h3 : c.A j 0 = c'.A j 0 := by funext P; rw [Comp.A, Comp.A, h1, hF]
  exact ⟨h1, h2, by funext x; rw [Comp.ch, Comp.ch, h1, h2], h3, by funext P; rw [Comp.b, Comp.b, h3]⟩

/-- **The end of the proof of Lemma 20.2**, at the root: `x_i` with `Ψ(J + x_i) = Q0`. -/
theorem at_root {Rt : Root} {c : Comp} {C : ℝ} {j₀ J : ℕ} (L : Loc Rt c C j₀) (hJ : Big C j₀ J) {Q0 P0 : ℝ → ℂ} (hQc : Continuous Q0)
    (hPQ : ∀ d, Rt.F^[2 * J] (Q0 d) = P0 d) (hq : ∀ d, pos c J 0 (Q0 d) ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (hb : ∀ d, ‖c.b J 0 (Q0 d)‖ ≤ J / 4000) (hp : ∀ d, ‖pos c J 0 (P0 d)‖ < 1 / 400)
    (hA : ∀ d, ‖c.A J 0 (P0 d)‖ ≤ cOm * J / 2) (hbig : 2 * C / J < cOm * J / 2) :
    ∃ x : ℝ → ℂ, Continuous x ∧ ∀ d, Rt.F^[J] (c.psi (x d)) = P0 d ∧ P0 d ∈ Om (Rt.D 0) c J (cOm * J) ∧
      ‖x d - c.b J 0 (Q0 d)‖ ≤ 8 * C / J ∧ ‖c.phi (P0 d) - J - c.A J 0 (P0 d)‖ ≤ 2 * C / J := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have E := L.est n1
  have hv0 : ‖(J : ℂ) * 0‖ ≤ 2 * cw := by rw [mul_zero, norm_zero]; have := Passage.cw_pos; positivity
  choose x h1 h2 h3 using fun d => root_solve L hJ (hb d)
  obtain ⟨-, -, d3⟩ := L.Bi_est hJ
  have hchq : ∀ d, c.ch J 0 (pos c J 0 (Q0 d)) = Q0 d := fun d => SibP.ch_pos E.he _
  have hchp : ∀ d, c.ch J 0 (pos c J 0 (P0 d)) = P0 d := fun d => SibP.ch_pos E.he _
  have hψ : ∀ d, c.psi (J + x d) = Q0 d := fun d => by
    obtain ⟨-, ⟨x', e1, e2, e3⟩, -⟩ := L.prop_18_4a hJ (y := x d) (by linarith [h1 d])
    rw [e1, ← hchq d]
    congr 1
    refine E.bx_inj hJ0 hv0 ?_ (hq d) ?_
    · rw [mem_ball, dist_eq_norm, neg_div]; rw [neg_div] at e2; linarith
    · rw [e3, h2 d, Comp.bx, hchq]
  have hposc : Continuous fun d => pos c J 0 (Q0 d) := (hQc.sub continuous_const).div_const _
  have hbc : Continuous fun d => c.b J 0 (Q0 d) := by
    have h4 : ContinuousOn (c.bx J 0) (ball (-1 / 2) (1 / 50)) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨3 * π * J, by positivity⟩) fun x hx y hy => ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm]
      exact (E.bx_lips hJ0 hv0 hx hy).2
    refine (h4.comp_continuous hposc hq).congr fun d => ?_
    show c.b J 0 (c.ch J 0 (pos c J 0 (Q0 d))) = _
    rw [hchq]
  have hsm : 16000 * C / (J : ℝ) ^ 2 ≤ 1 / 2 := by
    have : 16000 * C / (J : ℝ) ^ 2 = 16000 * (C / J ^ 2) := by ring
    linarith
  refine ⟨x, ?_, fun d => ?_⟩
  · -- continuity
    rw [continuous_iff_continuousAt]
    intro d₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun d => 2 * ‖c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀)‖) (𝓝 d₀) (𝓝 0) := by
      have h5 := (tendsto_iff_norm_sub_tendsto_zero.1 (hbc.continuousAt (x := d₀))).const_mul 2
      rwa [mul_zero] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) h4
    have h5 := d3 (x d) (x d₀) (h1 d) (h1 d₀)
    rw [h2, h2] at h5
    have h6 : 16000 * C / (J : ℝ) ^ 2 * ‖x d - x d₀‖ ≤ 1 / 2 * ‖x d - x d₀‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
    have h7 := norm_sub_le (c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀)) ((c.b J 0 (Q0 d) - x d) - (c.b J 0 (Q0 d₀) - x d₀))
    rw [show c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀) - ((c.b J 0 (Q0 d) - x d) - (c.b J 0 (Q0 d₀) - x d₀)) = x d - x d₀ by ring] at h7
    linarith
  · have h4 : Rt.F^[J] (c.psi (x d)) = P0 d := by
      rw [← hPQ d, ← hψ d, two_mul, Function.iterate_add_apply, add_comm (J : ℂ), L.psi_iter]
    have h5 := L.prop_18_2b n1 (x := pos c J 0 (P0 d)) (by linarith [hp d])
    rw [hchp] at h5
    refine ⟨h4, ?_, h3 d, h5⟩
    have hc0 := SatelliteTwoCoords.cOm_pos
    rw [(L.lemma_18_3a hJ.ge hJ.C_le (r := cOm * J) (by positivity) (by nlinarith)).2.2.2.2.2]
    refine ⟨pos c J 0 (P0 d), ⟨by rw [mem_ball_zero_iff]; exact hp d, ?_⟩, hchp d⟩
    rw [hchp, mem_ball, dist_eq_norm]
    have h6 := norm_add_le (c.phi (P0 d) - J - c.A J 0 (P0 d)) (c.A J 0 (P0 d))
    rw [sub_add_cancel] at h6
    linarith [hA d]


end GeneralMultibrot.ActualSibling21
