/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. SiblingPassage section; genuine rotated predecessor. -/
module
public import GeneralMultibrot.UnboundedSiblingK6
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
/-! ## Lifts over a disk without critical values -/

/-- A lift of a path in the half disk by a polynomial without critical values in the disk moves at most a constant
times the distance from its start to a critical point. -/
lemma lift_disk (P : Polynomial ℂ) {b : ℂ} {R : ℝ} (hR : 0 < R)
    (hcv : ∀ x, P.derivative.eval x = 0 → P.eval x ∉ ball b R) {α β : ℝ} {Z : ℝ → ℂ}
    (hZ : ContinuousOn Z (Icc α β)) (hb : ∀ s ∈ Icc α β, P.eval (Z s) ∈ closedBall b (R / 2)) {κ : ℂ}
    (hκ : P.derivative.eval κ = 0) : ∀ s ∈ Icc α β, ‖Z s - Z α‖ ≤ 32768 * ‖κ - Z α‖ := by
  classical
  intro s hs
  have hα : α ∈ Icc α β := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub : closedBall b (R / 2) ⊆ ball b R := closedBall_subset_ball (by linarith)
  set z₀ := P.eval (Z α) with hz₀
  have hz : z₀ ∈ ball b R := hsub (hb α hα)
  set S : Set ℂ := (P.eval '' {k | P.derivative.eval k = 0})ᶜ
  have hS : ball b R ⊆ S := by
    rintro y hy ⟨x, hx, rfl⟩; exact hcv x hx hy
  have hcov := (P.isCoveringMapOn_eval.mono hS).isCoveringMap_restrictPreimage
  have : ContractibleSpace (ball b R) := (convex_ball b R).contractibleSpace ⟨_, hz⟩
  have : LocallyPathConnectedSpace (ball b R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (ball b R)) ⟨z₀, hz⟩
    ⟨Z α, hz⟩ rfl
  let G : ℂ → ℂ := fun y => if h : y ∈ ball b R then ((g ⟨y, h⟩ : P.eval ⁻¹' ball b R) : ℂ) else 0
  have hGe : ∀ y (h : y ∈ ball b R), G y = (g ⟨y, h⟩ : P.eval ⁻¹' ball b R) := fun y h => dite_eq_left h
  have hPG : ∀ y ∈ ball b R, P.eval (G y) = y := fun y h => by
    rw [hGe y h]
    have := congrFun hg ⟨y, h⟩
    exact congrArg Subtype.val this
  have hGc : ContinuousOn G (ball b R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp g.continuous).congr fun y => ?_
    rw [restrict_apply, hGe _ y.2]; rfl
  have hGa : G z₀ = Z α := by rw [hGe z₀ hz, hg0]
  have hder : ∀ y ∈ ball b R, HasDerivAt G (P.derivative.eval (G y))⁻¹ y := fun y h => by
    have hne : P.derivative.eval (G y) ≠ 0 := fun h0 => hcv _ h0 (by rw [hPG y h]; exact h)
    refine HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds h)) (P.hasDerivAt _) hne ?_
    filter_upwards [isOpen_ball.mem_nhds h] with z hz using hPG z hz
  have hGd : DifferentiableOn ℂ G (ball b R) := fun y h => (hder y h).differentiableAt.differentiableWithinAt
  have hGi : InjOn G (ball b R) := fun y h z h' he => by rw [← hPG y h, he, hPG z h']
  -- the path is the lift
  have hlift : ∀ t ∈ Icc α β, Z t = G (P.eval (Z t)) := by
    have : PreconnectedSpace (Icc α β) := Subtype.preconnectedSpace isPreconnected_Icc
    let g₁ : Icc α β → P.eval ⁻¹' ball b R := fun t => ⟨Z t, hsub (hb t t.2)⟩
    let g₂ : Icc α β → P.eval ⁻¹' ball b R := fun t => g ⟨P.eval (Z t), hsub (hb t t.2)⟩
    have hZ' : Continuous fun t : Icc α β => Z t := continuousOn_iff_continuous_domRestrict.1 hZ
    have c1 : Continuous g₁ := hZ'.subtype_mk _
    have c2 : Continuous g₂ := g.continuous.comp ((P.continuous.comp hZ').subtype_mk _)
    have he : (ball b R).restrictPreimage P.eval ∘ g₁ = (ball b R).restrictPreimage P.eval ∘ g₂ := by
      funext t
      have := congrFun hg ⟨P.eval (Z t), hsub (hb t t.2)⟩
      exact this.symm
    have := hcov.eq_of_comp_eq c1 c2 he ⟨α, hα⟩ hg0.symm
    intro t ht
    rw [hGe _ (hsub (hb t ht))]
    exact congrArg Subtype.val (congrFun this ⟨t, ht⟩)
  -- Koebe
  have hκn : κ ∉ G '' ball b R := by
    rintro ⟨y, hy, rfl⟩
    exact hcv _ hκ (by rw [hPG y hy]; exact hy)
  have hsmall : ball z₀ (R / 2) ⊆ ball b R := ball_subset_ball' (by
    have := hb α hα; rw [mem_closedBall] at this; linarith)
  have hq := KoebeQuarter.quarter' (half_pos hR) (hGd.mono hsmall) (hGi.mono hsmall)
  rw [hGa] at hq
  have h1 : R / 2 * ‖deriv G z₀‖ / 4 ≤ ‖κ - Z α‖ := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, e⟩ := hq (show κ ∈ ball (Z α) _ by rw [mem_ball, dist_eq_norm]; exact h)
    exact hκn ⟨y, hsmall hy, e⟩
  let H := fun x : ℂ=>G (b+(R:ℂ)*x)
  have hRne : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  have hMap : ∀ x∈ball (0:ℂ) 1,b+(R:ℂ)*x∈ball b R := by
    intro x hx
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact (mul_lt_iff_lt_one_right hR).2 (mem_ball_zero_iff.1 hx)
  have hD : DifferentiableOn ℂ H (ball 0 1) := hGd.comp (by fun_prop) hMap
  have hI : InjOn H (ball 0 1) := by
    intro x hx y hy he
    exact mul_left_cancel₀ hRne (add_left_cancel (hGi (hMap x hx) (hMap y hy) he))
  have hDer : ∀ x∈ball (0:ℂ) 1, deriv H x=deriv G (b+(R:ℂ)*x)*(R:ℂ) := by
    intro x hx
    have hA : HasDerivAt (fun x : ℂ=>b+(R:ℂ)*x) (R:ℂ) x := by simpa [id] using (((hasDerivAt_id x).const_mul (R:ℂ)).const_add b)
    have hh := ((hGd.differentiableAt (isOpen_ball.mem_nhds (hMap x hx))).hasDerivAt).comp x hA
    simpa [H,Function.comp_def] using hh.deriv
  have bound : ∀ y∈closedBall b (R/2), ‖deriv G y‖≤64*‖deriv G b‖∧‖deriv G b‖≤64*‖deriv G y‖ := by
    intro y hy
    set x : ℂ := (y-b)/R with hxdef
    have hx : ‖x‖≤1/2 := by
      rw [hxdef,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_le_iff₀ hR]
      have hy' := mem_closedBall.1 hy
      rw [dist_eq_norm] at hy';linarith
    have hx1 : x∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
    have hxy : b+(R:ℂ)*x=y := by rw [hxdef];field_simp;ring
    have hh := UnboundedKoebeGrowth.distortion hD hI (mem_ball_zero_iff.1 hx1)
    rw [hDer _ hx1,hDer _ (mem_ball_self one_pos),hxy,mul_zero,add_zero,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le] at hh
    have hp : 0<1-‖x‖ := by linarith
    have hp' : 0<1+‖x‖ := by positivity
    have hA := mul_le_mul_of_nonneg_left (show 1+‖x‖≤(3/2:ℝ) by linarith) (show 0≤‖deriv G b‖*R by positivity)
    have hB : (1/8:ℝ)≤(1-‖x‖)^3 := by
      have hB := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show (1/2:ℝ)≤1-‖x‖ by linarith) 3
      norm_num at hB;exact hB
    have hC : (1+‖x‖)^3≤(27/8:ℝ) := by
      have hC := pow_le_pow_left₀ hp'.le (show 1+‖x‖≤(3/2:ℝ) by linarith) 3
      norm_num at hC;exact hC
    obtain ⟨h₁,h₂⟩:=hh
    rw [le_div_iff₀ (pow_pos hp 3)] at h₁
    rw [div_le_iff₀ (pow_pos hp' 3)] at h₂
    have hz1 : ‖deriv G y‖*R ≤64*(‖deriv G b‖*R) := by
      nlinarith [mul_le_mul_of_nonneg_left hB (show 0≤‖deriv G y‖*R by positivity)]
    have hz2 : ‖deriv G b‖*R ≤64*(‖deriv G y‖*R) := by
      nlinarith [mul_le_mul_of_nonneg_left hC (show 0≤‖deriv G y‖*R by positivity),mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-‖x‖ by linarith) (show 0≤‖deriv G b‖*R by positivity)]
    exact ⟨le_of_mul_le_mul_right (by linarith) hR, le_of_mul_le_mul_right (by linarith) hR⟩
  have hd : ∀ y∈closedBall b (R/2), ‖deriv G y‖≤4096*‖deriv G z₀‖ := by
    intro y hy
    have h1' := (bound y hy).1
    have h2' := (bound z₀ (hb α hα)).2
    linarith
  have h2 := (convex_closedBall b (R / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hGd.differentiableAt (isOpen_ball.mem_nhds (hsub hy)))) hd (hb α hα) (hb s hs)
  rw [← hlift s hs, ← hlift α hα] at h2
  have h3 : ‖P.eval (Z s) - P.eval (Z α)‖ ≤ R := by
    have a1 := hb s hs
    have a2 := hb α hα
    rw [mem_closedBall] at a1 a2
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ b).trans (by linarith)
  calc _ ≤ _ := h2
    _ ≤ 4096 * ‖deriv G z₀‖ * R := by gcongr
    _ = 32768 * (R / 2 * ‖deriv G z₀‖ / 4) := by ring
    _ ≤ _ := by gcongr

/-- the iterates of `F` are polynomials -/
lemma Rec.poly (R : Rec) (v : ℂ) (l : ℕ) : ∃ P : Polynomial ℂ, P.eval = (R.F v)^[l] ∧
    ∀ x, P.derivative.eval x = deriv (R.F v)^[l] x := by
  let P := PolynomialCovering.iteratedPolynomial Deg.d (R.c v) (R.n*l)
  have hP : P.eval=(R.F v)^[l] := by
    funext x
    change (PolynomialCovering.iteratedPolynomial Deg.d (R.c v) (R.n*l)).eval x=(R.F v)^[l] x
    rw [PolynomialCovering.iteratedPolynomial_eval,Rec.F,←Function.iterate_mul]
  exact ⟨P,hP,fun x=>by rw [←hP];exact (P.hasDerivAt x).deriv.symm⟩

/-! ## Following the outgoing coordinates downwards -/

section one
variable {c : Comp} {v : ℂ} {C : ℝ}

lemma pos_of_b {j : ℕ} (hE : Est c j v (1 / 400)) (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {P : ℂ}
    (hP : pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 50)) :
    π * j * ‖pos c j v P - (-1 / 2)‖ ≤ ‖c.b j v P‖ + j / 200 := by
  have h1 := (hE.bx_lips hj hv hP (y := -1 / 2) (mem_ball_self (by norm_num))).1
  have h2 := hE.bx_half hj hv
  rw [show c.bx j v (pos c j v P) = c.b j v P by rw [Comp.bx, ch_pos hE.he]] at h1
  exact h1.trans ((norm_sub_le _ _).trans (by linarith))

/-- The outgoing transitions from the turn `N` down to the turn `a`, for a point with a known coordinate. -/
lemma follow_down (h6 : StepInt C) (hC : 0 < C) {a N : ℕ} (ha : 2 ≤ a) (haC : 2000 * C0 ≤ a) (haN : a ≤ N)
    (hE : ∀ j, a ≤ j → j ≤ N → Est c j v (1 / 400)) (hv : ∀ j, a ≤ j → j ≤ N → ‖(j : ℂ) * v‖ ≤ 2 * cw) {Z : ℂ}
    (hZ : pos c N v Z ∈ ball (-1 / 2 : ℂ) (1 / 50)) (hb : ‖c.b N v Z‖ + 128 * C * C0 ^ 2 ≤ a / 400) :
    ∀ k, a + k ≤ N → pos c (N - k) v ((c.F v)^[k] Z) ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
      ‖c.b (N - k) v ((c.F v)^[k] Z) - c.b N v Z‖
        ≤ 128 * C * C0 ^ 2 * (1 / (((N - k : ℕ) : ℝ) - 1) - 1 / ((N : ℝ) - 1)) := by
  have hC0 := Passage.C0_pos
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  set C' := 128 * C * C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by positivity
  have hN1 : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hp : ∀ j, a ≤ j → j ≤ N → ∀ P, pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 50) → ‖c.b j v P - c.b N v Z‖ ≤ C' →
      pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 200) := by
    intro j h1 h2 P h3 h4
    have h5 : (a : ℝ) ≤ j := by exact_mod_cast h1
    have h7 : ‖c.b j v P‖ ≤ a / 400 := by
      have := norm_le_norm_add_norm_sub' (c.b j v P) (c.b N v Z); linarith
    have h8 := pos_of_b (hE j h1 h2) (by linarith) (hv j h1 h2) h3
    rw [mem_ball, dist_eq_norm]
    by_contra h
    push Not at h
    have h9 : π * j * (1 / 200) ≤ π * j * ‖pos c j v P - -1 / 2‖ := by gcongr
    have h10 : (0 : ℝ) ≤ j := by linarith
    nlinarith [Real.pi_gt_three]
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Function.iterate_zero, id, sub_self, norm_zero, mul_zero, le_refl, and_true]
    exact hp N haN le_rfl _ hZ (by simpa using hC'0.le)
  | succ k ih =>
    intro hk
    obtain ⟨y, hy, hyk⟩ : ∃ y, N - (k + 1) = y ∧ N - k = y + 1 := ⟨_, rfl, by omega⟩
    have hay : a ≤ y := by omega
    have hyN : y < N := by omega
    have hy' : (a : ℝ) ≤ y := by exact_mod_cast hay
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [hyk] at i1 i2
    rw [hy, Function.iterate_succ_apply']
    set W := (c.F v)^[k] Z
    have E0 := hE y hay hyN.le
    have E1 := hE (y + 1) (by omega) (by omega)
    obtain ⟨⟨x, hx, hx1⟩, h2⟩ := E0.step_out h6 (by linarith) (haC.trans hy') i1
    rw [ch_pos E1.he] at hx1 h2
    rw [Comp.bx, ch_pos E1.he] at h2
    have ht := Passage.tele hC'0 (x := (y : ℝ)) (by linarith)
    have hyc : ((y + 1 : ℕ) : ℝ) - 1 = y := by push_cast; ring
    rw [hyc] at i2
    have h3 : ‖c.b y v (c.F v W) - c.b N v Z‖ ≤ C' * (1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 1)) := by
      have e : c.b y v (c.F v W) - c.b N v Z = (c.b y v (c.F v W) - c.b (y + 1) v W) + (c.b (y + 1) v W - c.b N v Z) := by
        ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (h2.trans ht) i2).trans (le_of_eq ?_)); ring
    refine ⟨hp y hay hyN.le _ (by rw [hx1, pos_ch E0.he]; exact hx) (h3.trans ?_), h3⟩
    have hNr : (y : ℝ) + 1 ≤ N := by exact_mod_cast hyN
    have hpN : 0 < 1 / ((N : ℝ) - 1) := by have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
                                           positivity
    have hpy : 1 / ((y : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith

end one

end GeneralMultibrot.SibP
