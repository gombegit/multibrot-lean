/- Degree-neutral repeated inverse-return shrink: source Kurik Apache-2.0,
`MLC/LoopLength.lean` capture_turns, pinned 1927e00ddc59. The actual
inverse-lift iteration additionally retains every physical return identity. -/
module
public import GeneralMultibrot.UnboundedMovingPhysicalContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualRepeatedReturn
open UnboundedMovingActualConf
set_option maxHeartbeats 1200000

lemma norm_iterate_le {g : ℂ → ℂ} {q R : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hI : ∀ u, ‖u‖ < R → ‖g u‖ ≤ q * ‖u‖) (m : ℕ) :
    ∀ u, ‖u‖ < R → ‖g^[m] u‖ ≤ q ^ m * ‖u‖ := by
  induction m with
  | zero => intro u _; simp
  | succ m ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    have h1 := ih u hu
    have h2 : ‖g^[m] u‖ < R := lt_of_le_of_lt (h1.trans (by
      calc q ^ m * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact pow_le_one₀ hq hq1
        _ = ‖u‖ := one_mul _)) hu
    calc ‖g (g^[m] u)‖ ≤ q * ‖g^[m] u‖ := hI _ h2
      _ ≤ q * (q ^ m * ‖u‖) := by gcongr
      _ = q ^ (m + 1) * ‖u‖ := by ring

/-- `e^{-2x} ≤ 1 - x` on `[0, 1/2]`. -/
lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.exp_pos (2 * x)]

/-- **The capture step of Lemma 12.4, large `k`**: "multiplication by `1 - c₈δ²/(2k)` that many times takes
`𝔻_a` into `𝔻_{a'}`", `𝔻_a = D(0, 1 - a/k)`, for `m ≥ 4a'/(c₈δ²)` (that is, `⌈Cδ^{-2}a'⌉` turns with
`C = 4/c₈`) and `a' ≤ k/2`. `g` is the inverse lift `I`, contracting by (7.3) (Lemma 7.3(a), NEW). -/
theorem capture_turns {c₈ δ k a a' : ℝ} (hc₈ : 0 < c₈) (hδ : 0 < δ) (hy : c₈ * δ ^ 2 / (2 * k) ≤ 1)
    (hk : 0 < k) (ha : 0 ≤ a) (ha' : 0 ≤ a') (ha'k : a' ≤ k / 2) {g : ℂ → ℂ}
    (hI : ∀ u, ‖u‖ < 1 - a / k → ‖g u‖ ≤ (1 - c₈ * δ ^ 2 / (2 * k)) * ‖u‖) {m : ℕ}
    (hm : 4 * a' / (c₈ * δ ^ 2) ≤ m) : ∀ u, ‖u‖ < 1 - a / k → ‖g^[m] u‖ < 1 - a' / k := by
  set y := c₈ * δ ^ 2 / (2 * k)
  have hy0 : 0 < y := by positivity
  intro u hu
  have h2 := norm_iterate_le (g := g) (q := 1 - y) (R := 1 - a / k) (by linarith) (by linarith) hI m u hu
  -- `(1 - y)^m ≤ e^{-ym} ≤ e^{-2a'/k} ≤ 1 - a'/k`
  have h3 : (1 - y) ^ m ≤ Real.exp (-(y * m)) := by
    have h0 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    calc (1 - y) ^ m ≤ Real.exp (-y) ^ m := pow_le_pow_left₀ (by linarith) h0 m
      _ = Real.exp (-(y * m)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h4 : 2 * (a' / k) ≤ y * m := by
    have : y * (4 * a' / (c₈ * δ ^ 2)) = 2 * (a' / k) := by simp only [y]; field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hm hy0.le
  have h5 : Real.exp (-(y * m)) ≤ 1 - a' / k := by
    refine (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_two_mul_le (by positivity) ?_)
    rw [div_le_iff₀ hk]; linarith
  have h6 : ‖u‖ < 1 := by have : 0 ≤ a / k := by positivity
                          linarith
  have hpow0 : 0 ≤ (1 - y) ^ m := pow_nonneg (by linarith) m
  have hk2 : a' / k ≤ 1 / 2 := by rw [div_le_iff₀ hk]; linarith
  rcases hpow0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at h2; linarith
  · calc ‖g^[m] u‖ ≤ (1 - y) ^ m * ‖u‖ := h2
      _ < (1 - y) ^ m * 1 := mul_lt_mul_of_pos_left h6 h0
      _ = (1 - y) ^ m := mul_one _
      _ ≤ 1 - a' / k := h3.trans h5


/-- Exact multiplicative return identity for all real scalar-contractive
physical inverse turns, retaining the same original based cover. -/
theorem actual_inverse_turns_iterate {d n:ℕ}{c:ℂ}{P J:ℂ→ℂ}{r q:ℝ}
    (hr:r≤1)(hq:0≤q)(hq1:q≤1)(hI:InvLift d c P P n r J)
    (hContract:∀u∈ball (0:ℂ) r,‖J u‖≤q*‖u‖)(m:ℕ):
    InvLift d c P P (m*n) r (J^[m])∧
      MapsTo (J^[m]) (ball 0 r) (ball 0 r)∧
      ∀u∈ball (0:ℂ) r,‖J^[m] u‖≤q^m*‖u‖:=by
  have hMaps:MapsTo J (ball 0 r) (ball 0 r):=by
    intro u hu
    have he:q*‖u‖≤‖u‖:=by simpa using mul_le_mul_of_nonneg_right hq1 (norm_nonneg u)
    exact mem_ball_zero_iff.2 ((hContract u hu).trans_lt (he.trans_lt (mem_ball_zero_iff.1 hu)))
  have hDiffAll:∀l:ℕ,DifferentiableOn ℂ (J^[l]) (ball 0 r):=by
    intro l
    induction l with
    |zero=>simpa using (differentiableOn_id : DifferentiableOn ℂ id (ball (0:ℂ) r))
    |succ l ih=>rw [Function.iterate_succ'];exact hI.diff.comp ih (hMaps.iterate l)
  have hZeroAll:∀l:ℕ,J^[l] 0=0:=by
    intro l
    induction l with
    |zero=>rfl
    |succ l ih=>rw [Function.iterate_succ_apply',ih,hI.zero]
  have hEqAll:∀l:ℕ,∀u∈ball (0:ℂ) r,(criticalIter d c)^[l*n] (P (J^[l] u))=P u:=by
    intro l
    induction l with
    |zero=>intro u hu;simp
    |succ l ih=>
      intro u hu
      rw [Nat.succ_mul,Function.iterate_add_apply,Function.iterate_succ_apply']
      rw [hI.eq _ ((hMaps.iterate l) hu),ih u hu]
  have hIm:MapsTo (J^[m]) (ball 0 r) (ball 0 r):=hMaps.iterate m
  refine ⟨⟨hDiffAll m,hIm.mono_right (ball_subset_ball hr),hZeroAll m,hEqAll m⟩,hIm,?_⟩
  intro u hu
  exact norm_iterate_le hq hq1 (fun v hv=>hContract v (mem_ball_zero_iff.2 hv)) m u (mem_ball_zero_iff.1 hu)

/-- Scalar factor itself for the source capture step; this is independent
of the chosen physical disk coordinate and valid for every real budget. -/
theorem actual_capture_factor {c₈ δ k a a':ℝ}(hc₈:0<c₈)(hδ:0<δ)
    (hy:c₈*δ^2/(2*k)≤1)(hk:0<k)(ha:0≤a)(haa':a≤a')(ha'k:a'≤k/2)
    {m:ℕ}(hm:4*a'/(c₈*δ^2)≤m):
    (1-c₈*δ^2/(2*k))^m*(1-a/k)≤1-a'/k:=by
  let y:=c₈*δ^2/(2*k)
  have hy0:0<y:=by dsimp [y];positivity
  have hq:0≤1-y:=by dsimp [y];linarith
  have hA':0≤a':=ha.trans haa'
  have he:(1-y)^m≤Real.exp (-(y*m)):=by
    calc (1-y)^m≤Real.exp (-y)^m:=pow_le_pow_left₀ hq (by linarith [Real.add_one_le_exp (-y)]) m
      _=Real.exp (-(y*m)):=by rw [←Real.exp_nat_mul];ring_nf
  have hYM:2*(a'/k)≤y*m:=by
    have hEq:y*(4*a'/(c₈*δ^2))=2*(a'/k):=by dsimp [y];field_simp <;> ring
    rw [←hEq];exact mul_le_mul_of_nonneg_left hm hy0.le
  have hSmall:Real.exp (-(y*m))≤1-a'/k:=by
    refine (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_two_mul_le (by positivity) ?_)
    rw [div_le_iff₀ hk];linarith
  change (1-y)^m*(1-a/k)≤1-a'/k
  calc (1-y)^m*(1-a/k)≤(1-y)^m*1:=mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (pow_nonneg hq _)
    _=(1-y)^m:=by ring
    _≤_:=he.trans hSmall

/-- Actual capture by the smaller based disk after the literal ceiling
number of full inverse returns. Both the physical map equation and the
new target radius are retained. -/
theorem actual_capture_inverse_turns {d n k:ℕ}{c:ℂ}{P J:ℂ→ℂ}{c₈ δ a a':ℝ}
    (hc₈:0<c₈)(hδ:0<δ)(hk:0<k)(hy:c₈*δ^2/(2*k)≤1)
    (ha:0≤a)(haa':a≤a')(ha'k:a'≤(k:ℝ)/2)
    (hI:InvLift d c P P n (1-a/k) J)
    (hContract:∀u∈ball (0:ℂ) (1-a/k),‖J u‖≤(1-c₈*δ^2/(2*k))*‖u‖):
    let m:=⌈4*a'/(c₈*δ^2)⌉₊
    InvLift d c P P (m*n) (1-a/k) (J^[m])∧
      MapsTo (J^[m]) (ball 0 (1-a/k)) (ball 0 (1-a'/k))∧
      (∀u∈ball (0:ℂ) (1-a/k),(criticalIter d c)^[m*n] (P (J^[m] u))=P u):=by
  intro m
  have hkr:0<(k:ℝ):=by exact_mod_cast hk
  have hq:0≤1-c₈*δ^2/(2*k):=by linarith
  have hq1:1-c₈*δ^2/(2*k)≤1:=by exact sub_le_self _ (by positivity)
  have hr:1-a/(k:ℝ)≤1:=sub_le_self _ (by positivity)
  obtain ⟨hIter,_,hNorm⟩:=actual_inverse_turns_iterate hr hq hq1 hI hContract m
  refine ⟨hIter,?_,hIter.eq⟩
  intro u hu
  apply mem_ball_zero_iff.2
  exact capture_turns hc₈ hδ hy hkr ha (ha.trans haa') ha'k
    (fun v hv=>hContract v (mem_ball_zero_iff.2 hv)) (Nat.le_ceil _) u (mem_ball_zero_iff.1 hu)

end GeneralMultibrot.UnboundedActualRepeatedReturn
