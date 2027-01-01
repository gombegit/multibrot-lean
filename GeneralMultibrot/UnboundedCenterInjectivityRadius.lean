/- Degree-neutral half-plane propagation of the actual return separation,
adapted from Kurik MLC/Embed.lean, Apache-2.0, source pin
1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedCenterInjectivityMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane
namespace GeneralMultibrot.UnboundedCenterInjectivityRadius
open UnboundedFiniteOrbitArea UnboundedCenterInjectivityMetric
open UnboundedCenterPick (E)
set_option maxHeartbeats 1600000
variable [D : DynamicsDegree]

/-- Exact uniform hyperbolic displacement on the enlarged boundary
buffer disk. -/
theorem buffered_return_displacement {k C A : ℝ} (hk : 0<k) (hC : 1≤C) (hA : 6+20000*C≤A)
    {a : ℍ} {J : ℍ→ℍ}
    (hNear : ∀ z,‖ycay a z‖≤1-1/k→‖ycay a (J z)-ycay a z‖≤C/k) :
    ∀ z,‖ycay a z‖≤1-A/k→∀ u,dist u z≤2→dist u (J u)≤1/200 := by
  intro z hz u hu
  set U := ycay a u with hUd
  have hU1 : ‖U‖ < 1 := norm_ycay_lt _ _
  have hz1 : ‖ycay a z‖ < 1 := norm_ycay_lt _ _
  have hexp : Real.exp 2 ≤ 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h1 : E U ≤ 9 * E (ycay a z) := by
    rw [E_ycay, E_ycay]
    calc Real.exp (dist u a) ≤ Real.exp (2 + dist z a) := Real.exp_le_exp.2 (by linarith [dist_triangle u z a])
      _ ≤ _ := by rw [Real.exp_add]; gcongr
  have ha0 : 0 < A := by linarith
  have h2 : A / k ≤ 1 - ‖ycay a z‖ := by linarith
  have hak : 0 < A / k := by positivity
  have h3 : A / k ≤ 18 * (1 - ‖U‖) := by
    have e1 : (1 : ℝ) / (1 - ‖U‖) ≤ E U := by
      rw [E]; exact div_le_div_of_nonneg_right (by linarith [norm_nonneg U]) (by linarith)
    have e2 : E (ycay a z) ≤ 2 / (A / k) := by rw [E]; gcongr; linarith
    have e3 : 1 / (1 - ‖U‖) ≤ 18 / (A / k) := by
      refine e1.trans (h1.trans ?_)
      calc 9 * E (ycay a z) ≤ 9 * (2 / (A / k)) := by gcongr
        _ = _ := by ring
    rw [div_le_div_iff₀ (by linarith) hak] at e3; linarith
  set δ := 1 - ‖U‖ with hδ
  have hCk : 0 < C / k := by positivity
  have h4 : 1000 * (C / k) ≤ δ := by
    have : 20000 * (C / k) ≤ A / k := by rw [← mul_div_assoc]; gcongr; linarith
    linarith
  have h5 : 1 / k ≤ C / k := by gcongr
  have h6 := hNear u (by linarith)
  set V := ycay a (J u) with hV
  have h8 : δ / 2 ≤ 1 - ‖V‖ := by
    have := norm_le_norm_add_norm_sub' V U
    linarith
  have hs1 := sinh_dist_chart a u (J u)
  rw [←hV,←hUd] at hs1
  have h9 : δ / 2 ≤ √((1 - ‖U‖ ^ 2) * (1 - ‖V‖ ^ 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : δ ≤ 1 - ‖U‖ ^ 2 := by nlinarith [norm_nonneg U]
    have e2 : δ / 2 ≤ 1 - ‖V‖ ^ 2 := by nlinarith [norm_nonneg V,norm_ycay_lt a (J u)]
    nlinarith
  have h10 : Real.sinh (dist u (J u) / 2) ≤ 1 / 400 := by
    refine hs1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    rw [norm_sub_rev]
    linarith
  have := (Real.self_le_sinh_iff.2 (by positivity : 0 ≤ dist u (J u) / 2)).trans h10
  linarith

/-- Base fiber separation and actual small displacement propagate to
every point in the buffered disk by the radial hyperbolic path. -/
theorem buffered_return_separation {Y : Set ℂ} {q : ℍ→ℂ} (hq : Cov Y q)
    {P : ℂ→ℂ} (hP : Differentiable ℂ P) {J : ℍ→ℍ} (hJ : Hol (up J))
    (hLift : ∀ z,P (q (J z))=q z) {a : ℍ} (ha : J a=a)
    (hFix : ∀ z w,J z=z→J w=w→z=w) (hSep : Sep q a (1/10))
    {A k : ℝ} (hA : 0<A) (hk : 0<k)
    (hDisp : ∀ z,‖ycay a z‖≤1-A/k→∀ u,dist u z≤2→dist u (J u)≤1/200) :
    ∀ z,‖ycay a z‖≤1-A/k→Sep q z (1/10) := by
  intro z hz
  set U := ycay a z with hUd
  have hU1 : ‖U‖ < 1 := norm_ycay_lt _ _
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * U‖ ≤ ‖U‖ := fun t ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  set x : ℝ → ℍ := fun t => UpperHalfPlane.ofComplex (cay a (t * U)) with hx
  have hxc : ∀ t ∈ Icc (0 : ℝ) 1, (x t : ℂ) = cay a (t * U) := fun t h => by
    rw [hx]; exact congrArg _ (UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ ((ht t h).trans_lt hU1)))
  have hxy : ∀ t ∈ Icc (0 : ℝ) 1, ycay a (x t) = t * U := fun t h => by
    obtain ⟨w, hw⟩ := ycay_surj a ((ht t h).trans_lt hU1)
    have : x t = w := UpperHalfPlane.ext (by rw [hxc t h, ← hw, cay_ycay])
    rw [this, hw]
  have hx0 : x 0 = a := UpperHalfPlane.ext (by rw [hxc 0 (by simp)]; simp [cay_zero])
  have hx1 : x 1 = z := UpperHalfPlane.ext (by rw [hxc 1 (by simp), ofReal_one, one_mul, cay_ycay])
  have hcont : ContinuousOn x (Icc 0 1) := by
    rw [UpperHalfPlane.isEmbedding_coe.continuousOn_iff]
    refine ContinuousOn.congr (f := fun t : ℝ => cay a (t * U)) (fun t h => ?_) fun t h => hxc t h
    have h1 := (diff_cay a ((ht t h).trans_lt hU1)).continuousAt
    exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * U) h1 (by fun_prop)).continuousWithinAt
  have h0 : Sep q (x 0) (1/10) := hx0.symm ▸ hSep
  have := sep_path hq hP hJ hLift hFix hcont (by rw [hx0];exact ha) h0
    (fun t h=>hDisp (x t) (by rw [hxy t h];exact (ht t h).trans hz)) 1 (by simp)
  rwa [hx1] at this

end GeneralMultibrot.UnboundedCenterInjectivityRadius
