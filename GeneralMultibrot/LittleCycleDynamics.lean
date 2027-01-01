/-
Genuine degree-d polynomial-like filled sets and local inverse estimates.
The degree-independent shadow estimate follows the pinned Kurik PbG
argument, with actual degree-d iterate coverings in place of square roots.
-/
module
public import GeneralMultibrot.RigidityNoWandering
public import GeneralMultibrot.RayNormalFamily
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.RigidityCoefficientSpread

namespace GeneralMultibrot.LittleCycleDynamics

/-- Actual iterate derivative is nonzero on every fiber over a value
    avoiding the positive critical orbit. -/
theorem iterate_deriv_ne_zero {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) {z : ℂ}
    (hz : (criticalIter d c)^[n] z ∉ criticalValueSet d c n) :
    deriv ((criticalIter d c)^[n]) z ≠ 0 := by
  intro h
  have he : deriv ((criticalIter d c)^[n]) z = ((iteratedPolynomial d c n).derivative).eval z := by
    rw [show (criticalIter d c)^[n] = (iteratedPolynomial d c n).eval from
      funext (fun w => (iteratedPolynomial_eval d c w n).symm)]
    exact ((iteratedPolynomial d c n).hasDerivAt z).deriv
  have hW : (iteratedPolynomial d c n).eval z ∈
      (iteratedPolynomial d c n).eval '' {z | ((iteratedPolynomial d c n).derivative).eval z = 0} :=
    ⟨z,he.symm.trans h,rfl⟩
  rw [iterate_exact_critical_values hd c n,iteratedPolynomial_eval] at hW
  exact hz hW

theorem iterate_holo (d : ℕ) (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((criticalIter d c)^[n]) := fun z =>
  (dl_hasDerivAt d c n z).differentiableAt

/-- Actual holomorphic inverse of the iterate on a disk, anchored at any
    chosen preimage of its center; the homotopy is the straight-line actual
    moving-root lift, not a hypothetical Riemann or branch theorem. -/
theorem inverse_on_ball {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hroot : (criticalIter d c)^[n] z = a)
    (havoid : ball a r ⊆ (criticalValueSet d c n)ᶜ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a r) ∧
      (∀ w ∈ ball a r, (criticalIter d c)^[n] (G w) = w) ∧ G a = z := by
  let U := ball a r
  let p : ℝ × ℂ → ℂ := fun x => (1-x.1) • a + x.1 • x.2
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hpm : MapsTo p (Icc 0 1 ×ˢ U) U := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    exact (convex_ball a r) (mem_ball_self hr) hw (by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨L,hLc,hL,hL0⟩ := lift_moving_parameter_iterate (by omega : 0 < d) n
    (A := U) (c := fun _ => c) continuousOn_const hp.continuousOn
    (fun x hx => havoid (hpm hx))
    (r₀ := fun _ => z) continuousOn_const (fun w hw => by simpa [p] using hroot)
  let G : ℂ → ℂ := fun w => L (1,w)
  have hGc : ContinuousOn G U :=
    hLc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨by simp,hw⟩)
  have hG : ∀ w ∈ U, (criticalIter d c)^[n] (G w) = w := by
    intro w hw
    simpa [G,p] using hL (1,w) ⟨by simp,hw⟩
  have hGa : G a = z := by
    have huniq := moving_iterate_roots_eqOn (by omega : 0 < d) n
      (convex_Icc (0:ℝ) 1).isPreconnected
      (c := fun _ => c) (g := fun _ => a) (r := fun t => L (t,a)) (r' := fun _ => z)
      continuousOn_const
      (hLc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_ball_self hr⟩))
      continuousOn_const
      (fun t ht => by
        have he := hL (t,a) ⟨ht,mem_ball_self hr⟩
        change _ = (1-t) • a+t • a at he
        simpa only [← add_smul,sub_add_cancel,one_smul] using he)
      (fun _ _ => hroot) (fun _ _ => havoid (mem_ball_self hr))
      (y := 0) (by simp) (hL0 a (mem_ball_self hr))
    exact huniq (show (1:ℝ) ∈ Icc 0 1 by simp)
  refine ⟨G,?_,hG,hGa⟩
  intro w hw
  have hdiff := iterate_holo d c n (G w)
  have hne := iterate_deriv_ne_zero hd c n (z := G w) (by rw [hG w hw]; exact havoid hw)
  exact (HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds hw))
    hdiff.hasDerivAt hne (by filter_upwards [isOpen_ball.mem_nhds hw] using hG)).differentiableAt.differentiableWithinAt

/-- An orbit whose endpoint is in a sufficiently large closed disk has
    remained there. -/
theorem backward_bound {d : ℕ} (hd : 2 ≤ d) {c y : ℂ} {R : ℝ} (hR : 2+‖c‖ ≤ R)
    {N : ℕ} (h : ‖(criticalIter d c)^[N] y‖ ≤ R) : ‖y‖ ≤ R := by
  by_contra! hy
  have h' := escape hd (r := 1) le_rfl (by linarith : ‖c‖ ≤ ‖y‖) (by linarith [norm_nonneg c] : 1+1 ≤ ‖y‖) N
  simp only [one_pow,one_mul] at h'
  linarith

theorem iterate_filled_norm_bound (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∈ filledJuliaSet d c) (n : ℕ) : ‖(criticalIter d c)^[n] z‖ ≤ 1+‖c‖ := by
  have he : ∀ n : ℕ, (criticalIter d c)^[n] z ∈ filledJuliaSet d c := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [iterate_succ_apply']
      rw [← preimage_filledJuliaSet hd c] at ih
      exact ih
  have hh := filledJuliaSet_subset_closedBall hd c (he n)
  rwa [mem_closedBall_zero_iff] at hh

/-- A disk in the actual filled set whose images avoid all of B admits a
    uniform relative shadowing ball at each iterate. Every forward image
    of the shadowing ball still avoids B. All positive critical orbit
    values must be in B; no Fatou classification or root choice assumed. -/
theorem shadow {d : ℕ} (hd : 2 ≤ d) {c z : ℂ} {B : Set ℂ}
    (hB : B.Nonempty) (hBc : IsClosed B)
    (h0 : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ B) {r : ℝ}
    (hr : 0 < r) (hf : ball z r ⊆ filledJuliaSet d c)
    (hav : ∀ k, ∀ w ∈ ball z r, (criticalIter d c)^[k] w ∉ B) :
    ∃ κ > 0, ∀ k m w, ‖w-(criticalIter d c)^[k] z‖ ≤ κ*infDist ((criticalIter d c)^[k] z) B →
      (criticalIter d c)^[m] w ∉ B := by
  let R0 := 1+‖c‖
  have horb := iterate_filled_norm_bound d hd (hf (mem_ball_self hr))
  obtain ⟨b0,hb0⟩ := hB
  let R := max (2+‖c‖) (R0+(R0+‖b0‖))
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min (1/2) (r/(4*R)),by positivity,fun k m w hw hm => ?_⟩
  let x := (criticalIter d c)^[k] z
  let δ := infDist x B
  have hδ : 0 < δ := (hBc.notMem_iff_infDist_pos ⟨b0,hb0⟩).1 (hav k z (mem_ball_self hr))
  have hδR : δ ≤ R0+‖b0‖ := by
    refine (infDist_le_dist_of_mem hb0).trans ?_
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [horb k])
  have hδB : ball x δ ⊆ (criticalValueSet d c k)ᶜ := by
    intro y hy
    rw [mem_compl_iff,not_mem_criticalValueSet_iff]
    intro j hj hjk h
    exact notMem_of_dist_lt_infDist (s := B) (x := x) (y := y)
      (by rw [dist_comm]; exact hy) (h ▸ h0 j (by omega))
  obtain ⟨G,hG,hGval,hGx⟩ := inverse_on_ball hd c k hδ (show (criticalIter d c)^[k] z = x from rfl) hδB
  have hGR : ∀ y ∈ ball x δ, ‖G y‖ ≤ R := by
    intro y hy
    refine backward_bound hd (le_max_left _ _) (N := k) ?_
    rw [hGval y hy]
    have hy' : ‖y-x‖ < δ := by rwa [mem_ball,dist_eq_norm] at hy
    calc
      ‖y‖ = ‖(y-x)+x‖ := by congr 1; ring
      _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
      _ ≤ (R0+‖b0‖)+R0 := add_le_add (hy'.le.trans hδR) (horb k)
      _ ≤ R := by dsimp [R]; linarith [le_max_right (2+‖c‖) (R0+(R0+‖b0‖))]
  have hwD : w ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm]
    exact hw.trans_lt (by
      have hh : min (1/2 : ℝ) (r/(4*R))*δ ≤ δ/2 := by nlinarith [min_le_left (1/2:ℝ) (r/(4*R))]
      linarith)
  have hmaps : MapsTo G (ball x δ) (closedBall (G x) (2*R)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hGR y hy,hGR x (mem_ball_self hδ)])
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG hmaps hwD
  rw [hGx,dist_eq_norm,dist_eq_norm] at hdist
  have hGw : G w ∈ ball z r := by
    rw [mem_ball,dist_eq_norm]
    refine hdist.trans_lt ?_
    have hκ := min_le_right (1/2:ℝ) (r/(4*R))
    calc
      (2*R)/δ*‖w-x‖ ≤ (2*R)/δ*(r/(4*R)*δ) :=
        mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hκ hδ.le)) (by positivity)
      _ = r/2 := by field_simp; norm_num
      _ < r := half_lt_self hr
  exact hav (m+k) (G w) hGw (by rw [iterate_add_apply,hGval _ hwD]; exact hm)

end GeneralMultibrot.LittleCycleDynamics
