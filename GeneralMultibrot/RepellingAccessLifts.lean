module

public import GeneralMultibrot.RationalRayLanding

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Every point of the actual exterior is on a true ray at its actual
Green potential. -/
theorem exists_log_ray_of_green_pos {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c w : ℂ} (hc : c∈multibrotSet d)
    (hG : 0<greenPotential d c w) :
    ∃ u : ℂ,‖u‖=1 ∧ logRay χ c u (Real.log (greenPotential d c w):ℂ)=w := by
  have hdom : (c,w)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c w
    simpa [greenPotential_zero_of_mem hd hc] using hG
  let u := φ (c,w)/(Real.exp (greenPotential d c w):ℂ)
  have hnorm : ‖φ (c,w)‖=Real.exp (greenPotential d c w) := C.phi_norm _ hdom
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_div,hnorm,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact div_self (Real.exp_pos _).ne'
  refine ⟨u,hu,?_⟩
  rw [logRay_real,Real.exp_log hG,rayPt]
  have hmul : (Real.exp (greenPotential d c w):ℂ)*u=φ (c,w) := by
    dsimp [u]
    field_simp
  rw [hmul]
  exact C.chi_phi _ hdom

/-- Any genuine local contracting inverse disk has inverse iterates
in the same disk, with exact return identity and exponential contraction.
No angular or renormalization marking is assumed. -/
theorem inverse_iterate_estimate {d n : ℕ} {c x : ℂ} {g : ℂ→ℂ} {r L : ℝ}
    (hL : 1<L)
    (hinv : ∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L)
    {w : ℂ} (hw : w∈closedBall x r) (j : ℕ) :
    g^[j] w∈closedBall x r ∧ ‖g^[j] w-x‖≤‖w-x‖/L^j ∧
      (criticalIter d c)^[n*j] (g^[j] w)=w := by
  induction j with
  | zero=>simpa using hw
  | succ j ih=>
    have hn := hcon _ ih.1
    have hL0 : 0<L := lt_trans zero_lt_one hL
    have hmem : g (g^[j] w)∈closedBall x r := by
      rw [mem_closedBall_iff_norm] at ih ⊢
      exact (hn.trans (div_le_self (norm_nonneg _) hL.le)).trans ih.1
    rw [Function.iterate_succ_apply']
    refine ⟨hmem,?_ ,?_⟩
    · rw [pow_succ,← div_div]
      exact hn.trans (div_le_div_of_nonneg_right ih.2.1 hL0.le)
    · rw [Nat.mul_succ,Function.iterate_add_apply,hinv _ ih.1,ih.2.2]

/-- Uniqueness of inverse return along any actual continuous exterior
path from its marked initial point. -/
theorem exterior_lift_eqOn {Y : Type*} [TopologicalSpace Y]
    {d n : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A : Set Y} (hA : IsPreconnected A) {f r r' : Y→ℂ}
    (hr : ContinuousOn r A) (hr' : ContinuousOn r' A)
    (hp : ∀ z∈A,(criticalIter d c)^[n] (r z)=f z)
    (hp' : ∀ z∈A,(criticalIter d c)^[n] (r' z)=f z)
    (hG : ∀ z∈A,0<greenPotential d c (f z))
    {z : Y} (hz : z∈A) (he : r z=r' z) : EqOn r r' A := by
  apply moving_iterate_roots_eqOn (by omega : 0<d) n hA
    (c:=fun _=>c) continuousOn_const hr hr' hp hp' _ hz he
  intro v hv
  exact basin_avoids_criticalValues hd hc n
    (fun h=> (hG v hv).ne' (greenPotential_zero_of_mem_filled hd h))

end GeneralMultibrot.RepellingAccessibility
