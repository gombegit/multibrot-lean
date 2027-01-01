module

public import GeneralMultibrot.RepellingAccessFinish

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.PreperiodicAccessibility

set_option maxHeartbeats 1000000

/-- Every genuine inverse image of an accessible dynamical landing point
is accessible by a corresponding lifted phase, including the critical
preimage (where several phases may land together). -/
theorem exists_preimage_ray {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z v w : ℂ} (hc : c∈multibrotSet d)
    (hv : ‖v‖=1) (hz : criticalIter d c z=w)
    (hland : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 w)) :
    ∃ u : ℂ,‖u‖=1 ∧ u^d=v ∧ Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := by
  have hd0 : 0<d := by omega
  have hnorm (u : ℂ) (hu : u^d=v) : ‖u‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1) hd0.ne').mp
    rw [← norm_pow,hu,hv,one_pow]
  by_cases hw : w=c
  · rw [hw] at hz hland
    let u := v^((d:ℂ)⁻¹)
    have hu : u^d=v := Complex.cpow_nat_inv_pow _ hd0.ne'
    obtain ⟨z',hz',_,hzLand⟩ := ray_landing_pullback hd C hc (hnorm u hu) (by rwa [hu])
    have hz0 : z=0 := by
      unfold criticalIter at hz
      have he : z^d=0 := by linear_combination hz
      exact eq_zero_of_pow_eq_zero he
    have hz'0 : z'=0 := by
      unfold criticalIter at hz'
      have he : z'^d=0 := by linear_combination hz'
      exact eq_zero_of_pow_eq_zero he
    exact ⟨u,hnorm u hu,hu,by simpa [hz0,hz'0] using hzLand⟩
  · obtain ⟨e,he⟩ := exact_landing_preimages hd C hc hv hw hland
    let z₀ : {z : ℂ // z^d=w-c} := ⟨z,eq_sub_of_add_eq hz⟩
    let u₀ := e.symm z₀
    have heq : (e u₀:ℂ)=z := by dsimp [u₀]; rw [Equiv.apply_symm_apply]
    exact ⟨u₀,hnorm u₀ u₀.2,u₀.2,by simpa [heq] using he u₀⟩

/-- Every actual preimage of a repelling periodic point is the landing
point of an eventually periodic phase. In particular, the critical
value of every actual Misiurewicz parameter has such a ray. -/
theorem preperiodic_point_accessible {d n m : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c z : ℂ} (hc : c∈multibrotSet d)
    (hfix : orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m)
    (hrep : 1<‖cycleMultiplier d c (orbitPoint d c z m) n‖) :
    ∃ u : ℂ,‖u‖=1 ∧ (∃ k : ℕ,0<k ∧ (u^(d^m))^(d^k)=u^(d^m)) ∧
      Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := by
  induction m generalizing z with
  | zero=>
    simp only [orbitPoint_zero] at hfix hrep
    obtain ⟨u,hu,hper,hland⟩ := repelling_periodic_ray_accessible hd hn C hc hfix hrep
    exact ⟨u,hu,by simpa using hper,hland⟩
  | succ m ih=>
    have he : orbitPoint d c z (m+1)=orbitPoint d c (criticalIter d c z) m := by
      simp [orbitPoint,Function.iterate_succ_apply]
    rw [he] at hfix hrep
    obtain ⟨v,hv,⟨k,hk,hper⟩,hland⟩ := ih hfix hrep
    obtain ⟨u,hu,huv,hland'⟩ := exists_preimage_ray hd C hc hv (show criticalIter d c z=criticalIter d c z from rfl) hland
    refine ⟨u,hu,⟨k,hk,?_⟩,hland'⟩
    rw [pow_succ' (d:ℕ),pow_mul,huv]
    exact hper

end GeneralMultibrot.PreperiodicAccessibility
