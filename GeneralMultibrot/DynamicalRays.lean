module

public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ActualJuliaConnectivity

@[expose] public section

/-! Genuine external rays of the actual degree-d dynamical plane.
The Böttcher conjugacy, Green potential and d-fold phase winding are
proved for actual polynomials, independent of rational landing itself. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.DynamicalRays
set_option maxHeartbeats 1000000
open ActualDynamicalBoettcher DynamicalBoettcherGlobal

variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)

noncomputable def rayPt (χ : ℂ × ℂ → ℂ) (c u : ℂ) (t : ℝ) :=
  χ (c,(Real.exp t:ℂ)*u)

include hd C hc

omit C in theorem ray_target {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    (c,(Real.exp t:ℂ)*u)∈dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖(Real.exp t:ℂ)*u‖
  rw [greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,norm_real,
    Real.norm_of_nonneg (Real.exp_pos t).le,hu,mul_one,Real.one_lt_exp_iff]
  exact ht

theorem ray_domain {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    (c,rayPt χ c u t) ∈ dynamicalDomain d := by
  exact C.chi_maps (c,(Real.exp t:ℂ)*u) (ray_target hd hc hu ht)

theorem ray_phi {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    φ (c,rayPt χ c u t) = (Real.exp t:ℂ)*u := by
  exact C.phi_chi (c,(Real.exp t:ℂ)*u) (ray_target hd hc hu ht)

theorem ray_green {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    greenPotential d c (rayPt χ c u t)=t := by
  have h := C.phi_norm (c,rayPt χ c u t) (ray_domain hd C hc hu ht)
  rw [ray_phi hd C hc hu ht,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos t).le,
    hu,mul_one,Real.exp_eq_exp] at h
  exact h.symm

theorem continuousOn_ray {u : ℂ} (hu : ‖u‖=1) :
    ContinuousOn (rayPt χ c u) (Ioi 0) := by
  have h : Continuous (fun t : ℝ => (c,(Real.exp t:ℂ)*u)) := by fun_prop
  exact C.chi_cont.comp h.continuousOn (fun t ht=>ray_target hd hc hu ht)

theorem ray_not_mem_filledJulia {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    rayPt χ c u t ∉ filledJuliaSet d c := by
  intro hm
  have h0 := greenPotential_zero_of_mem_filled hd hm
  rw [ray_green hd C hc hu ht] at h0
  exact ht.ne' h0

/-- Actual ray conjugacy: one dynamical step takes the phase to its d-th
power and the potential to d times its previous value. -/
theorem map_ray {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    criticalIter d c (rayPt χ c u t) = rayPt χ c (u^d) ((d:ℝ)*t) := by
  let z := rayPt χ c u t
  have hz := ray_domain hd C hc hu ht
  have hz' : (c,criticalIter d c z)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c (criticalIter d c z)
    rw [greenPotential_step d hd,greenPotential_zero_of_mem hd hc,show greenPotential d c z=t from ray_green hd C hc hu ht]
    exact mul_pos (by exact_mod_cast (show 0<d by omega)) ht
  have hu' : ‖u^d‖=1 := by rw [norm_pow,hu,one_pow]
  have ht' : 0<(d:ℝ)*t := mul_pos (by exact_mod_cast (show 0<d by omega)) ht
  have he := C.conjugacy (c,z) hz
  change φ (c,criticalIter d c z) = φ (c,z) ^ d at he
  rw [show φ (c,z)=(Real.exp t:ℂ)*u from ray_phi hd C hc hu ht,mul_pow,← ofReal_pow,← Real.exp_nat_mul] at he
  have hr := C.chi_phi (c,criticalIter d c z) hz'
  change χ (c,φ (c,criticalIter d c z)) = criticalIter d c z at hr
  rw [he] at hr
  exact hr.symm

theorem map_iterate_ray {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) (n : ℕ) :
    (criticalIter d c)^[n] (rayPt χ c u t) =
      rayPt χ c (u^(d^n)) ((d:ℝ)^n*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_ray hd C hc (by simp [norm_pow,hu])
        (mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) ht),pow_succ (d:ℕ),pow_mul,
        pow_succ (d:ℝ)]
      congr 1
      ring

/-- A landing point, whenever shown to exist, lies on the actual Julia
boundary, not merely somewhere in the filled set. -/
theorem landing_mem_boundary {u w : ℂ} (hu : ‖u‖=1)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 w)) :
    w∈frontier (filledJuliaSet d c) := by
  have hcont : Continuous (fun z:ℂ=>greenPotential d c z) := by
    have hp : Continuous (fun z:ℂ=>(c,z)) := by fun_prop
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hlim := (hcont.tendsto w).comp hland
  have he : (fun t:ℝ=>greenPotential d c (rayPt χ c u t)) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ray_green hd C hc hu ht
  have h0 : Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have G0 := tendsto_nhds_unique (hlim.congr' he) h0
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ((mem_filledJuliaSet_iff_green hd).2 G0),?_⟩
  apply mem_closure_of_tendsto hland
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ray_not_mem_filledJulia hd C hc hu ht

end GeneralMultibrot.DynamicalRays
