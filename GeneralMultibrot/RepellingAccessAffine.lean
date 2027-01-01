module

public import GeneralMultibrot.RepellingAccessConnector

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- The true logarithmic exterior parameterization. -/
noncomputable def Elog (χ : ℂ × ℂ → ℂ) (c z : ℂ) := χ (c,Complex.exp z)

theorem Elog_round {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hc : c∈multibrotSet d) (hz : 0<z.re) : (c,Complex.exp z)∈dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖Complex.exp z‖
  rw [greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_exp,Real.one_lt_exp_iff]
  exact hz

theorem Elog_green {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z : ℂ} (hc : c∈multibrotSet d) (hz : 0<z.re) :
    greenPotential d c (Elog χ c z)=z.re := by
  have hq := Elog_round hd hc hz
  have hnorm := C.phi_norm _ (C.chi_maps _ hq)
  rw [C.phi_chi _ hq,norm_exp,Real.exp_eq_exp] at hnorm
  exact hnorm.symm

theorem Elog_phi {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z : ℂ} (hc : c∈multibrotSet d) (hz : 0<z.re) :
    φ (c,Elog χ c z)=Complex.exp z := C.phi_chi _ (Elog_round hd hc hz)

theorem Elog_iterate {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z : ℂ} (hc : c∈multibrotSet d) (hz : 0<z.re) (m : ℕ) :
    (criticalIter d c)^[m] (Elog χ c z)=Elog χ c ((d:ℂ)^m*z) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hreal (k : ℕ) : (((d:ℂ)^k)*z).re=(d:ℝ)^k*z.re := by
    rw [← ofReal_natCast,← ofReal_pow,re_ofReal_mul]
  have hp (k : ℕ) : 0<(((d:ℂ)^k)*z).re := by rw [hreal]; positivity
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Function.iterate_succ_apply',ih]
    let y := Elog χ c ((d:ℂ)^m*z)
    have hyG : greenPotential d c y=((d:ℂ)^m*z).re := Elog_green hd C hc (hp m)
    have hy : (c,y)∈dynamicalDomain d := by
      change greenPotential d c 0<greenPotential d c y
      rw [greenPotential_zero_of_mem hd hc,hyG]
      exact hp m
    have hy' : (c,criticalIter d c y)∈dynamicalDomain d := by
      change greenPotential d c 0<greenPotential d c (criticalIter d c y)
      rw [greenPotential_zero_of_mem hd hc,greenPotential_step d hd,
        hyG]
      exact mul_pos hd0 (hp m)
    have he := C.conjugacy _ hy
    change φ (c,criticalIter d c y)=φ (c,y)^d at he
    rw [show φ (c,y)=Complex.exp ((d:ℂ)^m*z) from Elog_phi hd C hc (hp m),← exp_nat_mul] at he
    have hmul : (d:ℂ)*((d:ℂ)^m*z)=(d:ℂ)^(m+1)*z := by rw [pow_succ]; ring
    rw [hmul] at he
    have hchi := C.chi_phi (c,criticalIter d c y) hy'
    change χ (c,φ (c,criticalIter d c y))=criticalIter d c y at hchi
    rw [he] at hchi
    exact hchi.symm

theorem Elog_continuousOn {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {P : Set ℂ} (hP : ∀ z∈P,0<z.re) :
    ContinuousOn (Elog χ c) P :=
  C.chi_cont.comp (by fun_prop : Continuous (fun z : ℂ=>(c,Complex.exp z))).continuousOn
    (fun z hz=>Elog_round hd hc (hP z hz))

/-- Exterior inverse branch is an affine contraction in the unwrapped
coordinate, with exact translation by an integer number of turns. -/
noncomputable def affineTurn (d N : ℕ) (κ : ℤ) (z : ℂ) :=
  (z+(κ:ℂ)*(2*Real.pi*I))/(d:ℂ)^N

theorem affineTurn_re {d N : ℕ} (hd : 2≤d) (κ : ℤ) (z : ℂ) :
    (affineTurn d N κ z).re=z.re/(d:ℝ)^N := by
  unfold affineTurn
  rw [← ofReal_natCast,← ofReal_pow,div_eq_mul_inv,← ofReal_inv,mul_comm,re_ofReal_mul]
  simp [div_eq_inv_mul]

theorem affineTurn_positive {d N : ℕ} (hd : 2≤d) (κ : ℤ) {z : ℂ} (hz : 0<z.re) :
    0<(affineTurn d N κ z).re := by
  rw [affineTurn_re hd]
  exact div_pos hz (pow_pos (by exact_mod_cast (show 0<d by omega)) _)

theorem Elog_affineTurn {d N : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z : ℂ} (hc : c∈multibrotSet d) (hz : 0<z.re) (κ : ℤ) :
    (criticalIter d c)^[N] (Elog χ c (affineTurn d N κ z))=Elog χ c z := by
  rw [Elog_iterate hd C hc (affineTurn_positive hd κ hz)]
  unfold Elog
  congr 2
  have hD : (d:ℂ)^N≠0 := pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))
  have he : (d:ℂ)^N*affineTurn d N κ z=z+(κ:ℂ)*(2*Real.pi*I) := by
    unfold affineTurn
    field_simp
  rw [he]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨κ,rfl⟩

end GeneralMultibrot.RepellingAccessibility
