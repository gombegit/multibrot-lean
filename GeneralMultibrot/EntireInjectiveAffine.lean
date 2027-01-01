/- The analytic fact needed for the entire lift of the cyclic
parabolic basin return. It is proved directly by the already
checked Bieberbach second-coefficient inequality. -/
module

public import GeneralMultibrot.KoebeQuarter

noncomputable section
@[expose] public section
open Set Filter Topology Complex Function

namespace GeneralMultibrot.EntireInjectiveAffine

theorem entire_injective_second_derivative_zero {f : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hi : Injective f) (z : ℂ) :
    deriv (deriv f) z=0 := by
  have hb (R : ℝ) (hR : 0<R) :
      R*‖deriv (deriv f) z‖≤4*‖deriv f z‖ := by
    let g : ℂ→ℂ := fun w=>f (z+(R:ℂ)*w)
    have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
    have hA (w : ℂ) : HasDerivAt (fun w : ℂ=>z+(R:ℂ)*w) (R:ℂ) w := by
      simpa using ((hasDerivAt_id' w).const_mul (R:ℂ)).const_add z
    have hg' (w : ℂ) : HasDerivAt g (deriv f (z+(R:ℂ)*w)*(R:ℂ)) w :=
      ((hf _).hasDerivAt.comp w (hA w))
    have hgd : Differentiable ℂ g := fun w=>(hg' w).differentiableAt
    have hgi : Injective g := by
      intro x y h
      have he := hi h
      exact mul_left_cancel₀ hR0 (add_left_cancel he)
    have he : deriv g=fun w=>deriv f (z+(R:ℂ)*w)*(R:ℂ) := funext fun w=>(hg' w).deriv
    have hdd := ((hf.deriv (z+(R:ℂ)*0)).hasDerivAt.comp (0:ℂ) (hA 0)).mul_const (R:ℂ)
    have hg2 : deriv (deriv g) 0=deriv (deriv f) z*(R:ℂ)*(R:ℂ) := by
      rw [he]
      simpa using hdd.deriv
    have hg1 : deriv g 0=deriv f z*(R:ℂ) := by rw [he]; simp
    have hh := KoebeQuarter.second_coeff hgd.differentiableOn hgi.injOn
    rw [hg2,hg1,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le] at hh
    nlinarith [mul_pos hR hR,show 0≤‖deriv (deriv f) z‖ from norm_nonneg _]
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  let R := 4*‖deriv f z‖/‖deriv (deriv f) z‖+1
  have hR : 0<R := by dsimp [R]; positivity
  have h := hb R hR
  have he : R*‖deriv (deriv f) z‖=4*‖deriv f z‖+‖deriv (deriv f) z‖ := by
    dsimp [R]; field_simp
  rw [he] at h
  linarith

theorem entire_injective_affine {f : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hi : Injective f) :
    ∀ z,f z=deriv f 0*z+f 0 := by
  have hd := is_const_of_deriv_eq_zero hf.deriv (entire_injective_second_derivative_zero hf hi)
  let g : ℂ→ℂ := fun z=>f z-deriv f 0*z
  have hg (z : ℂ) : HasDerivAt g 0 z := by
    have h := (hf z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv f 0))
    change HasDerivAt g (deriv f z-deriv f 0*1) z at h
    rwa [hd z 0,mul_one,sub_self] at h
  have hconst := is_const_of_deriv_eq_zero (fun z=>(hg z).differentiableAt) (fun z=>(hg z).deriv)
  intro z
  have he := hconst z 0
  dsimp [g] at he
  linear_combination he

/-- Entire m-th root of a rigid translation, commuting with unit
translation, is the corresponding rigid fractional translation. -/
theorem entire_root_of_translation {K : ℂ→ℂ} (hK : Differentiable ℂ K)
    {m : ℕ} (hm : 0<m) (h1 : ∀ z,K (z+1)=K z+1)
    (hIter : ∀ z,K^[m] z=z+1) :
    ∀ z,K z=z+(m:ℂ)⁻¹ := by
  have hi : Injective K := by
    intro z w he
    have hh := congrArg (K^[m-1]) he
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,show (m-1).succ=m by omega,hIter,hIter] at hh
    exact add_right_cancel hh
  have h := entire_injective_affine hK hi
  have hder : deriv K 0=1 := by
    have he := h1 0
    rw [zero_add,h 1,mul_one] at he
    linear_combination he
  have hAdd (z : ℂ) : K z=z+K 0 := by rw [h z,hder,one_mul]
  have hI (n : ℕ) (z : ℂ) : K^[n] z=z+(n:ℂ)*K 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',hAdd,ih]; push_cast; ring
  have he := (hI m 0).symm.trans (hIter 0)
  rw [zero_add,zero_add] at he
  have hK0 : K 0=(m:ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rwa [mul_comm]
  intro z
  rw [hAdd,hK0]

end GeneralMultibrot.EntireInjectiveAffine
