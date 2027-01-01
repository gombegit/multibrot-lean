/-
Private GeneralMultibrot research development.
The degree-sensitive large-isolation limiting contradiction in the
near-one multiplier noncriticality argument: no polynomial, or
polynomial plus nonzero simple pole, quadratic differential can be
invariant under a genuinely nonlinear scaled power return model.
-/
module
public import GeneralMultibrot.UnboundedReturnModel
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
open Set Function Polynomial Complex
namespace GeneralMultibrot.UnboundedNearNeutralAlgebra

/-- Pullback invariance of a holomorphic polynomial quadratic
differential under a polynomial of degree at least two is
impossible unless the differential is zero. The equality need
only hold off the finite preimages of zero. -/
theorem polynomial_pullback_not_invariant {G L : Polynomial ℂ} (hG : 2≤G.natDegree) (hL : L≠0)
    (hInv : ∀ z : ℂ,z≠0→G.eval z≠0→L.eval (G.eval z)*(G.derivative.eval z)^2=L.eval z) : False := by
  have hG0 : G≠0 := by intro h;rw [h,natDegree_zero] at hG;omega
  let S := {z : ℂ|z≠0 ∧ G.eval z≠0}
  have hFin : (({0}:Set ℂ)∪{z : ℂ|G.eval z=0}).Finite :=
    (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot hG0)
  have hS : S.Infinite := by
    have he : S=(({0}:Set ℂ)∪{z : ℂ|G.eval z=0})ᶜ := by ext z;simp [S]
    rw [he]
    exact hFin.infinite_compl
  let H := L.comp G * G.derivative^2-L
  have hH : H=0 := by
    by_contra h
    exact hS ((Polynomial.finite_setOfPred_isRoot h).subset (by
      intro z hz
      change H.eval z=0
      simp only [H,eval_sub,eval_mul,eval_comp,eval_pow,sub_eq_zero]
      exact hInv z hz.1 hz.2))
  have he : L.comp G*G.derivative^2=L := sub_eq_zero.1 hH
  have hComp : L.comp G≠0 := by
    intro h
    rcases comp_eq_zero_iff.1 h with hz | ⟨_,hGconst⟩
    · exact hL hz
    · rw [hGconst,natDegree_C] at hG
      omega
  have hDer : G.derivative≠0 := by
    intro h;have hd := G.natDegree_derivative
    rw [h,natDegree_zero] at hd
    omega
  have hDeg := congrArg natDegree he
  rw [natDegree_mul hComp (pow_ne_zero _ hDer),natDegree_comp,natDegree_pow,natDegree_derivative] at hDeg
  have hLe : L.natDegree≤L.natDegree*G.natDegree := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A genuine simple pole at zero cannot be invariant if another
nonzero point maps simply to zero. This works for any polynomial
regular part, so no affine restriction is needed. -/
theorem simple_pole_pullback_not_invariant {G L : Polynomial ℂ} (hG : G≠0)
    {c b : ℂ} (hc : c≠0) (hb : b≠0) (hGb : G.eval b=0) (hGd : G.derivative.eval b≠0)
    (hInv : ∀ z : ℂ,z≠0→G.eval z≠0→
      (L.eval (G.eval z)+c/G.eval z)*(G.derivative.eval z)^2=L.eval z+c/z) : False := by
  let S := {z : ℂ|z≠0 ∧ G.eval z≠0}
  have hFin : (({0}:Set ℂ)∪{z : ℂ|G.eval z=0}).Finite :=
    (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot hG)
  have hS : S.Infinite := by
    have he : S=(({0}:Set ℂ)∪{z : ℂ|G.eval z=0})ᶜ := by ext z;simp [S]
    rw [he]
    exact hFin.infinite_compl
  let P := X*L+C c
  let H := P.comp G*G.derivative^2*X-P*G
  have hH : H=0 := by
    by_contra h
    exact hS ((Polynomial.finite_setOfPred_isRoot h).subset (by
      intro z hz
      have hh := hInv z hz.1 hz.2
      change H.eval z=0
      simp only [H,P,eval_sub,eval_mul,eval_comp,eval_pow,eval_X,eval_add,eval_C]
      field_simp [hz.1,hz.2] at hh
      linear_combination hh))
  have hAt := congrArg (Polynomial.eval b) hH
  simp [H,P,hGb] at hAt
  rcases hAt with (h | h) | h
  · exact hc h
  · exact hGd h
  · exact hb h

/-- Actual general-degree affine-scaled power limit. -/
def scaledPowerModel (d : ℕ) (a u v : ℂ) : Polynomial ℂ :=
  C a*((C v*X+C u)^d-C (u^d))

theorem scaledPowerModel_degree {d : ℕ} (hd : 2≤d) {a u v : ℂ} (ha : a≠0) (hv : v≠0) :
    (scaledPowerModel d a u v).natDegree=d := by
  unfold scaledPowerModel
  have h1 : (C v*X+C u).natDegree=1 := by rw [natDegree_add_C,natDegree_C_mul_X _ hv]
  rw [natDegree_C_mul ha,natDegree_sub_eq_left_of_natDegree_lt]
  · rw [natDegree_pow,h1,mul_one]
  · rw [natDegree_C,natDegree_pow,h1,mul_one]
    omega

/-- Every normalized degree-d power return has a nonzero simple
preimage of zero, corresponding to a nontrivial d-th root of unity. -/
theorem scaledPowerModel_simple_nonzero_root {d : ℕ} (hd : 2≤d) {a u v : ℂ}
    (ha : a≠0) (hu : u≠0) (hv : v≠0) :
    ∃ b : ℂ,b≠0 ∧ (scaledPowerModel d a u v).eval b=0 ∧
      (scaledPowerModel d a u v).derivative.eval b≠0 := by
  let ω := Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d (by omega)
  have hω0 : ω≠0 := hω.ne_zero (by omega)
  have hω1 : ω≠1 := by
    intro he
    have hh := (hω.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<d)) (Nat.le_of_dvd (by norm_num) hh)
  let b := u*(ω-1)/v
  have hb : b≠0 := div_ne_zero (mul_ne_zero hu (sub_ne_zero.2 hω1)) hv
  have hval : v*b+u=u*ω := by unfold b;field_simp;ring
  have hGb : (scaledPowerModel d a u v).eval b=0 := by
    simp only [scaledPowerModel,eval_mul,eval_C,eval_sub,eval_pow,eval_add,eval_X]
    rw [hval,mul_pow,hω.pow_eq_one,mul_one,sub_self,mul_zero]
  refine ⟨b,hb,hGb,?_⟩
  have hder : (scaledPowerModel d a u v).derivative.eval b=
      a*((d:ℂ)*(u*ω)^(d-1)*v) := by
    simp [scaledPowerModel,Polynomial.derivative_pow,hval,mul_assoc]
  rw [hder]
  exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ (mul_ne_zero hu hω0))) hv)

/-- Degree-general large-isolation limit contradiction. If the
normalized limiting Levin differential is a nonzero polynomial
or a polynomial plus a genuine simple pole at zero, its alleged
pullback invariance under the actual scaled degree-d power limit
is impossible. Analytic extraction of this limit is deliberately
not assumed to have been formalized here. -/
theorem scaledPowerModel_pullback_obstruction {d : ℕ} (hd : 2≤d) {a u v c : ℂ}
    (ha : a≠0) (hu : u≠0) (hv : v≠0) (L : Polynomial ℂ)
    (hne : L≠0 ∨ c≠0) :
    ¬(∀ z : ℂ,z≠0→(scaledPowerModel d a u v).eval z≠0→
      (L.eval ((scaledPowerModel d a u v).eval z)+c/(scaledPowerModel d a u v).eval z)*
        ((scaledPowerModel d a u v).derivative.eval z)^2=L.eval z+c/z) := by
  intro h
  let G := scaledPowerModel d a u v
  have hG : 2≤G.natDegree := by unfold G;rw [scaledPowerModel_degree hd ha hv]; exact hd
  have hG0 : G≠0 := by intro he;rw [he,natDegree_zero] at hG;omega
  by_cases hc : c=0
  · have hL : L≠0 := hne.resolve_right (by simp [hc])
    refine polynomial_pullback_not_invariant hG hL ?_
    intro z hz hGz
    simpa [hc] using h z hz hGz
  · obtain ⟨b,hb,hGb,hGd⟩ := scaledPowerModel_simple_nonzero_root hd ha hu hv
    exact simple_pole_pullback_not_invariant hG0 hc hb hGb hGd h

end GeneralMultibrot.UnboundedNearNeutralAlgebra
