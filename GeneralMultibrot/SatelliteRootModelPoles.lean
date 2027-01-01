/- Exact polynomial denominator and its real poles for the degree-d root return.
No actual basin conjugacy is assumed or inferred from algebra alone. -/
module
public import GeneralMultibrot.SatelliteTwoCoordsRoot
public import Mathlib.Algebra.Polynomial.Splits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial
open scoped Real
namespace GeneralMultibrot.SatelliteTwoCoords

noncomputable def modelDen (d:ℕ) : ℂ[X] :=
  (X+C I)^d-(X+C (-I))^d
noncomputable def modelNum (d:ℕ) : ℂ[X] :=
  (X+C I)^d+(X+C (-I))^d

@[simp] lemma modelDen_eval (d:ℕ)(z:ℂ) :
    (modelDen d).eval z=(z+I)^d-(z-I)^d := by simp [modelDen,sub_eq_add_neg]
@[simp] lemma modelNum_eval (d:ℕ)(z:ℂ) :
    (modelNum d).eval z=(z+I)^d+(z-I)^d := by simp [modelNum,sub_eq_add_neg]

lemma modelDen_coeff_top {d:ℕ}(hd:0<d) :
    (modelDen d).coeff (d-1)=2*(d:ℂ)*I := by
  have hsub : d-(d-1)=1 := by omega
  have hchoose : d.choose (d-1)=d := by
    rw [Nat.choose_symm (show 1≤d by omega),Nat.choose_one_right]
  rw [modelDen,coeff_sub,coeff_X_add_C_pow,coeff_X_add_C_pow,hsub,hchoose]
  simp
  ring

lemma modelDen_degree {d:ℕ}(hd:0<d) : (modelDen d).natDegree=d-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hdk : d≤k := by omega
    obtain rfl|h := hdk.eq_or_lt
    · rw [modelDen,coeff_sub,coeff_X_add_C_pow,coeff_X_add_C_pow]; simp
    · rw [modelDen,coeff_sub,coeff_X_add_C_pow,coeff_X_add_C_pow]; simp [Nat.choose_eq_zero_of_lt h]
  · rw [modelDen_coeff_top hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hd.ne')) I_ne_zero

lemma modelDen_ne_zero {d:ℕ}(hd:0<d) : modelDen d≠0 := by
  intro h
  have := modelDen_coeff_top hd
  rw [h,coeff_zero] at this
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) (by exact_mod_cast hd.ne')) I_ne_zero this.symm

lemma modelDen_root_real {d:ℕ}(hd:0<d){b:ℂ}(hb:(modelDen d).eval b=0) : b.im=0 := by
  rw [modelDen_eval,sub_eq_zero] at hb
  have hn : ‖b+I‖=‖b-I‖ := by
    have h := congrArg norm hb
    rw [norm_pow,norm_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd.ne').1 h
  have hsq : normSq (b+I)=normSq (b-I) := by
    simp only [normSq_eq_norm_sq,hn]
  simp only [normSq_apply,add_re,I_re,add_zero,add_im,I_im,sub_re,sub_zero,sub_im] at hsq
  nlinarith

lemma modelDen_ne_on_Hp {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈Hp) : (modelDen d).eval z≠0 := by
  intro h
  exact (ne_of_gt hz) (modelDen_root_real hd h)

lemma modelDen_roots_real {d:ℕ}(hd:0<d){b:ℂ}(hb:b∈(modelDen d).roots) : b.im=0 :=
  modelDen_root_real hd (Polynomial.isRoot_of_mem_roots hb)

lemma modelDen_roots_card {d:ℕ}(hd:0<d) : (modelDen d).roots.card=d-1 := by
  rw [← (IsAlgClosed.splits (modelDen d)).natDegree_eq_card_roots,modelDen_degree hd]

/-- Algebraic logarithmic-derivative identity. -/
lemma modelDen_derivative_identity {d:ℕ}(hd:0<d)(z:ℂ) :
    (z^2+1)*(modelDen d).derivative.eval z =
      (d:ℂ)*z*(modelDen d).eval z-(d:ℂ)*I*(modelNum d).eval z := by
  have hde : (modelDen d).derivative.eval z =
      (d:ℂ)*((z+I)^(d-1)-(z-I)^(d-1)) := by
    simp [modelDen,Polynomial.derivative_pow,sub_eq_add_neg]
    ring
  rw [hde,modelDen_eval,modelNum_eval]
  have hd' : d=(d-1)+1 := by omega
  conv_rhs => rw [show (z+I)^d=(z+I)^(d-1)*(z+I) by rw [←pow_succ,←hd'],show (z-I)^d=(z-I)^(d-1)*(z-I) by rw [←pow_succ,←hd']]
  linear_combination ((d:ℂ)*(z+I)^(d-1)-(d:ℂ)*(z-I)^(d-1))*I_sq

end GeneralMultibrot.SatelliteTwoCoords
