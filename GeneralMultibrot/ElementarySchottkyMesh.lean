/- The degree-independent omitted mesh used in the elementary Bloch
proof of Schottky's theorem (cf. M. Stoll, Introductory Complex Analysis,
§16). The deliberately coarse radius is sufficient. -/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open Set Metric Complex
namespace GeneralMultibrot.ElementarySchottkyMesh
set_option maxHeartbeats 1000000

def meshFunction (z : ℂ) : ℂ := (exp z+exp (-z))^2/4

/-- A mesh with bounded covering radius and integral values of cosh². -/
theorem exists_integral_mesh_near (z : ℂ) :
    ∃ w∈ball z 16,∃ m : ℕ,meshFunction w=m := by
  let x := |z.re|
  let R := Real.exp x
  have hR : 1≤R := Real.one_le_exp_iff.2 (abs_nonneg _)
  have hR0 : 0<R := Real.exp_pos _
  let m : ℕ := ⌊R^2⌋₊+1
  have hm1 : 1≤m := by dsimp [m];omega
  have hm1R : (1:ℝ)≤m := by exact_mod_cast hm1
  have hmlo : R^2<(m:ℝ) := by
    dsimp [m];push_cast;exact Nat.lt_floor_add_one _
  have hmhi : (m:ℝ)≤R^2+1 := by
    dsimp [m];push_cast;gcongr;exact Nat.floor_le (sq_nonneg R)
  let a := Real.sqrt m
  let b := Real.sqrt ((m:ℝ)-1)
  have ha0 : 0≤a := Real.sqrt_nonneg _
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b^2=(m:ℝ)-1 := Real.sq_sqrt (sub_nonneg.2 hm1R)
  have haR : R≤a := by nlinarith [sq_nonneg (a-R)]
  have ha2R : a≤2*R := by nlinarith [sq_nonneg (a-2*R),sq_nonneg (R-1)]
  have hbR : b≤R := by nlinarith [sq_nonneg (b-R)]
  have hsum : 0<a+b := by linarith
  let L := Real.log (a+b)
  have hLlo : x≤L := by
    apply Real.exp_le_exp.1
    rw [Real.exp_log hsum]
    change R≤a+b
    linarith
  have hLhi : L≤x+Real.log 3 := by
    apply Real.exp_le_exp.1
    rw [Real.exp_log hsum,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)]
    change a+b≤R*3
    linarith
  have hlog3 : Real.log 3<2 := by
    apply Real.exp_lt_exp.1
    rw [Real.exp_log (by norm_num : (0:ℝ)<3)]
    exact lt_of_le_of_lt (by norm_num : (3:ℝ)≤2+1) (Real.add_one_lt_exp (x:=2) (by norm_num))
  let u : ℝ := if 0≤z.re then L else -L
  have hu : |u-z.re|<2 := by
    by_cases h : 0≤z.re
    · dsimp [u,x] at *
      rw [if_pos h,abs_of_nonneg (by rw [abs_of_nonneg h] at hLlo;linarith)]
      rw [abs_of_nonneg h] at hLhi;linarith
    · have hn : z.re≤0 := le_of_not_ge h
      dsimp [u,x] at *
      rw [if_neg h,abs_of_nonpos (by rw [abs_of_nonpos hn] at hLlo;linarith)]
      rw [abs_of_nonpos hn] at hLhi;linarith
  let k : ℤ := ⌊z.im/(2*Real.pi)⌋
  have hklo : (k:ℝ)≤z.im/(2*Real.pi) := Int.floor_le _
  have hkhi : z.im/(2*Real.pi)<(k:ℝ)+1 := Int.lt_floor_add_one _
  have h2π : 0<2*Real.pi := Real.two_pi_pos
  have hklo' := (le_div_iff₀ h2π).1 hklo
  have hkhi' := (div_lt_iff₀ h2π).1 hkhi
  let w : ℂ := (u:ℂ)+(k:ℂ)*(2*↑Real.pi*I)
  have hwre : w.re=u := by dsimp [w];simp
  have hwim : w.im=(k:ℝ)*(2*Real.pi) := by dsimp [w];simp
  have hw : w∈ball z 16 := by
    apply mem_ball_iff_norm.2
    apply (norm_le_abs_re_add_abs_im _).trans_lt
    rw [sub_re,sub_im,hwre,hwim,abs_of_nonpos (sub_nonpos.2 hklo')]
    nlinarith [Real.pi_lt_four,hu,hkhi']
  have hperiod : exp ((k:ℂ)*(2*↑Real.pi*I))=1 := exp_eq_one_iff.2 ⟨k,rfl⟩
  have hwE : exp w=exp (u:ℂ) := by rw [show w=(u:ℂ)+(k:ℂ)*(2*↑Real.pi*I) from rfl,exp_add,hperiod,mul_one]
  have hLexp : exp (L:ℂ)=((a+b:ℝ):ℂ) := by
    rw [← ofReal_exp,Real.exp_log hsum]
  have hProd : (a+b)*(a-b)=1 := by nlinarith
  have hLinv : exp (-(L:ℂ))=((a-b:ℝ):ℂ) := by
    rw [exp_neg,hLexp]
    have he : ((a+b:ℝ):ℂ)*((a-b:ℝ):ℂ)=1 := by exact_mod_cast hProd
    exact inv_eq_of_mul_eq_one_left (by rw [mul_comm];exact he)
  have hSum : exp w+exp (-w)=(2*a:ℝ) := by
    rw [hwE,exp_neg,hwE]
    by_cases h : 0≤z.re
    · dsimp [u]
      rw [if_pos h,hLexp,← hLexp,← exp_neg,hLinv,hLexp]
      push_cast;ring
    · dsimp [u]
      rw [if_neg h,ofReal_neg,hLinv,← hLinv,← exp_neg,neg_neg,hLinv,hLexp]
      push_cast;ring
  refine ⟨w,hw,m,?_⟩
  rw [meshFunction,hSum]
  have ha2C : (a:ℂ)^2=(m:ℂ) := by exact_mod_cast ha2
  push_cast
  linear_combination ha2C
end GeneralMultibrot.ElementarySchottkyMesh
