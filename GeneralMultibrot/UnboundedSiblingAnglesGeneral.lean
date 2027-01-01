/-
Private degree-d adaptation of Kurik MLC/SiblingAngles.lean (Apache-2.0,
source pin 1927e00ddc59c199d6968d699b3ab8f20c5e8296).
Integer lifts allow the characteristic interval to cross angle zero.
The predecessor gap uses the actual nonzero residue modulo d, rather
than implicitly substituting the binary value 1/2.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.DivMod
@[expose] public section
noncomputable section
open scoped Real
open Set Function
namespace GeneralMultibrot.UnboundedSiblingAnglesGeneral
set_option maxHeartbeats 1400000

def theta (d n : ℕ) (A : ℤ) : ℝ := A/((d:ℝ)^n-1)
def gam (d n : ℕ) (A B : ℤ) (q j : ℕ) : ℝ :=
  theta d n A+(d:ℝ)^(n*(q-j))*((B:ℝ)-A)/((d:ℝ)^(n*q)-1)

lemma den_pos {d n q : ℕ} (hd : 2≤d) (hn : 0<n) (hq : 0<q) : 0<(d:ℝ)^(n*q)-1 := by
  exact sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (Nat.mul_ne_zero hn.ne' hq.ne'))

lemma gam_succ {d n : ℕ} (hd : 2≤d) (hn : 0<n) (A B : ℤ) {q j : ℕ} (hj : j<q) :
    gam d n A B q (j+1)=(A+gam d n A B q j)/(d:ℝ)^n := by
  have h1 : (d:ℝ)^n-1≠0 := by simpa using (den_pos hd hn (show 0<(1:ℕ) by norm_num)).ne'
  have h2 := (den_pos hd hn (show 0<q by omega)).ne'
  have hD : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have he : (d:ℝ)^(n*(q-j))=(d:ℝ)^(n*(q-(j+1)))*(d:ℝ)^n := by
    rw [←pow_add];congr 1
    rw [show q-j=q-(j+1)+1 by omega];ring
  unfold gam theta
  rw [he]
  field_simp [hD,h1,h2] <;> ring

lemma pow_sub_one_dvd {d n : ℕ} (q : ℕ) : ((d:ℤ)^n-1)∣(d:ℤ)^(n*q)-1 := by
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow ((d:ℤ)^n) 1 q

lemma gam_double {d n : ℕ} (hd : 2≤d) (hn : 0<n) (A B : ℤ) (q j : ℕ) :
    ∃ m : ℤ,(d:ℝ)^(n*(q-j))*gam d n A B q q=gam d n A B q j+m := by
  have h1 : (d:ℝ)^n-1≠0 := by simpa using (den_pos hd hn (show 0<(1:ℕ) by norm_num)).ne'
  obtain ⟨m,hm⟩ := pow_sub_one_dvd (d:=d) (n:=n) (q-j)
  have hmR : (d:ℝ)^(n*(q-j))-1=((d:ℝ)^n-1)*(m:ℝ) := by exact_mod_cast hm
  refine ⟨A*m,?_⟩
  have hθ : (d:ℝ)^(n*(q-j))*theta d n A=theta d n A+(A:ℝ)*m := by
    unfold theta
    field_simp [h1]
    linear_combination (A:ℝ)*hmR
  unfold gam
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul,mul_add,hθ,mul_div_assoc']
  push_cast
  ring

/-- Exact predecessor relation for each later sibling phase. -/
lemma gam_predecessor {d n : ℕ} (hd : 2≤d) (hn : 0<n) (A B : ℤ)
    {q j : ℕ} (hj : j<q) :
    ∃ m : ℤ,(d:ℝ)^(n*(q-j)-1)*gam d n A B q q=
      (d:ℝ)^(n-1)*theta d n A+(gam d n A B q j-theta d n A)/(d:ℝ)+m := by
  have hD : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have h1 : (d:ℝ)^n-1≠0 := by simpa using (den_pos hd hn (show 0<(1:ℕ) by norm_num)).ne'
  obtain ⟨m,hm⟩ := gam_double hd hn A B q (j+1)
  have he : (d:ℝ)^(n*(q-j)-1)=(d:ℝ)^(n*(q-(j+1)))*(d:ℝ)^(n-1) := by
    rw [←pow_add];congr 1
    rw [show q-j=q-(j+1)+1 by omega,mul_add,mul_one,Nat.add_sub_assoc hn]
  have hpow : (d:ℝ)^n=(d:ℝ)*(d:ℝ)^(n-1) := by rw [←pow_succ'];congr 1;omega
  have hθ : (d:ℝ)^(n-1)*theta d n A=((A:ℝ)+theta d n A)/(d:ℝ) := by
    unfold theta
    field_simp [hD,h1]
    rw [hpow]
    ring
  refine ⟨(d:ℤ)^(n-1)*m,?_⟩
  rw [he,mul_right_comm,hm,gam_succ hd hn A B hj,add_mul,div_mul_eq_mul_div,hpow]
  have hPowNe : (d:ℝ)^(n-1)≠0 := pow_ne_zero _ hD
  have he' : ((A:ℝ)+gam d n A B q j)*(d:ℝ)^(n-1)/((d:ℝ)*(d:ℝ)^(n-1))=((A:ℝ)+gam d n A B q j)/(d:ℝ) := by field_simp
  rw [he',hθ]
  push_cast
  ring

/-- The first predecessor phase includes the actual nonbinary residue
r=(B−A) mod d. For d=2 this is precisely the old +1/2 term. -/
lemma gam_predecessor_zero {d n q : ℕ} (hd : 2≤d) (hn : 0<n) (hq : 0<q)
    (A B : ℤ) (r : ℤ) (hres : (d:ℤ)∣B-A-r) :
    ∃ m : ℤ,(d:ℝ)^(n*q-1)*gam d n A B q q=
      (d:ℝ)^(n-1)*theta d n A+r/(d:ℝ)+(gam d n A B q q-theta d n A)/(d:ℝ)+m := by
  have h1 : (d:ℝ)^n-1≠0 := by simpa using (den_pos hd hn (show 0<(1:ℕ) by norm_num)).ne'
  have hqD := (den_pos hd hn hq).ne'
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hnq : 0<n*q := Nat.mul_pos hn hq
  have hPow : (d:ℝ)^(n*q)=(d:ℝ)*(d:ℝ)^(n*q-1) := by rw [←pow_succ'];congr 1;omega
  obtain ⟨m₁,hm₁⟩ := pow_sub_one_dvd (d:=d) (n:=n) (q-1)
  have hm₁R : (d:ℝ)^(n*(q-1))-1=((d:ℝ)^n-1)*(m₁:ℝ) := by exact_mod_cast hm₁
  have hPow' : (d:ℝ)^(n*q-1)=(d:ℝ)^(n*(q-1))*(d:ℝ)^(n-1) := by
    rw [←pow_add];congr 1
    symm
    calc n*(q-1)+(n-1) = n*(q-1)+n-1 := by omega
      _ = n*q-1 := by
        have he : n*(q-1)+n=n*q := calc
          _ = n*(q-1+1) := by ring
          _ = _ := by rw [show q-1+1=q by omega]
        rw [he]
  have hθ : (d:ℝ)^(n*q-1)*theta d n A=(d:ℝ)^(n-1)*theta d n A+(A:ℝ)*(d:ℝ)^(n-1)*m₁ := by
    have he : (d:ℝ)^(n*(q-1))*theta d n A=theta d n A+(A:ℝ)*m₁ := by
      unfold theta
      field_simp [h1]
      linear_combination (A:ℝ)*hm₁R
    rw [hPow',mul_right_comm,he]
    ring
  have hDiff : (d:ℝ)^(n*q-1)*((B:ℝ)-A)/((d:ℝ)^(n*q)-1)=((B:ℝ)-A)/(d:ℝ)+((B:ℝ)-A)/((d:ℝ)^(n*q)-1)/(d:ℝ) := by
    rw [←add_div,eq_div_iff hd0,div_mul_eq_mul_div]
    have hN : (d:ℝ)^(n*q-1)*((B:ℝ)-A)*d = ((B:ℝ)-A)*((d:ℝ)^(n*q)-1)+((B:ℝ)-A) := by
      rw [hPow]
      ring
    rw [hN,add_div,mul_div_cancel_right₀ _ hqD]
  obtain ⟨u,hu⟩ := hres
  have huR : (B:ℝ)-A-r=(d:ℝ)*u := by exact_mod_cast hu
  have huD : ((B:ℝ)-A)/(d:ℝ)=r/(d:ℝ)+u := by
    field_simp [hd0]
    linear_combination huR
  refine ⟨A*(d:ℤ)^(n-1)*m₁+u,?_⟩
  unfold gam
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul,mul_add,hθ,←mul_div_assoc,hDiff,huD]
  push_cast
  ring

/-- The strictly shortest complementary characteristic arc implies that
its integer numerator gap is not divisible by the degree. It does not
in general imply residue one when d>2. -/
lemma characteristic_residue_nonzero {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {A B : ℤ} (hAB : A<B)
    (hshort : ∀ m : ℤ, (d:ℝ)^(n-1)*theta d n B-(d:ℝ)^(n-1)*theta d n A≠m→
      theta d n B-theta d n A≤|(d:ℝ)^(n-1)*theta d n B-(d:ℝ)^(n-1)*theta d n A-m|) :
    ¬ (d:ℤ)∣B-A := by
  have h1 : 0<(d:ℝ)^n-1 := by simpa using den_pos hd hn (show 0<(1:ℕ) by norm_num)
  have hD : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have width : 0<theta d n B-theta d n A := by unfold theta;rw [←sub_div];exact div_pos (sub_pos.2 (by exact_mod_cast hAB)) h1
  intro h
  obtain ⟨m,hm⟩ := h
  have hmR : (B:ℝ)-A=(d:ℝ)*m := by exact_mod_cast hm
  have hPow : (d:ℝ)^n=(d:ℝ)*(d:ℝ)^(n-1) := by rw [←pow_succ'];congr 1;omega
  have hθ : ∀ A : ℤ,(d:ℝ)^(n-1)*theta d n A=((A:ℝ)+theta d n A)/(d:ℝ) := by
    intro A;unfold theta;field_simp [hD.ne',h1.ne'];rw [hPow];ring
  have hKey : (d:ℝ)^(n-1)*theta d n B-(d:ℝ)^(n-1)*theta d n A=m+(theta d n B-theta d n A)/(d:ℝ) := by
    rw [hθ,hθ];field_simp [hD.ne']
    linear_combination hmR
  have hShort := hshort m (by rw [hKey];intro he;have hh:=div_pos width hD;linarith)
  rw [hKey,add_sub_cancel_left,abs_of_pos (div_pos width hD)] at hShort
  have hd1 : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  exact (not_le_of_gt (div_lt_self width hd1)) hShort

/-- General d positive angle bounds, with explicit lift width. -/
theorem gam_bounds {d n q j : ℕ} (hd : 2≤d) (hn : 0<n) {A B : ℤ}
    (hAB : A<B) (hWidth : (B:ℝ)-A<(d:ℝ)^n-1) (hq2 : 2≤q)
    (hj1 : 1≤j) (hj : j≤q) :
    0<gam d n A B q j-theta d n A∧
    gam d n A B q j-theta d n A<1/(d:ℝ)^(n*(j-1))∧
    gam d n A B q j<theta d n B := by
  have hd1 : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have hd0 := zero_lt_one.trans hd1
  have hq := den_pos hd hn (show 0<q by omega)
  have h0 : 0<(d:ℝ)^n-1 := by simpa using den_pos hd hn (show 0<(1:ℕ) by norm_num)
  have hBA : 0<(B:ℝ)-A:=sub_pos.2 (by exact_mod_cast hAB)
  have e3 : (d:ℝ)^(n*q)=(d:ℝ)^(n*(j-1))*((d:ℝ)^(n*(q-j))*(d:ℝ)^n) := by
    rw [←pow_add,←pow_add];congr 1
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [Nat.add_sub_cancel_left];ring
  have p1 : (1:ℝ)≤(d:ℝ)^(n*(j-1)) := one_le_pow₀ hd1.le
  have p2 : (1:ℝ)≤(d:ℝ)^(n*(q-j)) := one_le_pow₀ hd1.le
  have key : (d:ℝ)^(n*(q-j))*((d:ℝ)^n-1)*(d:ℝ)^(n*(j-1))≤(d:ℝ)^(n*q)-1 := by
    rw [e3]; nlinarith [mul_le_mul p1 p2 zero_le_one (by linarith)]
  unfold gam
  refine ⟨by rw [add_sub_cancel_left]; positivity, ?_, ?_⟩
  · rw [add_sub_cancel_left,div_lt_div_iff₀ hq (by positivity),one_mul]
    refine lt_of_lt_of_le ?_ key
    gcongr
  · have h : (d:ℝ)^(n*(q-j))*((B:ℝ)-A)/((d:ℝ)^(n*q)-1)<((B:ℝ)-A)/((d:ℝ)^n-1) := by
      rw [div_lt_div_iff₀ hq h0]
      have h5 : (d:ℝ)^(n*(q-j))*((d:ℝ)^n-1)<(d:ℝ)^(n*q)-1 := by
        rw [e3]
        rcases Nat.lt_or_ge j 2 with hj2|hj2
        · have : (1:ℝ)<(d:ℝ)^(n*(q-j)):=one_lt_pow₀ hd1 (Nat.mul_ne_zero hn.ne' (by omega))
          nlinarith [mul_le_mul_of_nonneg_right p1 (by positivity : (0:ℝ)≤(d:ℝ)^(n*(q-j))*(d:ℝ)^n)]
        · have h6 : (1:ℝ)<(d:ℝ)^(n*(j-1)):=one_lt_pow₀ hd1 (Nat.mul_ne_zero hn.ne' (by omega))
          have h7 : (1:ℝ)<(d:ℝ)^n := one_lt_pow₀ hd1 hn.ne'
          nlinarith [mul_lt_mul_of_pos_right h6 (show (0:ℝ)<(d:ℝ)^(n*(q-j))*(d:ℝ)^n by positivity)]
      calc _ = ((d:ℝ)^(n*(q-j))*((d:ℝ)^n-1))*((B:ℝ)-A) := by ring
        _ < ((d:ℝ)^(n*q)-1)*((B:ℝ)-A) := by gcongr
        _ = _ := by ring
    unfold theta
    have hh : (B:ℝ)/((d:ℝ)^n-1)=(A:ℝ)/((d:ℝ)^n-1)+((B:ℝ)-A)/((d:ℝ)^n-1) := by rw [←add_div];ring_nf
    rw [hh];linarith

/-- The normalized first-pullback residue is in the nonzero branch range. -/
lemma nonzero_residue_range {d : ℕ} (hd : 2≤d) {A B:ℤ} (h : ¬(d:ℤ)∣B-A) :
    0<(B-A)%(d:ℤ)∧(B-A)%(d:ℤ)<d∧(d:ℤ)∣B-A-(B-A)%(d:ℤ) := by
  have hd' : (0:ℤ)<d := by exact_mod_cast (show 0<d by omega)
  have hnon := Int.emod_nonneg (B-A) hd'.ne'
  have hlt := Int.emod_lt_of_pos (B-A) hd'
  have hp : (B-A)%(d:ℤ)≠0 := fun he=>h (Int.dvd_of_emod_eq_zero he)
  refine ⟨lt_of_le_of_ne hnon hp.symm,hlt,?_⟩
  refine ⟨(B-A)/(d:ℤ),?_⟩
  have hh:=Int.emod_add_mul_ediv (B-A) (d:ℤ)
  omega

end GeneralMultibrot.UnboundedSiblingAnglesGeneral
