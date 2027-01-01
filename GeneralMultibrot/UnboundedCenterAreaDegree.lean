/-
Private GeneralMultibrot research development.
General-degree center arm length-square sum: a d-adic radial interval
is split into d−1 linearly spaced subpieces, each with ratio ≤2.
For each fixed subpiece index the genuine embedded neighborhoods have
the same parity separation as the degree-two proof. The final
Cauchy–Schwarz cost depends on d, not the period or denominator.
-/
module
public import GeneralMultibrot.UnboundedCenterAreaSum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
namespace GeneralMultibrot.UnboundedCenterAreaDegree
open UnboundedCenterAreaSum UnboundedCenterAreaPiece UnboundedFiniteOrbitArea
set_option maxHeartbeats 1800000
local instance : DynamicsDegree := ⟨2,by decide⟩

noncomputable def s₀ : ℝ := Real.log 2/(2*Real.pi)
lemma s₀_pos : 0<s₀ := by
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold s₀;positivity
lemma s₀_le : s₀≤1/8 := by
  unfold s₀
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.log_two_lt_d9,Real.pi_gt_three]
noncomputable def T (d j l : ℕ) : ℝ := s₀/(d:ℝ)^(j+1)*(l+1:ℕ)
noncomputable def mid (d j l : ℕ) : ℝ := s₀/(d:ℝ)^(j+1)*Real.sqrt ((l+1:ℝ)*(l+2))

lemma mid_pos {d : ℕ} (hd : 2≤d) (j l : ℕ) : 0<mid d j l := by
  unfold mid
  have := s₀_pos
  have : 0<d := by omega
  positivity

lemma mid_le {d : ℕ} (hd : 2≤d) (j : ℕ) {l : ℕ} (hl : l<d-1) : mid d j l≤1/8 := by
  have hl' : (l:ℝ)+2≤d := by exact_mod_cast (show l+2≤d by omega)
  have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hp : (d:ℝ)≤(d:ℝ)^(j+1) := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hdR (n:=j)) (by positivity : 0≤(d:ℝ))
  have hm : Real.sqrt ((l+1:ℝ)*(l+2))≤d := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    have h1 : (l:ℝ)+1≤d := by linarith
    simpa [pow_two] using mul_le_mul h1 hl' (by positivity : 0≤(l:ℝ)+2) (by positivity : 0≤(d:ℝ))
  calc mid d j l ≤ s₀/(d:ℝ)^(j+1)*(d:ℝ) := by unfold mid;gcongr;exact div_nonneg s₀_pos.le (by positivity)
    _ ≤ s₀ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hp s₀_pos.le
    _ ≤ 1/8 := s₀_le

lemma T_pos {d : ℕ} (hd : 2≤d) (j l : ℕ) : 0<T d j l := by
  unfold T
  have := s₀_pos
  have : 0<d := by omega
  positivity

lemma dist_mid_degree {d : ℕ} (hd : 2≤d) (j l : ℕ) :
    dist (ii (T d j (l+1))) (ii (mid d j l))≤Real.log 2/2 ∧
    dist (ii (T d j l)) (ii (mid d j l))≤Real.log 2/2 := by
  let r : ℝ := l+1
  have hr : 1≤r := by unfold r;linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hr0 : 0<r := by linarith
  let w := Real.sqrt (r*(r+1))
  have hw : 0<w := by unfold w;positivity
  have hw2 : w^2=r*(r+1) := Real.sq_sqrt (by positivity)
  have hlow : r≤w := by nlinarith
  have hupp : w≤r+1 := by nlinarith
  have hratio₀ : T d j (l+1)/mid d j l=(r+1)/w := by
    unfold T mid r w
    push_cast
    have hdR : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
    have hw' : Real.sqrt (((l:ℝ)+1)*((l:ℝ)+1+1))≠0 := by positivity
    field_simp [hdR,s₀_pos.ne',hw']
    ring_nf
    norm_num
    congr 1
    unfold r
    ring
  have hratio₁ : mid d j l/T d j l=w/r := by
    unfold T mid r w
    push_cast
    have hdR : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
    field_simp [hdR,s₀_pos.ne']
    ring_nf
    norm_num
    congr 1
    unfold r
    ring
  have hlog : ∀ x : ℝ,1≤x→x^2≤2→|Real.log x|≤Real.log 2/2 := by
    intro x hx hsq
    have hx0 : 0<x := by linarith
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    have hh := Real.log_le_log (by positivity : 0<x^2) hsq
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  constructor
  · rw [dist_ii (T_pos hd j _) (mid_pos hd j l),hratio₀]
    apply hlog _ ((one_le_div hw).2 hupp)
    rw [div_pow,hw2,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (by positivity : 0≤r+1)]
  · rw [dist_comm,dist_ii (mid_pos hd j l) (T_pos hd j l),hratio₁]
    apply hlog _ ((one_le_div hr0).2 hlow)
    rw [div_pow,hw2,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hr) hr0.le]

lemma mid_sep {d : ℕ} (hd : 2≤d) (l : ℕ) {i j : ℕ} (hij : i+2≤j) :
    1/2≤dist (ii (mid d i l)) (ii (mid d j l)) := by
  rw [dist_ii (mid_pos hd i l) (mid_pos hd j l)]
  have hratio : mid d i l/mid d j l=(d:ℝ)^(j-i) := by
    have hd0 : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
    have he : (d:ℝ)^(j+1)=(d:ℝ)^(j-i)*(d:ℝ)^(i+1) := by
      rw [←pow_add]
      congr 1
      omega
    unfold mid
    rw [he]
    field_simp [hd0,s₀_pos.ne']
  rw [hratio,Real.log_pow]
  have hlog : Real.log 2≤Real.log (d:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hji : (2:ℝ)≤(j-i:ℕ) := by exact_mod_cast (show 2≤j-i by omega)
  norm_cast at hji
  have hjiR : (2:ℝ)≤((j-i:ℕ):ℝ) := by exact_mod_cast (show 2≤j-i by omega)
  have hh : 0≤((j-i:ℕ):ℝ)*Real.log (d:ℝ) := mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_two_gt_d9])
  rw [abs_of_nonneg hh]
  nlinarith [Real.log_two_gt_d9,mul_nonneg (sub_nonneg.2 hjiR) (sub_nonneg.2 hlog)]

/-- True center arm length-square sum at d-adic times, all d≥2. -/
theorem actual_center_area_sum {d : ℕ} (hd : 2≤d) :
    ∀ (S : Finset ℂ) (n : ℕ),S.card=n→2≤n→∀ (p : ℍ→ℂ),Cov ((S:Set ℂ)ᶜ) p→
      ∀ (B : ℕ→ℂ→ℂ) (M : ℕ→ℍ→ℍ),(∀ i,Hol (up (M i)))→
      (∀ i,∀ z : ℍ,p (M i z)=B i (ee z))→(∀ i,InjOn (B i) (ball 0 1))→
      (∀ i<n,∀ i'<n,i≠i'→Disjoint (B i '' ball 0 1) (B i' '' ball 0 1))→
      ∀ J : ℕ,∑ i∈Finset.range n,∑ j∈Finset.range J,
        dist (M i (ii (s₀/(d:ℝ)^j))) (M i (ii (s₀/(d:ℝ)^(j+1))))^2≤
        ((d-1:ℕ):ℝ)^2*(16*π*pieceConstant)*n := by
  intro S n hS hn p hp B M hM hpM hB hdis J
  let seg := fun i j l=>dist (M i (ii (T d j (l+1)))) (M i (ii (T d j l)))
  have hseg : ∀ l<d-1,∑ i∈Finset.range n,∑ j∈Finset.range J,(seg i j l)^2≤
        (16*π*pieceConstant)*n := by
    intro l hl
    exact area_sum_pieces (a:=fun j=>T d j (l+1)) (b:=fun j=>T d j l) (m:=fun j=>mid d j l)
      (fun j=>mid_pos hd j l) (fun j=>mid_le hd j hl)
      (fun j=>(dist_mid_degree hd j l).1) (fun j=>(dist_mid_degree hd j l).2)
      (fun i j h=>mid_sep hd l h) S n hS hn p hp B M hM hpM hB hdis J
  have hPiece : ∀ i j,dist (M i (ii (s₀/(d:ℝ)^j))) (M i (ii (s₀/(d:ℝ)^(j+1))))^2≤
      ((d-1:ℕ):ℝ)*∑ l∈Finset.range (d-1),(seg i j l)^2 := by
    intro i j
    let f := fun l : ℕ=>M i (ii (T d j l))
    have hh := dist_le_range_sum_dist f (d-1)
    have ht0 : T d j 0=s₀/(d:ℝ)^(j+1) := by simp [T]
    have ht1 : T d j (d-1)=s₀/(d:ℝ)^j := by
      unfold T
      rw [show d-1+1=d by omega,pow_succ]
      have hd0 : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
      field_simp [hd0]
    have hsum : dist (M i (ii (s₀/(d:ℝ)^j))) (M i (ii (s₀/(d:ℝ)^(j+1))))≤
        ∑ l∈Finset.range (d-1),seg i j l := by
      rw [←ht1,←ht0]
      change dist (f (d-1)) (f 0)≤_
      rw [dist_comm]
      simpa [f,seg,dist_comm] using hh
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.range (d-1)) (fun _=>1) (fun l=>seg i j l)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hCS
    exact (pow_le_pow_left₀ dist_nonneg hsum 2).trans hCS
  have hSwap : (∑ i∈Finset.range n,∑ j∈Finset.range J,∑ l∈Finset.range (d-1),(seg i j l)^2)=
      ∑ l∈Finset.range (d-1),∑ i∈Finset.range n,∑ j∈Finset.range J,(seg i j l)^2 := by
    conv_lhs => arg 2;intro i;rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  calc _
      ≤ ∑ i∈Finset.range n,∑ j∈Finset.range J,((d-1:ℕ):ℝ)*∑ l∈Finset.range (d-1),(seg i j l)^2 := by
          exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hPiece i j
    _ = ((d-1:ℕ):ℝ)*∑ l∈Finset.range (d-1),∑ i∈Finset.range n,∑ j∈Finset.range J,(seg i j l)^2 := by
          simp only [←Finset.mul_sum]
          exact congrArg (fun x : ℝ=>((d-1:ℕ):ℝ)*x) hSwap
    _ ≤ ((d-1:ℕ):ℝ)*∑ l∈Finset.range (d-1),(16*π*pieceConstant)*n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl=>hseg l (Finset.mem_range.1 hl)) (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,pow_two];ring

end GeneralMultibrot.UnboundedCenterAreaDegree
