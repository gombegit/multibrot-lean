/- Exact fixed mark of the actual normalized real Blaschke return.
The internal fixed boundary mark opposite the critical point has
derivative tending to one as the attracting multiplier approaches one. -/
module
public import GeneralMultibrot.UnboundedReturnModel
public import Mathlib.Algebra.Ring.GeomSum

noncomputable section
@[expose] public section
open Set Filter Topology Function Finset
open GeneralMultibrot.UnboundedReturnModel

namespace GeneralMultibrot.NearNeutralFixedMark
set_option maxHeartbeats 1000000

def boundarySlope (d : ℕ) (r : ℝ) : ℝ :=
  (d:ℝ)*(1+r^d)/((1+r)*(∑ j ∈ range d,r^j))

theorem returnMap_negative_one {d : ℕ} {r : ℝ} (hd : 0<d) (hr0 : 0≤r) (hr1 : r<1) :
    returnMap d r (-1) = -1 := by
  have he : mobius r (-1)=1 := by
    unfold mobius
    rw [mul_neg_one,sub_neg_eq_add,sub_neg_eq_add,add_comm r 1]
    exact div_self (by linarith)
  rw [returnMap,he,one_pow]
  have h : r^d≠1 := (critical_power_lt_one hd hr0 hr1).ne
  unfold mobius
  field_simp [sub_ne_zero.mpr h.symm]; ring

theorem returnMap_hasDerivAt_negative_one {d : ℕ} {r : ℝ} (hd : 0<d)
    (hr0 : 0≤r) (hr1 : r<1) :
    HasDerivAt (returnMap d r) (boundarySlope d r) (-1) := by
  have he : mobius r (-1)=1 := by
    unfold mobius
    rw [mul_neg_one,sub_neg_eq_add,sub_neg_eq_add,add_comm r 1]
    exact div_self (by linarith)
  have hA := mobius_hasDerivAt r (-1) (by nlinarith : 1-r*(-1)≠0)
  have hI := hA.pow d
  have hR : r^d<1 := critical_power_lt_one hd hr0 hr1
  have hden : 1-r^d*(mobius r (-1))^d≠0 := by rw [he,one_pow,mul_one]; linarith
  have H := (mobius_hasDerivAt (r^d) ((mobius r (-1))^d) hden).comp (-1) hI
  convert H using 1
  · rfl
  · rw [he,one_pow,one_pow,mul_one,mul_neg_one,mul_one,sub_neg_eq_add]
    unfold boundarySlope
    have hsum := geom_sum_mul_neg r d
    have hsumPos : 0<∑ j ∈ range d,r^j := by
      have h := Finset.single_le_sum (f:=fun j : ℕ=>r^j) (fun j _=>pow_nonneg hr0 j) (mem_range.mpr hd)
      simp only [pow_zero] at h
      linarith
    have hnn : 1-r^d≠0 := by linarith
    have hn1 : 1+r≠0 := by linarith
    have hnr : 1-r≠0 := by linarith
    have h₁ : ((r^d)^2-1)/(1-r^d)^2= -(1+r^d)/(1-r^d) := by field_simp [hnn]; ring
    have h₂ : (r^2-1)/(1+r)^2= -(1-r)/(1+r) := by field_simp [hn1]; ring
    rw [h₁,h₂,← hsum]
    field_simp [hnr,hn1,hsumPos.ne']

theorem boundarySlope_tendsto_one {d : ℕ} (hd : 0<d) :
    Tendsto (boundarySlope d) (𝓝[<] 1) (𝓝 1) := by
  have hS : Continuous (fun r : ℝ=>∑ j∈range d,r^j) := by fun_prop
  have hD : ContinuousAt (boundarySlope d) 1 := by
    unfold boundarySlope
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp [show (d:ℝ)≠0 from Nat.cast_ne_zero.mpr hd.ne']
  have hE : boundarySlope d 1=1 := by
    unfold boundarySlope
    simp [show (d:ℝ)≠0 from Nat.cast_ne_zero.mpr hd.ne']
    field_simp
  have he : Tendsto (boundarySlope d) (𝓝[<] (1:ℝ)) (𝓝 (boundarySlope d 1)) := hD.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hE] at he

/-- Positive real boundary expansion of the fixed mark, for
r<1 and genuine degree d≥2. -/
theorem boundarySlope_gt_one {d : ℕ} (hd : 2≤d) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    1<boundarySlope d r := by
  let S := ∑ j ∈ range d,r^j
  have hsumPos : 0<S := by
    have hh := Finset.single_le_sum (f:=fun j : ℕ=>r^j) (fun j _=>pow_nonneg hr0 j) (mem_range.mpr (by omega : 0<d))
    simp only [pow_zero] at hh
    exact zero_lt_one.trans_le hh
  have hpair (j : ℕ) (hj : j∈range d) : r^j+r^(d-j)≤1+r^d := by
    have hji := mem_range.mp hj
    have hmul : r^j*r^(d-j)=r^d := by rw [← pow_add,Nat.add_sub_of_le hji.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le : r^j≤1))
      (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le : r^(d-j)≤1))]
  have hstrict : r^1+r^(d-1)<1+r^d := by
    have hmul : r^1*r^(d-1)=r^d := by rw [← pow_add,Nat.add_sub_of_le (by omega : 1≤d)]
    have h₁ : r^1<1 := by simpa
    have h₂ : r^(d-1)<1 := pow_lt_one₀ hr0 hr1 (by omega)
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have hs : (∑ j∈range d, (r^j+r^(d-j)))<∑ _j∈range d,(1+r^d) :=
    Finset.sum_lt_sum (fun j hj=>hpair j hj) ⟨1,mem_range.mpr (by omega),hstrict⟩
  have he : (∑ j∈range d,r^(d-j))=r*S := by
    rw [← Finset.sum_range_reflect (f:=fun j : ℕ=>r^(d-j))]
    simp only [S,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show d-(d-1-j)=j+1 by omega,pow_succ,mul_comm]
  rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  change 1<(d:ℝ)*(1+r^d)/((1+r)*S)
  rw [lt_div_iff₀ (mul_pos (by linarith) hsumPos),one_mul]
  dsimp [S] at *
  linarith

end GeneralMultibrot.NearNeutralFixedMark
