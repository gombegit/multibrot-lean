/- SPDX-License-Identifier: Apache-2.0
The actual degree-d critical radius is uniquely determined by the
nonzero attracting multiplier norm. Pair exact reciprocal powers;
no monotonicity conjecture or upper bound is substituted. -/
module
public import GeneralMultibrot.BasinCriticalRadius

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.BasinCriticalRadius
namespace GeneralMultibrot.SatelliteCriticalRadiusInjective
noncomputable section
open scoped Classical
set_option maxHeartbeats 1100000

lemma pair_eq_of_le {r : ℝ} (hr : 0<r) {j k : ℕ} (hjk : j≤k) :
    (r^(2*j)+r^(2*k))/r^(j+k)=r^(k-j)+1/r^(k-j) := by
  have hN : r^(k-j)≠0 := pow_ne_zero _ hr.ne'
  have hJ : r^(2*j)≠0 := pow_ne_zero _ hr.ne'
  have hk : r^(2*k)=r^(2*j)*(r^(k-j))^2 := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have hd : r^(j+k)=r^(2*j)*r^(k-j) := by
    rw [←pow_add]
    congr 1
    omega
  rw [hk,hd]
  field_simp [hN,hJ]
  <;> ring

lemma reciprocal_pair_anti {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    y+1/y≤x+1/x := by
  have hy0 : 0<y:=hx.trans_le hxy
  have hprod : x*y≤1 := (mul_le_of_le_one_right hx.le hy).trans (hxy.trans hy)
  have hEq : (x+1/x)-(y+1/y)=(y-x)*(1-x*y)/(x*y) := by
    field_simp [hx.ne',hy0.ne'];ring
  have h := div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)) (mul_nonneg hx.le hy0.le)
  linarith

lemma reciprocal_pair_strict {x y : ℝ} (hx : 0<x) (hxy : x<y) (hy : y≤1) :
    y+1/y<x+1/x := by
  have hy0 : 0<y:=hx.trans hxy
  have hprod : x*y<1 := by
    have h : x*y≤x := mul_le_of_le_one_right hx.le hy
    linarith
  have hEq : (x+1/x)-(y+1/y)=(y-x)*(1-x*y)/(x*y) := by
    field_simp [hx.ne',hy0.ne'];ring
  have h := div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprod)) (mul_pos hx hy0)
  linarith

lemma normalized_pair_anti {r s : ℝ} (hr : 0<r) (hrs : r≤s) (hs : s≤1) (j k : ℕ) :
    (s^(2*j)+s^(2*k))/s^(j+k)≤(r^(2*j)+r^(2*k))/r^(j+k) := by
  have hs0 := hr.trans_le hrs
  rcases le_total j k with h|h
  · rw [pair_eq_of_le hs0 h,pair_eq_of_le hr h]
    exact reciprocal_pair_anti (pow_pos hr _) (pow_le_pow_left₀ hr.le hrs _) (pow_le_one₀ hs0.le hs)
  · rw [add_comm (s^(2*j)) _,add_comm (r^(2*j)) _,add_comm j k,
      pair_eq_of_le hs0 h,pair_eq_of_le hr h]
    exact reciprocal_pair_anti (pow_pos hr _) (pow_le_pow_left₀ hr.le hrs _) (pow_le_one₀ hs0.le hs)

lemma normalized_pair_zero_strict {d : ℕ} (hd : 2≤d) {r s : ℝ} (hr : 0<r) (hrs : r<s) (hs : s≤1) :
    (s^(2*0)+s^(2*(d-1)))/s^(0+(d-1))<(r^(2*0)+r^(2*(d-1)))/r^(0+(d-1)) := by
  have hs0:=hr.trans hrs
  rw [pair_eq_of_le hs0 (Nat.zero_le _),pair_eq_of_le hr (Nat.zero_le _),Nat.sub_zero]
  exact reciprocal_pair_strict (pow_pos hr _) (pow_lt_pow_left₀ hrs hr.le (by omega)) (pow_le_one₀ hs0.le hs)

theorem actual_criticalMultiplier_strictMonoOn {d : ℕ} (hd : 2≤d) :
    StrictMonoOn (criticalMultiplier d) (Icc (0:ℝ) 1) := by
  intro r hr s hs hrs
  have hs0 : 0<s := hr.1.trans_lt hrs
  by_cases hr0 : r=0
  · subst r
    unfold criticalMultiplier
    have hE : (0:ℝ)^(d-1)=0 := zero_pow (by omega)
    rw [hE,mul_zero,zero_div]
    exact div_pos (mul_pos (by exact_mod_cast (show 0<d by omega)) (pow_pos hs0 _)) (sum_pos (by omega) hs0.le)
  have hr0' : 0<r:=lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hPair (j : ℕ) (hj : j∈range d) :
      (s^(2*j)+s^(2*(d-1-j)))/s^(d-1)≤(r^(2*j)+r^(2*(d-1-j)))/r^(d-1) := by
    have hj' := mem_range.mp hj
    have h := normalized_pair_anti hr0' hrs.le hs.2 j (d-1-j)
    rw [show j+(d-1-j)=d-1 by omega] at h
    exact h
  have hS := Finset.sum_lt_sum hPair ⟨0,mem_range.mpr (by omega),by
    simpa using normalized_pair_zero_strict hd hr0' hrs hs.2⟩
  rw [←sum_div,←sum_div,sum_add_distrib,sum_add_distrib,
    sum_range_reflect (f:=fun j:ℕ=>s^(2*j)) d,sum_range_reflect (f:=fun j:ℕ=>r^(2*j)) d] at hS
  let S := ∑ j∈range d,s^(2*j)
  let R := ∑ j∈range d,r^(2*j)
  have hsD : 0<s^(d-1):=pow_pos hs0 _
  have hrD : 0<r^(d-1):=pow_pos hr0' _
  have hS0 : 0<S:=sum_pos (by omega) hs0.le
  have hR0 : 0<R:=sum_pos (by omega) hr0'.le
  have hD : 0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  change (S+S)/s^(d-1)<(R+R)/r^(d-1) at hS
  have hCross := (div_lt_div_iff₀ hsD hrD).mp hS
  unfold criticalMultiplier
  change (d:ℝ)*r^(d-1)/R<(d:ℝ)*s^(d-1)/S
  apply (div_lt_div_iff₀ hR0 hS0).2
  have h := mul_lt_mul_of_pos_left hCross hD
  nlinarith only [h]

theorem critical_radius_unique {d : ℕ} (hd : 2≤d) {r s : ℝ} (hr : r∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (he : criticalMultiplier d r=criticalMultiplier d s) : r=s :=
  (actual_criticalMultiplier_strictMonoOn hd).injOn hr hs he

end
end GeneralMultibrot.SatelliteCriticalRadiusInjective
