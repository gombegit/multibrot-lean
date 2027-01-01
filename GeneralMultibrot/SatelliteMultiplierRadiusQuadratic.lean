/- SPDX-License-Identifier: Apache-2.0
Exact uniform quadratic defect comparison between normalized critical
radius t=(1−q)/(1+q) and the actual hyperbolic component conformal
radius r given by r^(d−1)=|μ|. Degree-only constants. -/
module
public import GeneralMultibrot.SatelliteCriticalRadiusInjective
public import GeneralMultibrot.SatelliteNegativeMarkQuantitative

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.SatelliteCriticalRadiusInjective GeneralMultibrot.SatelliteNegativeMarkQuantitative
namespace GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
noncomputable section
open scoped Classical Real
set_option maxHeartbeats 1600000

lemma criticalMultiplier_pos {d : ℕ} (hd : 2≤d) {t : ℝ} (ht : 0<t) :
    0<criticalMultiplier d t := by
  unfold criticalMultiplier
  exact div_pos (mul_pos (by exact_mod_cast (show 0<d by omega)) (pow_pos ht _)) (sum_pos (by omega) ht.le)

lemma power_deficit {t : ℝ} (ht : 0≤t) (ht' : t≤1) (j : ℕ) :
    0≤1-t^j ∧ 1-t^j≤(j:ℝ)*(1-t) := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ ht ht'),?_⟩
  rw [←geom_sum_mul_neg t j]
  have h : (∑ k∈range j,t^k)≤j := by
    calc (∑ k∈range j,t^k)≤∑ _k∈range j,(1:ℝ):=sum_le_sum fun _ _=>pow_le_one₀ ht ht'
      _=(j:ℝ):=by simp
  exact mul_le_mul_of_nonneg_right h (by linarith)

lemma paired_defect_identity (d : ℕ) (t : ℝ) :
    2*((∑ j∈range d,t^(2*j))-(d:ℝ)*t^(d-1))=
      ∑ j∈range d,(t^j-t^(d-1-j))^2 := by
  have hPair (j:ℕ) (hj:j∈range d) :
      (t^j-t^(d-1-j))^2=t^(2*j)+t^(2*(d-1-j))-2*t^(d-1) := by
    have hJ:=mem_range.mp hj
    rw [mul_comm 2 j,mul_comm 2 (d-1-j),pow_mul,pow_mul]
    have h := show t^j*t^(d-1-j)=t^(d-1) by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    nlinarith only [h]
  rw [sum_congr rfl hPair,sum_sub_distrib,sum_add_distrib,sum_range_reflect (f:=fun j:ℕ=>t^(2*j)),sum_const,card_range,nsmul_eq_mul]
  ring

/-- Exact paired quadratic estimate for the positive multiplier norm
on every genuine noncenter attracting parameter. -/
theorem criticalMultiplier_defect {d : ℕ} (hd : 2≤d) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    (1-t)^2/(2*(d:ℝ))≤1-criticalMultiplier d t ∧
      1-criticalMultiplier d t≤(d:ℝ)*((d:ℝ)-1)^2*(1-t)^2/2 := by
  let S:=∑ j∈range d,t^(2*j)
  let D : ℝ:=d
  have hD : 2≤D:=by dsimp [D];exact_mod_cast hd
  have hD0 : 0<D:=by linarith
  have hS0 : 1≤S:=by
    have h:=Finset.single_le_sum (f:=fun j:ℕ=>t^(2*j)) (fun j hj=>pow_nonneg ht.le _) (mem_range.mpr (show 0<d by omega))
    simpa [S] using h
  have hSD : S≤D:=by
    dsimp [S,D]
    calc (∑ j∈range d,t^(2*j))≤∑ _j∈range d,(1:ℝ):=sum_le_sum fun _ _=>pow_le_one₀ ht.le ht'.le
      _=(d:ℝ):=by simp
  have hSpos : 0<S:=by linarith
  have hId := paired_defect_identity d t
  change 2*(S-D*t^(d-1))=_ at hId
  have htPow : t^(d-1)≤t:=by simpa using pow_le_pow_of_le_one ht.le ht'.le (show 1≤d-1 by omega)
  have hLower : (1-t)^2≤∑ j∈range d,(t^j-t^(d-1-j))^2 := by
    have h := Finset.single_le_sum (f:=fun j:ℕ=>(t^j-t^(d-1-j))^2)
      (fun j hj=>sq_nonneg _) (mem_range.mpr (show 0<d by omega))
    simp only [pow_zero,Nat.sub_zero] at h
    exact (by gcongr <;> linarith : (1-t)^2≤(1-t^(d-1))^2).trans h
  have hUpper : (∑ j∈range d,(t^j-t^(d-1-j))^2)≤D*(D-1)^2*(1-t)^2 := by
    calc
      (∑ j∈range d,(t^j-t^(d-1-j))^2)≤∑ _j∈range d,(D-1)^2*(1-t)^2 := by
        apply sum_le_sum;intro j hj
        have hj' := mem_range.mp hj
        have hjs : (j:ℝ)+((d-1-j:ℕ):ℝ)=D-1 := by
          have h : ((j:ℕ):ℝ)+((d-1-j:ℕ):ℝ)=((d-1:ℕ):ℝ) := by exact_mod_cast (show j+(d-1-j)=d-1 by omega)
          rw [h,Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
        have hP := power_deficit ht.le ht'.le j
        have hP' := power_deficit ht.le ht'.le (d-1-j)
        have hA := abs_sub_le (t^j) 1 (t^(d-1-j))
        rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ht.le ht'.le)),abs_of_nonneg hP'.1] at hA
        have hNorm : |t^j-t^(d-1-j)|≤(D-1)*(1-t) := by
          nlinarith [hP.2,hP'.2,congrArg (fun x:ℝ=>x*(1-t)) hjs]
        rw [←sq_abs,←mul_pow]
        gcongr
      _=D*(D-1)^2*(1-t)^2:=by simp [Finset.sum_const,nsmul_eq_mul,D];ring
  have hDeltaLow : (1-t)^2/2≤S-D*t^(d-1):=by linarith
  have hDeltaHigh : S-D*t^(d-1)≤D*(D-1)^2*(1-t)^2/2:=by linarith
  have hDef : 1-criticalMultiplier d t=(S-D*t^(d-1))/S := by
    unfold criticalMultiplier
    change 1-D*t^(d-1)/S=_
    rw [sub_div,div_self hSpos.ne']
  rw [hDef]
  change (1-t)^2/(2*D)≤_ ∧ _≤D*(D-1)^2*(1-t)^2/2
  constructor
  · calc (1-t)^2/(2*D)=((1-t)^2/2)/D:=by ring
      _≤((1-t)^2/2)/S:=div_le_div_of_nonneg_left (by positivity) hSpos hSD
      _≤(S-D*t^(d-1))/S:=div_le_div_of_nonneg_right hDeltaLow hSpos.le
  · calc (S-D*t^(d-1))/S≤(D*(D-1)^2*(1-t)^2/2)/S:=div_le_div_of_nonneg_right hDeltaHigh hSpos.le
      _≤D*(D-1)^2*(1-t)^2/2:=div_le_self (by positivity) hS0

/-- There is exactly one positive conformal radius r with
r^(d−1)=μ_d(t), and its actual defect is comparable to q². -/
theorem actual_multiplier_radius_defect {d : ℕ} (hd : 2≤d) {q : ℝ} (hq : 0<q) (hq' : q<1) :
    ∃ r∈Ioo (0:ℝ) 1, r^(d-1)=criticalMultiplier d (radius q) ∧
      r=(criticalMultiplier d (radius q)) ^ (1/((d-1:ℕ):ℝ)) ∧
      q^2/(2*(d:ℝ)*((d:ℝ)-1))≤1-r ∧
      1-r≤2*(d:ℝ)*((d:ℝ)-1)^2*q^2 ∧
      ∀ r' ∈ Icc (0:ℝ) 1, r'^(d-1)=criticalMultiplier d (radius q) → r'=r := by
  let t:=radius q
  let μ:=criticalMultiplier d t
  let D:ℝ:=d
  let e:ℝ:=((d-1:ℕ):ℝ)
  have he : e=D-1:=by dsimp [e,D];rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  have he0 : 0<e:=by dsimp [e];exact_mod_cast (show 0<d-1 by omega)
  have hD0 : 0<D:=by dsimp [D];exact_mod_cast (show 0<d by omega)
  have ht:=radius_in q hq hq'
  have hμ0 : 0<μ:=criticalMultiplier_pos hd ht.1
  have hμ1 : μ<1:=criticalMultiplier_lt_one hd ht.1.le ht.2
  let r:=μ^(1/e)
  have hr0 : 0<r:=Real.rpow_pos_of_pos hμ0 _
  have hrPow : r^(d-1)=μ := by
    dsimp [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul hμ0.le]
    change μ^((1/e)*e)=μ
    rw [one_div,inv_mul_cancel₀ he0.ne',Real.rpow_one]
  have hr1 : r<1:=by
    by_contra! h
    have hrP : 1≤r^(d-1):=one_le_pow₀ h
    rw [hrPow] at hrP
    linarith
  have hrμ : μ≤r:=by rw [←hrPow];simpa using pow_le_pow_of_le_one hr0.le hr1.le (show 1≤d-1 by omega)
  have hGeom := power_deficit hr0.le hr1.le (d-1)
  rw [hrPow] at hGeom
  change 0≤1-μ ∧ 1-μ≤e*(1-r) at hGeom
  rw [he] at hGeom
  have hBounds := criticalMultiplier_defect hd ht.1 ht.2
  change (1-t)^2/(2*D)≤1-μ ∧ 1-μ≤D*(D-1)^2*(1-t)^2/2 at hBounds
  have hqLo : q≤1-t:=radius_deficit_ge hq hq'.le
  have hqHi : 1-t≤2*q:=radius_deficit_le hq
  have hqSq : q^2≤(1-t)^2:=by gcongr
  have hqSq' : (1-t)^2≤(2*q)^2:=by gcongr;linarith
  have hrLow : q^2/(2*D*(D-1))≤1-r := by
    have h := (div_le_div_of_nonneg_right hqSq (by positivity : 0≤2*D)).trans (hBounds.1.trans hGeom.2)
    have he' : 0<D-1:=he ▸ he0
    have h' : (q^2/(2*D))/(D-1)≤1-r := (div_le_iff₀ he').2 (by simpa [mul_comm] using h)
    rwa [div_div] at h'
  have hrHi : 1-r≤2*D*(D-1)^2*q^2 := by
    have hh:=hBounds.2.trans (show D*(D-1)^2*(1-t)^2/2≤2*D*(D-1)^2*q^2 by
      have h:=mul_le_mul_of_nonneg_left hqSq' (show 0≤D*(D-1)^2 by positivity)
      nlinarith only [h])
    linarith
  refine ⟨r,⟨hr0,hr1⟩,hrPow,rfl,hrLow,hrHi,?_⟩
  intro r' hr' heq
  exact (pow_left_inj₀ hr'.1 hr0.le (by omega : d-1≠0)).mp (heq.trans hrPow.symm)

/-- The estimates apply to the actual chosen chart radius whenever
the verified physical attracting return satisfies the Blaschke
critical-radius equation. -/
theorem actual_chart_radius_defect {d : ℕ} (hd : 2≤d) {q r : ℝ}
    (hq : 0<q) (hq' : q<1) (hr : r∈Icc (0:ℝ) 1)
    (hPhysical : (1-(radius q)^(2*d))*r^(d-1)=(d:ℝ)*(radius q)^(d-1)*(1-(radius q)^2)) :
    r∈Ioo (0:ℝ) 1 ∧
    r=(criticalMultiplier d (radius q)) ^ (1/((d-1:ℕ):ℝ)) ∧
    q^2/(2*(d:ℝ)*((d:ℝ)-1))≤1-r ∧
    1-r≤2*(d:ℝ)*((d:ℝ)-1)^2*q^2 ∧
    1/(1-r)≤2*(d:ℝ)*((d:ℝ)-1)/q^2 := by
  obtain ⟨r₀,hr₀,hpow,hroot,hl,hu,hUnique⟩:=actual_multiplier_radius_defect hd hq hq'
  have ht:=radius_in q hq hq'
  have h := criticalMultiplier_eq hd ht.1.le ht.2 hPhysical
  have he := hUnique r hr h
  subst r
  refine ⟨hr₀,hroot,hl,hu,?_⟩
  have hq2 : 0<q^2:=by positivity
  have hD : 1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hrDef : 0<1-r₀:=by linarith [hr₀.2]
  apply (div_le_div_iff₀ hrDef hq2).2
  have hh := (div_le_iff₀ (by positivity : 0<2*(d:ℝ)*((d:ℝ)-1))).mp hl
  nlinarith only [hh]

end
end GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
