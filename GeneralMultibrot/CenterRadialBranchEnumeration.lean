/-
Enumerating the d−1 marked radial multiplier branches at the center from
actual normalized disk coordinates. The proof retains complex phases:
continuity on the punctured disk gives a single root limit, so the
correct branch cannot jump between independent choices of roots.
The normalized disk-coordinate continuity remains an explicit input
for the separate dynamical chart construction.
-/
module
public import GeneralMultibrot.ContinuousPowerRootLimit
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
namespace GeneralMultibrot.CenterRadialBranchEnumeration
set_option maxHeartbeats 1600000

/-- Exact complex cancellation of the normalized Blaschke multiplier
identity, including the geometric sum in the critical disk radius. -/
theorem center_ratio_power_eq {d : ℕ} (hd : 2≤d) {ζ u v χ : ℂ}
    (hζ : ζ≠0) (hχ : χ≠0) (hu : ‖u‖<1) (hv : ‖v‖=‖u‖^d)
    (hmul : ((1-‖v‖^2:ℝ):ℂ)*ζ^(d-1)=
      χ*(d:ℂ)*(-u)^(d-1)*((1-‖u‖^2:ℝ):ℂ)) :
    (u/ζ)^(d-1)=(-1:ℂ)^(d-1)*((∑ j∈range d,(‖u‖^2)^j:ℝ):ℂ)/((d:ℂ)*χ) := by
  let m := d-1
  let S : ℝ := ∑ j∈range d,(‖u‖^2)^j
  have hD : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hDC : (d:ℂ)*χ≠0 := mul_ne_zero hD hχ
  have hζm := pow_ne_zero m hζ
  have hfac : 0<1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have hfacC : ((1-‖u‖^2:ℝ):ℂ)≠0 := ofReal_ne_zero.2 hfac.ne'
  have hgeom : 1-‖v‖^2=S*(1-‖u‖^2) := by
    rw [hv,← pow_mul,mul_comm d 2,pow_mul]
    exact (geom_sum_mul_neg (‖u‖^2) d).symm
  have hgeomC : ((1-‖v‖^2:ℝ):ℂ)=(S:ℂ)*((1-‖u‖^2:ℝ):ℂ) := by exact_mod_cast hgeom
  rw [hgeomC] at hmul
  have h0 : (S:ℂ)*ζ^m=χ*(d:ℂ)*(-u)^m := by
    apply mul_right_cancel₀ hfacC
    dsimp [m]
    linear_combination hmul
  have hsign : ((-1:ℂ)^m)^2=1 := by rw [← pow_mul,mul_comm m 2,pow_mul];norm_num
  have hNeg : (-u)^m=(-1:ℂ)^m*u^m := by rw [← neg_one_mul,mul_pow]
  have he : (d:ℂ)*χ*u^m=(-1:ℂ)^m*(S:ℂ)*ζ^m := calc
    _ = ((-1:ℂ)^m)^2*(χ*(d:ℂ)*u^m) := by rw [hsign,one_mul];ring
    _ = (-1:ℂ)^m*(χ*(d:ℂ)*(-u)^m) := by rw [hNeg];ring
    _ = (-1:ℂ)^m*(S:ℂ)*ζ^m := by rw [← h0];ring
  change (u/ζ)^m=(-1:ℂ)^m*(S:ℂ)/((d:ℂ)*χ)
  rw [div_pow]
  calc u^m/ζ^m=((d:ℂ)*χ*u^m)/((d:ℂ)*χ*ζ^m) := by field_simp
    _=((-1:ℂ)^m*(S:ℂ)*ζ^m)/((d:ℂ)*χ*ζ^m) := by rw [he]
    _=(-1:ℂ)^m*(S:ℂ)/((d:ℂ)*χ) := by field_simp

/-- A genuine continuous normalized critical coordinate u in a local
hyperbolic chart has an exact nonzero first-order ratio limit, not merely
an upper or lower estimate in norm. -/
theorem center_ratio_has_limit {d : ℕ} (hd : 2≤d) {r : ℝ} (hr : 0<r)
    {u v χ : ℂ→ℂ} (huC : ContinuousOn u (ball 0 r)) (hχC : ContinuousAt χ 0)
    (hu0 : u 0=0) (hχ : ∀ ζ∈ball (0:ℂ) r,‖χ ζ‖=1)
    (hv : ∀ ζ∈ball (0:ℂ) r,‖v ζ‖=‖u ζ‖^d)
    (hmul : ∀ ζ∈ball (0:ℂ) r,ζ≠0→
      ((1-‖v ζ‖^2:ℝ):ℂ)*ζ^(d-1)=χ ζ*(d:ℂ)*(-u ζ)^(d-1)*((1-‖u ζ‖^2:ℝ):ℂ)) :
    ∃ a : ℂ,a≠0∧a^(d-1)=(-1:ℂ)^(d-1)/((d:ℂ)*χ 0) ∧
      Tendsto (fun ζ=>u ζ/ζ) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
  let m := d-1
  have hm : 0<m := by dsimp [m];omega
  have hD : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hχ0 : χ 0≠0 := norm_ne_zero_iff.1 (by rw [hχ 0 (mem_ball_self hr)];exact one_ne_zero)
  let G : ℂ→ℂ := fun ζ=>(-1:ℂ)^m*((∑ j∈range d,(‖u ζ‖^2)^j:ℝ):ℂ)/((d:ℂ)*χ ζ)
  have hUc := huC.continuousAt (ball_mem_nhds (0:ℂ) hr)
  have hS : Continuous (fun x : ℂ=>((∑ j∈range d,(‖x‖^2)^j:ℝ):ℂ)) := by fun_prop
  have hSC := hS.continuousAt.comp hUc
  have hGc : ContinuousAt G 0 := by
    exact (continuousAt_const.mul hSC).div (continuousAt_const.mul hχC) (mul_ne_zero hD hχ0)
  have hsum0 : ∑ j∈range d,(‖u 0‖^2)^j=1 := by
    rw [hu0,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [sum_range_succ'];simp
  have hG0 : G 0=(-1:ℂ)^m/((d:ℂ)*χ 0) := by dsimp [G];rw [hsum0,ofReal_one,mul_one]
  have hG0ne : G 0≠0 := by
    rw [hG0];exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hD hχ0)
  have hPowLim : Tendsto (fun ζ=>(u ζ/ζ)^m) (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := by
    apply (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    have hNear : ∀ᶠ ζ in 𝓝 (0:ℂ),‖u ζ‖<1 := hUc.norm.eventually (Iio_mem_nhds (by change ‖u 0‖<1;rw [hu0,norm_zero];norm_num))
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin] with ζ hU hζ hζ0
    exact (center_ratio_power_eq hd hζ0 (norm_ne_zero_iff.1 (by rw [hχ ζ hζ];exact one_ne_zero)) hU
      (hv ζ hζ) (hmul ζ hζ hζ0)).symm
  have hF : ContinuousOn (fun ζ=>u ζ/ζ) (ball (0:ℂ) r\{0}) :=
    (huC.mono sdiff_subset).div continuousOn_id (fun _ hz=>hz.2)
  obtain ⟨a,ha,haP,haLim⟩ := ContinuousPowerRootLimit.continuous_punctured_power_limit hm hr hF hG0ne hPowLim
  exact ⟨a,ha,haP.trans hG0,haLim⟩

/-- Every center fixed boundary direction is obtained by exactly a
root-of-unity radial multiplier branch, from the coherent first-order
complex ratio. This statement makes no assumption about the physical
landing of the corresponding internal ray. -/
theorem all_center_fixed_directions_from_ratio {d : ℕ} (hd : 2≤d)
    {u : ℂ→ℂ} {χ₀ a : ℂ} (hχ : ‖χ₀‖=1) (ha : a≠0)
    (haP : a^(d-1)=(-1:ℂ)^(d-1)/((d:ℂ)*χ₀))
    (hLim : Tendsto (fun ζ=>u ζ/ζ) (𝓝[≠] (0:ℂ)) (𝓝 a)) :
    ∀ η : ℂ,‖η‖=1→χ₀*(-η)^d= -η→
      ∃ ξ : ℂ,‖ξ‖=1∧ξ^(d-1)=1∧
        Tendsto (fun t : ℝ=>u ((t:ℂ)*ξ)/((‖u ((t:ℂ)*ξ)‖:ℝ):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 η) := by
  let m := d-1
  have hm : 0<m := by dsimp [m];omega
  have hD : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hχ0 : χ₀≠0 := norm_ne_zero_iff.1 (by rw [hχ];exact one_ne_zero)
  have haN : 0<‖a‖ := norm_pos_iff.2 ha
  have haNC : (‖a‖:ℂ)≠0 := ofReal_ne_zero.2 haN.ne'
  have haNorm : ‖a‖^m=1/(d:ℝ) := by
    have h := congrArg norm haP
    simpa [m,norm_div,norm_pow,norm_mul,hχ] using h
  let e := a/(‖a‖:ℂ)
  have he : ‖e‖=1 := by dsimp [e];rw [norm_div,norm_real,Real.norm_of_nonneg haN.le,div_self haN.ne']
  have he0 : e≠0 := norm_ne_zero_iff.1 (by rw [he];exact one_ne_zero)
  have heP : e^m=(-1:ℂ)^m/χ₀ := by
    dsimp [e]
    rw [div_pow,← ofReal_pow,haNorm]
    change a^(d-1)/(((1/(d:ℝ)):ℝ):ℂ)=_
    rw [haP]
    push_cast
    field_simp
    rfl
  intro η hη hMark
  have hη0 : η≠0 := norm_ne_zero_iff.1 (by rw [hη];exact one_ne_zero)
  have hM : χ₀*(-η)^m=1 := by
    apply mul_right_cancel₀ (neg_ne_zero.2 hη0)
    rw [mul_assoc,← pow_succ,show m+1=d by dsimp [m];omega,one_mul,hMark]
  have hsign : ((-1:ℂ)^m)^2=1 := by rw [← pow_mul,mul_comm m 2,pow_mul];norm_num
  have hNeg : (-η)^m=(-1:ℂ)^m*η^m := by rw [← neg_one_mul,mul_pow]
  have hηP : η^m=(-1:ℂ)^m/χ₀ := by
    apply (eq_div_iff hχ0).2
    calc η^m*χ₀=(((-1:ℂ)^m)^2)*(χ₀*η^m) := by rw [hsign,one_mul];ring
      _=(-1:ℂ)^m*(χ₀*(-η)^m) := by rw [hNeg];ring
      _=(-1:ℂ)^m := by rw [hM,mul_one]
  let ξ := η/e
  have hξ : ‖ξ‖=1 := by dsimp [ξ];rw [norm_div,hη,he,div_one]
  have hξ0 : ξ≠0 := norm_ne_zero_iff.1 (by rw [hξ];exact one_ne_zero)
  have hξP : ξ^m=1 := by dsimp [ξ];rw [div_pow,hηP,← heP,div_self (pow_ne_zero _ he0)]
  refine ⟨ξ,hξ,hξP,?_⟩
  let Z : ℝ→ℂ := fun t=>(t:ℂ)*ξ
  have hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have h : Tendsto Z (𝓝 (0:ℝ)) (𝓝 (Z 0)) := (Complex.continuous_ofReal.mul continuous_const : Continuous Z).continuousAt.tendsto
      have hZ0 : Z 0=0 := by simp [Z]
      rw [hZ0] at h;exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (ofReal_ne_zero.2 (show 0<t from ht).ne') hξ0
  let F : ℝ→ℂ := fun t=>u (Z t)/(Z t)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a) := hLim.comp hZ
  have hFnorm : Tendsto (fun t=>(‖F t‖:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 ((‖a‖:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hF.norm
  have hQ := (hF.div hFnorm haNC).mul_const ξ
  have hEqLim : (a/(‖a‖:ℂ))*ξ=η := by change e*ξ=η;dsimp [ξ];rw [mul_div_cancel₀ _ he0]
  rw [hEqLim] at hQ
  apply hQ.congr'
  filter_upwards [self_mem_nhdsWithin,hF.eventually_ne ha] with t ht hFt
  have ht0 : 0<t := ht
  have htC : (t:ℂ)≠0 := ofReal_ne_zero.2 ht0.ne'
  have hZne : Z t≠0 := mul_ne_zero htC hξ0
  have hUeq : u (Z t)=F t*Z t := (div_mul_cancel₀ _ hZne).symm
  have hUN : ‖u (Z t)‖=‖F t‖*t := by
    rw [hUeq,norm_mul,show Z t=(t:ℂ)*ξ from rfl,norm_mul,norm_real,Real.norm_of_nonneg ht0.le,hξ,mul_one]
  have hFnC : (‖F t‖:ℂ)≠0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hFt)
  change F t/(‖F t‖:ℂ)*ξ=u (Z t)/(‖u (Z t)‖:ℂ)
  rw [hUN]
  conv_rhs => rw [hUeq,show Z t=(t:ℂ)*ξ from rfl]
  push_cast
  field_simp
end GeneralMultibrot.CenterRadialBranchEnumeration
