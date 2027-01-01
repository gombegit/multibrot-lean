/- Actual polynomial parabolic return in reciprocal coordinates and
construction of one genuine absorbing Abel chart per branch. -/
module

public import GeneralMultibrot.ParabolicAbelLimit
public import Mathlib.Analysis.PSeries

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.ParabolicPetal GeneralMultibrot.ParabolicAbelLimit
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.ParabolicReciprocalAbel
set_option maxHeartbeats 1000000

/-- Explicit normalized root on the right half-plane. -/
def reciprocalRoot (k : ℕ) (a w : ℂ) : ℂ :=
  a*Complex.exp (-Complex.log w/(k:ℂ))

theorem reciprocalRoot_pow {k : ℕ} (hk : 0<k) (a : ℂ) {w : ℂ} (hw : w≠0) :
    (reciprocalRoot k a w)^k=a^k/w := by
  rw [reciprocalRoot,mul_pow,← Complex.exp_nat_mul]
  have he : (k:ℂ)*(-Complex.log w/(k:ℂ))=-Complex.log w := by field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  rw [he,Complex.exp_neg,Complex.exp_log hw,div_eq_mul_inv]

theorem reciprocalRoot_nonzero {k : ℕ} {a : ℂ} (ha : a≠0) (w : ℂ) :
    reciprocalRoot k a w≠0 := mul_ne_zero ha (Complex.exp_ne_zero _)

theorem reciprocalRoot_holomorphic {k : ℕ} (a : ℂ) {R : ℝ} (hR : 0≤R) :
    DifferentiableOn ℂ (reciprocalRoot k a) (halfPlane R) := by
  intro w hw
  have hre : 0<w.re := lt_of_le_of_lt hR (show R<w.re from hw)
  have hlog := Complex.differentiableAt_log (show w∈Complex.slitPlane from Or.inl hre)
  unfold reciprocalRoot
  exact ((hlog.neg.div_const _).cexp.const_mul a).differentiableWithinAt

theorem reciprocalRoot_norm {k : ℕ} (hk : 0<k) (a : ℂ) {w : ℂ} (hw : w≠0) :
    ‖reciprocalRoot k a w‖= (‖a^k‖/‖w‖) ^ ((k:ℝ)⁻¹) := by
  have he := congrArg norm (reciprocalRoot_pow hk a hw)
  rw [norm_pow,norm_div] at he
  rw [← he,Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne']

/-- Smallness of the root uniformly on high half-planes. -/
theorem reciprocalRoot_small {k : ℕ} (hk : 0<k) (a : ℂ)
    {r : ℝ} (hr : 0<r) :
    ∃ R>0,∀ w∈halfPlane R,‖reciprocalRoot k a w‖<r := by
  let R := max 1 (‖a^k‖/r^k)
  refine ⟨R,one_pos.trans_le (le_max_left _ _),fun w hw=>?_⟩
  have hw0 : w≠0 := by
    intro h
    rw [h] at hw
    change R<0 at hw
    exact (not_lt_of_ge (zero_le_one.trans (le_max_left _ _))) hw
  have hnorm := (reciprocalRoot_pow hk a hw0)
  have hr' : r^k>0 := pow_pos hr _
  have hwr : 0<‖w‖ := norm_pos_iff.mpr hw0
  by_contra! hc
  have he := congrArg norm hnorm
  rw [norm_pow,norm_div] at he
  have hge : r^k≤‖a^k‖/‖w‖ := (pow_le_pow_left₀ hr.le hc _).trans_eq he
  have h₁ : ‖a^k‖/r^k<‖w‖ :=
    (le_max_right _ _).trans_lt ((show R<w.re from hw).trans_le (Complex.re_le_norm _))
  have h₂ := (div_lt_iff₀ hr').mp h₁
  have h₃ := (le_div_iff₀ hwr).mp hge
  nlinarith

/-- Explicit holomorphic finite quotient for the parabolic translation
error. -/
def parabolicStepError (k : ℕ) (H : ℂ[X]) (A z : ℂ) : ℂ :=
  -A*H.eval z*(∑ i∈Finset.range k,(1+z^k*H.eval z)^i)/(1+z^k*H.eval z)^k

theorem parabolicStepError_zero {k : ℕ} (hk : 0<k) {H : ℂ[X]} (hH : H.eval 0≠0) :
    parabolicStepError k H (-1/((k:ℂ)*H.eval 0)) 0=1 := by
  unfold parabolicStepError
  simp only [zero_pow hk.ne',zero_mul,add_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,div_one]
  field_simp [hH,show (k:ℂ)≠0 by exact_mod_cast hk.ne']

theorem parabolicStepError_holomorphic {k : ℕ} (H : ℂ[X]) (A : ℂ) {r : ℝ}
    (hden : ∀ z∈ball 0 r,1+z^k*H.eval z≠0) :
    DifferentiableOn ℂ (parabolicStepError k H A) (ball 0 r) := by
  unfold parabolicStepError
  have hD : Differentiable ℂ (fun z : ℂ =>1+z^k*H.eval z) :=
    (differentiable_const (1:ℂ)).add ((differentiable_id.pow k).mul H.differentiable)
  have hS : Differentiable ℂ (fun z : ℂ =>∑ i∈Finset.range k,(1+z^k*H.eval z)^i) :=
    Differentiable.fun_sum (fun i _=>(hD.pow i))
  exact ((((differentiable_const (-A)).mul H.differentiable).mul hS).differentiableOn).div
    ((hD.pow k).differentiableOn) (fun z hz=>pow_ne_zero _ (hden z hz))

theorem parabolicStepError_eq_reciprocal {k : ℕ} (A : ℂ) (H : ℂ[X])
    {z : ℂ} (hz : z≠0) (hden : 1+z^k*H.eval z≠0) :
    A/(z+z^(k+1)*H.eval z)^k-A/z^k=parabolicStepError k H A z := by
  let v := z^k*H.eval z
  let S := ∑ i∈Finset.range k,(1+v)^i
  have he : z+z^(k+1)*H.eval z=z*(1+v) := by dsimp [v]; rw [pow_succ]; ring
  unfold parabolicStepError
  rw [he,mul_pow]
  change A/(z^k*(1+v)^k)-A/z^k= -A*H.eval z*S/(1+v)^k
  have alg (α x y a s : ℂ) (hx : x≠0) (hy : y≠0)
      (he : y-1=x*a*s) : α/(x*y)-α/x= -α*a*s/y := by
    field_simp
    linear_combination -α*he
  exact alg A (z^k) ((1+v)^k) (H.eval z) S
    (pow_ne_zero _ hz) (pow_ne_zero _ hden) (sum_geometric_displacement k v)

/-- The reciprocal translation error is Lipschitz near zero
with its exact constant term one; no asymptotic estimate is assumed. -/
theorem parabolicStepError_lipschitz {k : ℕ} (hk : 0<k) {H : ℂ[X]}
    (hH : H.eval 0≠0) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    ∃ r>0,∃ C>0,
      (∀ z∈ball 0 r,1+z^k*H.eval z≠0) ∧
      (∀ z∈ball 0 r,‖parabolicStepError k H A z-1‖≤C*‖z‖) := by
  intro A
  have hden : Continuous (fun z : ℂ =>1+z^k*H.eval z) :=
    continuous_const.add ((continuous_id.pow k).mul H.continuous)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ z in 𝓝 (0:ℂ),1+z^k*H.eval z≠0 from
      hden.continuousAt.eventually_ne (by simp [zero_pow hk.ne']))
  let J := parabolicStepError k H A
  have hJ : DifferentiableOn ℂ J (ball 0 r) := parabolicStepError_holomorphic _ _ hr'
  have r2 : 0<r/2 := by positivity
  have hs : closedBall (0:ℂ) (r/2)⊆ball 0 r := closedBall_subset_ball (by linarith)
  have hK := (isCompact_closedBall (0:ℂ) (r/2)).image_of_continuousOn (hJ.continuousOn.mono hs)
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let C := 2*max 1 M/(r/2)
  refine ⟨r/2,r2,C,by dsimp [C]; positivity,fun z hz=>hr' z (hs (ball_subset_closedBall hz)),?_⟩
  intro z hz
  have h := RayNormalFamily.osc (C:=max 1 M) (hJ.mono (ball_subset_ball (by linarith : r/2≤r)))
    (fun w hw=>(hM _ ⟨w,ball_subset_closedBall hw,rfl⟩).trans (le_max_right _ _)) hz
  have hJ0 : J 0=1 := parabolicStepError_zero hk hH
  rw [hJ0] at h
  simpa [C,J] using h


/-- Cauchy's estimate converts an actual reciprocal-cone decay
bound into summable derivative decay on higher half-planes. -/
theorem derivative_decay_of_halfPlane_bound {R s B : ℝ}
    (hR : 0<R) (hs : 0<s) (hB : 0<B) {e : ℂ→ℂ}
    (he : DifferentiableOn ℂ e (halfPlane R))
    (hdecay : ∀ w∈halfPlane R,‖e w‖≤B/w.re^s) :
    ∀ w∈halfPlane (2*R),‖deriv e w‖≤B*2^(s+1)/w.re^(s+1) := by
  intro w hw
  have hwr : 2*R<w.re := hw
  have hwr0 : 0<w.re := by linarith
  let r := w.re/2
  have hr : 0<r := by dsimp [r]; positivity
  have hsub : closedBall w r⊆halfPlane R := by
    intro z hz
    have hnorm := mem_closedBall_iff_norm.mp hz
    have h := Complex.abs_re_le_norm (z-w)
    simp only [Complex.sub_re] at h
    change R<z.re
    dsimp [r] at hnorm
    linarith [neg_le_abs (z.re-w.re)]
  have hhol := he.diffContOnCl_ball hsub
  have hbound : ∀ z∈sphere w r,‖e z‖≤B/r^s := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have h := Complex.abs_re_le_norm (z-w)
    simp only [Complex.sub_re] at h
    have hnorm := mem_closedBall_iff_norm.mp hz'
    have hre : r≤z.re := by dsimp [r] at *; linarith [neg_le_abs (z.re-w.re)]
    exact (hdecay z (hsub hz')).trans
      (div_le_div_of_nonneg_left hB.le (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hre hs.le))
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hhol hbound
  have heq : B/r^s/r=B*2^(s+1)/w.re^(s+1) := by
    rw [div_div,← Real.rpow_add_one hr.ne']
    dsimp [r]
    rw [Real.div_rpow hwr0.le (by norm_num : (0:ℝ)≤2),div_div_eq_mul_div]
  simpa only [heq] using hh

/-- A shifted positive p-series tail can be made arbitrarily small,
with its actual exponent s+1>1. -/
theorem small_secant_tail {s B R : ℝ} (hs : 0<s) (hB : 0<B) :
    ∃ R₀>max R 0,∃ a : ℕ→ℝ,Summable a ∧ (∀ n,0≤a n) ∧
      (∑' j,a j)<1/2 ∧
      ∀ n,a n=B/(R₀+(n:ℝ)/2)^(s+1) := by
  let b := fun n : ℕ=>B*2^(s+1)/(n:ℝ)^(s+1)
  have hb : Summable b := by
    have h := (Real.summable_one_div_nat_rpow.mpr (show 1<s+1 by linarith)).mul_left (B*2^(s+1))
    simpa [b,div_eq_mul_inv] using h
  have htail : Tendsto (fun N : ℕ=>∑' j,b (j+N)) atTop (𝓝 0) := tendsto_sum_nat_add b
  obtain ⟨N,hN,hN'⟩ := ((htail.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)).and
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop).eventually_gt_atTop (2*max R 0))).exists
  let R₀ := (N:ℝ)/2
  let a := fun j=>b (j+N)
  refine ⟨R₀,by dsimp [R₀]; linarith, a, (summable_nat_add_iff _).mpr hb,?_,hN,?_⟩
  · intro n
    dsimp [a,b]
    positivity
  · intro n
    have hsum : 0≤(n:ℝ)+N := by positivity
    dsimp [a,b,R₀]
    push_cast
    rw [show (N:ℝ)/2+(n:ℝ)/2=((n:ℝ)+N)/2 by ring,
      Real.div_rpow hsum (by norm_num : (0:ℝ)≤2),div_div_eq_mul_div]

/-- A genuine holomorphic approximate translation with inverse-power
error has a univalent exact Abel coordinate on a high right half-plane. -/
theorem exists_abel_of_inverse_power_error {R s B : ℝ}
    (hR : 0<R) (hs : 0<s) (hB : 0<B) {e : ℂ→ℂ}
    (he : DifferentiableOn ℂ e (halfPlane R))
    (hdecay : ∀ w∈halfPlane R,‖e w‖≤B/w.re^s) :
    let T : ℂ→ℂ := fun w=>w+1+e w
    ∃ R₀>R,∃ Φ : ℂ→ℂ,
      DifferentiableOn ℂ Φ (halfPlane R₀) ∧ InjOn Φ (halfPlane R₀) ∧
      MapsTo T (halfPlane R₀) (halfPlane R₀) ∧
      (∀ w∈halfPlane R₀,Φ (T w)=Φ w+1) ∧
      ∃ κ : ℝ,0≤κ ∧ κ<1 ∧ ∀ z∈halfPlane R₀,∀ w∈halfPlane R₀,
        ‖(Φ z-Φ w)-(z-w)‖≤κ*‖z-w‖ := by
  intro T
  let B' := B*2^(s+1)
  have hB' : 0<B' := by dsimp [B']; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*B) ^ s⁻¹)
  let R' := max (2*R) (L:ℝ)
  obtain ⟨R₀,hR₀,a,ha,ha0,has,hEq⟩ := small_secant_tail hs hB' (R:=R')
  have hR₀₂ : 2*R<R₀ := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hR₀)
  have hR₀₀ : 0<R₀ := lt_of_lt_of_le hR (by linarith)
  have hR'₁ : ((2*B)^s⁻¹)<R₀ := hL.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans hR₀.le))
  have hT : DifferentiableOn ℂ T (halfPlane R₀) := by
    apply ((differentiable_id.add (differentiable_const (1:ℂ))).differentiableOn).add
    exact he.mono (fun w hw=>show R<w.re from (show R<R₀ by linarith).trans hw)
  have hRe : ∀ w∈halfPlane R₀,w.re+1/2≤(T w).re := by
    intro w hw
    have hR₀w : R₀<w.re := hw
    have hwR : w∈halfPlane R := by change R<w.re; linarith
    have hw0 : 0<w.re := by linarith
    have hsmall : B/w.re^s<1/2 := by
      have hh := Real.rpow_lt_rpow (by positivity : 0≤((2*B)^s⁻¹)) (hR'₁.trans hR₀w) hs
      rw [Real.rpow_inv_rpow (by positivity : 0≤2*B) hs.ne'] at hh
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hw0 _)).mpr (by linarith)
    have h := (Complex.abs_re_le_norm (e w)).trans_lt ((hdecay w hwR).trans_lt hsmall)
    change w.re+1/2≤w.re+1+(e w).re
    linarith [(abs_lt.mp h).1]
  have hMap : MapsTo T (halfPlane R₀) (halfPlane R₀) := fun w hw=>by
    have h := hRe w hw
    change R₀ < (T w).re
    have hh : R₀<w.re := hw
    linarith
  have hsec (n : ℕ) (z w : ℂ)
      (hz : z∈halfPlane (R₀+(n:ℝ)/2)) (hw : w∈halfPlane (R₀+(n:ℝ)/2)) :
      ‖(T z-z)-(T w-w)‖≤a n*‖z-w‖ := by
    let V := halfPlane (R₀+(n:ℝ)/2)
    have hVR : V⊆halfPlane (2*R) := fun x hx=>by
      change 2*R<x.re
      have hh : R₀+(n:ℝ)/2<x.re := hx
      linarith [show (0:ℝ)≤n by positivity]
    have heV : DifferentiableOn ℂ e V := he.mono (fun x hx=>by
      have hh : 2*R<x.re := hVR hx
      exact show R<x.re from by linarith)
    have hder : ∀ x∈V,‖deriv e x‖≤a n := by
      intro x hx
      rw [hEq]
      apply (derivative_decay_of_halfPlane_bound hR hs hB he hdecay x (hVR hx)).trans
      have hpos : 0<R₀+(n:ℝ)/2 := by positivity
      exact div_le_div_of_nonneg_left hB'.le (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_le_rpow hpos.le (show R₀+(n:ℝ)/2≤x.re from hx.le) (by linarith))
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx=>(heV.differentiableAt ((halfPlane_open _).mem_nhds hx)))
      hder (halfPlane_convex _) hw hz
    have heq : (T z-z)-(T w-w)=e z-e w := by dsimp [T]; ring
    rwa [heq]
  have hstep (z : ℂ) (hz : z∈halfPlane R₀) :
      Tendsto (fun n : ℕ=>T (T^[n] z)-T^[n] z) atTop (𝓝 1) := by
    have hReLim : Tendsto (fun n : ℕ=>(T^[n] z).re) atTop atTop := by
      apply tendsto_atTop_mono
        (fun n=>iterate_real_growth hRe hz n)
      have ht := tendsto_natCast_atTop_atTop.atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
      simpa only [div_eq_mul_inv,one_mul,add_comm] using tendsto_atTop_add_const_right _ z.re ht
    have hpow := ((tendsto_rpow_atTop hs).comp hReLim)
    have hlim : Tendsto (fun n : ℕ=>B/((T^[n] z).re)^s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpow
    have heLim : Tendsto (fun n : ℕ=>‖e (T^[n] z)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _=>norm_nonneg _) (fun n=>hdecay _ (show R<(T^[n] z).re from
        (show R<R₀ by linarith).trans (hMap.iterate n hz))) hlim
    have h₀ := (tendsto_zero_iff_norm_tendsto_zero.mpr heLim).const_add (1:ℂ)
    refine (by simpa only [add_zero] using h₀ : Tendsto (fun n : ℕ=>1+e (T^[n] z)) atTop (𝓝 1)).congr fun n=>?_
    dsimp [T]; ring
  let z₀ : ℂ := ((R₀+1:ℝ):ℂ)
  have hz₀ : z₀∈halfPlane R₀ := by change R₀<z₀.re; simp [z₀]
  obtain ⟨Φ,hΦ,hInj,hΦ0,hConj,hlim,hDist⟩ :=
    exists_abel_coordinate_of_summable_secants hT hRe ha ha0 has hsec hstep hz₀
  refine ⟨R₀,by linarith,Φ,hΦ,hInj,hMap,hConj,2*(∑' j,a j),?_,by linarith,hDist⟩
  exact mul_nonneg (by norm_num) (tsum_nonneg ha0)


/-- Exact branch selection for the actual reciprocal return, by
continuous interpolation from identity. No asymptotic choice of a
root of unity and no monodromy hypothesis are used. -/
theorem reciprocalRoot_branch_return {k : ℕ} (hk : 0<k) {H : ℂ[X]} {A a : ℂ}
    (hA : A≠0) (ha : a^k=A) :
    let r := reciprocalRoot k a
    let F : ℂ→ℂ := fun z=>z+z^(k+1)*H.eval z
    ∃ R>0,∀ w∈halfPlane R,F (r w)≠0 ∧
      A/(F (r w))^k∈halfPlane 0 ∧ r (A/(F (r w))^k)=F (r w) := by
  intro r F
  have ha0 : a≠0 := by
    intro h
    rw [h,zero_pow hk.ne'] at ha
    exact hA ha.symm
  let v := fun z : ℂ =>z^k*H.eval z
  have hv : Continuous v := (continuous_id.pow k).mul H.continuous
  have hv0 : v 0=0 := by simp [v,zero_pow hk.ne']
  obtain ⟨δ,hδ,hvδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ z in 𝓝 (0:ℂ),‖v z‖<1/2 from by
      apply hv.norm.continuousAt.tendsto.eventually_lt_const
      rw [hv0,norm_zero]; norm_num)
  let D := (Icc 0 1 : Set ℝ) ×ˢ closedBall (0:ℂ) (δ/2)
  let J := fun p : ℝ × ℂ => -A*(p.1:ℂ)*H.eval p.2*
    (∑ i∈Finset.range k,(1+(p.1:ℂ)*v p.2)^i)/(1+(p.1:ℂ)*v p.2)^k
  have hden : ∀ p∈D,1+(p.1:ℂ)*v p.2≠0 := by
    intro p hp
    have hz : p.2∈ball 0 δ := closedBall_subset_ball (by linarith) hp.2
    have hnorm : ‖(p.1:ℂ)*v p.2‖<1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.1]
      have h := mul_le_of_le_one_left (norm_nonneg (v p.2)) hp.1.2
      linarith [hvδ p.2 hz]
    intro h
    have he : (p.1:ℂ)*v p.2= -1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hnorm
    linarith
  have hU : Continuous (fun p : ℝ × ℂ =>1+(p.1:ℂ)*v p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul (hv.comp continuous_snd))
  have hJ : ContinuousOn J D := by
    have hS : Continuous (fun p : ℝ × ℂ =>∑ i∈Finset.range k,(1+(p.1:ℂ)*v p.2)^i) :=
      continuous_finsetSum _ (fun i _=>hU.pow i)
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (H.continuous.comp continuous_snd)).mul hS).continuousOn.div (hU.pow k).continuousOn
      (fun p hp=>pow_ne_zero _ (hden p hp))
  have hK : IsCompact (J '' D) := (isCompact_Icc.prod (isCompact_closedBall 0 (δ/2))).image_of_continuousOn hJ
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨R₁,hR₁,hrsmall⟩ := reciprocalRoot_small hk a (by positivity : 0<δ/2)
  let R := max R₁ (M+1)
  refine ⟨R,hR₁.trans_le (le_max_left _ _),fun w hw=>?_⟩
  have hwRe : R<w.re := hw
  have hw0 : w≠0 := by
    intro h
    rw [h,Complex.zero_re] at hwRe
    linarith [le_max_left R₁ (M+1)]
  let z := r w
  have hz0 : z≠0 := reciprocalRoot_nonzero ha0 w
  have hzPow : z^k=A/w := by rw [show z=reciprocalRoot k a w from rfl,reciprocalRoot_pow hk a hw0,ha]
  have hzsmall : z∈closedBall 0 (δ/2) :=
    ball_subset_closedBall (mem_ball_zero_iff.mpr (hrsmall w (show R₁<w.re from (le_max_left _ _).trans_lt hwRe)))
  let p := fun t : ℝ =>z+z^(k+1)*(t:ℂ)*H.eval z
  let W := fun t : ℝ =>A/(p t)^k
  have hpC : Continuous p := by unfold p; fun_prop
  have hp0 : ∀ t∈(Icc 0 1 : Set ℝ),p t≠0 := by
    intro t ht
    have he : p t=z*(1+(t:ℂ)*v z) := by dsimp [p,v]; rw [pow_succ]; ring
    exact he.symm ▸ mul_ne_zero hz0 (hden (t,z) ⟨ht,hzsmall⟩)
  have hWc : ContinuousOn W (Icc 0 1) :=
    continuousOn_const.div (hpC.pow k).continuousOn (fun t ht=>pow_ne_zero _ (hp0 t ht))
  have hW (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : W t-w=J (t,z) := by
    have h := parabolicStepError_eq_reciprocal (k:=k) A (C (t:ℂ)*H) hz0
      (by simpa [v,mul_assoc,mul_left_comm,mul_comm] using hden (t,z) ⟨ht,hzsmall⟩)
    rw [show A/z^k=w by rw [hzPow]; field_simp] at h
    simpa [W,p,J,parabolicStepError,v, mul_assoc,mul_left_comm,mul_comm] using h
  have hWpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : W t∈halfPlane 0 := by
    have hb := hM (J (t,z)) ⟨(t,z),⟨ht,hzsmall⟩,rfl⟩
    rw [← hW t ht] at hb
    have hre := Complex.abs_re_le_norm (W t-w)
    rw [Complex.sub_re] at hre
    change 0<(W t).re
    linarith [neg_le_abs ((W t).re-w.re),le_max_right R₁ (M+1)]
  let p' := fun t=>r (W t)
  have hp'C : ContinuousOn p' (Icc (0:ℝ) 1) :=
    ((reciprocalRoot_holomorphic (k:=k) a (R:=0) le_rfl).continuousOn.comp hWc hWpos)
  have hpEq : ∀ t∈Icc (0:ℝ) 1,(p' t)^k=(p t)^k := by
    intro t ht
    have hWt : W t≠0 := div_ne_zero hA (pow_ne_zero _ (hp0 t ht))
    rw [show p' t=reciprocalRoot k a (W t) from rfl,reciprocalRoot_pow hk a hWt,ha]
    dsimp [W]
    field_simp
  have he0 : p' 0=p 0 := by
    have h0 : p 0=z := by simp [p]
    have hwid : W 0=w := by rw [show W 0=A/(p 0)^k from rfl,h0,hzPow]; field_simp
    change r (W 0)=p 0
    rw [hwid,h0]
  have he := eq_of_npow_eq hk isPreconnected_Icc hp'C hpC.continuousOn hpEq hp0
    (show (0:ℝ)∈Icc 0 1 by norm_num) he0
  have hp1 : p 1=F z := by simp [p,F]
  have h1 : (1:ℝ)∈Icc 0 1 := by norm_num
  refine ⟨by rw [← hp1]; exact hp0 1 h1,?_ ,?_⟩
  · rw [← hp1]
    exact hWpos 1 h1
  · rw [← hp1]
    exact he h1

/-- Actual reciprocal parabolic return admits a univalent holomorphic
Abel chart on each sufficiently high branch, including exact branch
selection and genuine conjugacy. -/
theorem actual_reciprocal_abel {k : ℕ} (hk : 0<k) {H : ℂ[X]}
    (hH : H.eval 0≠0) {a : ℂ} (ha : a^k= -1/((k:ℂ)*H.eval 0)) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    let r := reciprocalRoot k a
    let F : ℂ→ℂ := fun z=>z+z^(k+1)*H.eval z
    let T : ℂ→ℂ := fun w=>A/(F (r w))^k
    ∃ R>0,∃ Φ : ℂ→ℂ,
      DifferentiableOn ℂ Φ (halfPlane R) ∧ InjOn Φ (halfPlane R) ∧
      MapsTo T (halfPlane R) (halfPlane R) ∧
      (∀ w∈halfPlane R,r (T w)=F (r w) ∧ Φ (T w)=Φ w+1) ∧
      ∃ κ : ℝ,0≤κ ∧ κ<1 ∧ ∀ z∈halfPlane R,∀ w∈halfPlane R,
        ‖(Φ z-Φ w)-(z-w)‖≤κ*‖z-w‖ := by
  intro A r F T
  have hA : A≠0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (by exact_mod_cast hk.ne') hH)
  have ha0 : a≠0 := by
    intro h; rw [h,zero_pow hk.ne'] at ha; exact hA ha.symm
  obtain ⟨R₁,hR₁,hbranch⟩ := reciprocalRoot_branch_return (H:=H) hk hA ha
  obtain ⟨δ,hδ,C,hC,hden,hJbound⟩ := parabolicStepError_lipschitz hk hH
  obtain ⟨R₂,hR₂,hrsmall⟩ := reciprocalRoot_small hk a hδ
  let R := max R₁ R₂
  have hR : 0<R := hR₁.trans_le (le_max_left _ _)
  let e := fun w=>parabolicStepError k H A (r w)-1
  let s : ℝ := (k:ℝ)⁻¹
  have hs : 0<s := by dsimp [s]; positivity
  let B := C*‖a^k‖^s
  have hB : 0<B := mul_pos hC (Real.rpow_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero _ ha0)) _)
  have hrmap : MapsTo r (halfPlane R) (ball 0 δ) := fun w hw=>
    mem_ball_zero_iff.mpr (hrsmall w (show R₂<w.re from (le_max_right _ _).trans_lt hw))
  have he : DifferentiableOn ℂ e (halfPlane R) :=
    (((parabolicStepError_holomorphic H A hden).comp (reciprocalRoot_holomorphic a hR.le) hrmap).sub_const 1)
  have hdecay : ∀ w∈halfPlane R,‖e w‖≤B/w.re^s := by
    intro w hw
    have hre : 0<w.re := lt_trans hR (show R<w.re from hw)
    have hw0 : w≠0 := by intro h; rw [h,Complex.zero_re] at hre; exact hre.false
    have h := hJbound (r w) (hrmap hw)
    change ‖e w‖≤C*‖r w‖ at h
    refine h.trans ?_
    rw [show ‖r w‖=(‖a^k‖/‖w‖)^s from reciprocalRoot_norm hk a hw0,
      Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
    dsimp [B]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity : 0≤‖a^k‖^s) (Real.rpow_pos_of_pos hre _)
      (Real.rpow_le_rpow hre.le (Complex.re_le_norm w) hs.le)) hC.le
  have hEq : ∀ w∈halfPlane R,T w=w+1+e w := by
    intro w hw
    have hre : 0<w.re := lt_trans hR (show R<w.re from hw)
    have hw0 : w≠0 := by intro h; rw [h,Complex.zero_re] at hre; exact hre.false
    have hz0 : r w≠0 := reciprocalRoot_nonzero ha0 w
    have h := parabolicStepError_eq_reciprocal (k:=k) A H hz0 (hden (r w) (hrmap hw))
    have he' : A/(r w)^k=w := by
      rw [show r w=reciprocalRoot k a w from rfl,reciprocalRoot_pow hk a hw0,ha]
      change A/(A/w)=w
      field_simp [hA,hw0]
    change T w-A/(r w)^k=parabolicStepError k H A (r w) at h
    rw [he'] at h
    dsimp [e]
    linear_combination h
  obtain ⟨R₀,hR₀,Φ,hΦ,hInj,hMap,hConj,κ,hκ,hκ',hDist⟩ :=
    exists_abel_of_inverse_power_error hR hs hB he hdecay
  have hsub : halfPlane R₀⊆halfPlane R := fun w hw=>hR₀.trans hw
  have hsub₁ : halfPlane R₀⊆halfPlane R₁ := fun w hw=>
    show R₁<w.re from (le_max_left R₁ R₂).trans_lt (hsub hw)
  refine ⟨R₀,hR.trans hR₀,Φ,hΦ,hInj,?_,?_,κ,hκ,hκ',hDist⟩
  · intro w hw
    rw [hEq w (hsub hw)]
    exact hMap hw
  · intro w hw
    exact ⟨(hbranch w (hsub₁ hw)).2.2,by rw [hEq w (hsub hw)]; exact hConj w hw⟩

end GeneralMultibrot.ParabolicReciprocalAbel
