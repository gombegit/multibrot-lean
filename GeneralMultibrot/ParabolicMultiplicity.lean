/-
Actual exact-period parabolic multiplicity: local parameter roots and attracting
phase selection. No petal-count theorem or surgery assumed.
-/
module

public import GeneralMultibrot.NonrepellingClosure

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot.ParabolicMultiplicity

/-- Derivative of the actual orbit when both parameter and starting point move. -/
theorem hasDerivAt_double_moving_orbit (d n : ℕ) {u : ℂ} {C Z : ℂ→ℂ}
    {v w : ℂ} (hC : HasDerivAt C v u) (hZ : HasDerivAt Z w u) :
    HasDerivAt (fun t=>orbitPoint d (C t) (Z t) n)
      (parameterSlope d (C u) (Z u) n*v+cycleMultiplier d (C u) (Z u) n*w) u := by
  induction n with
  | zero => simpa using hZ
  | succ n ih =>
    have he : (fun t=>orbitPoint d (C t) (Z t) (n+1))=
        (fun t=>orbitPoint d (C t) (Z t) n)^d+C := by
      funext t
      simp only [orbitPoint_succ,Pi.pow_apply,Pi.add_apply]
    rw [he,parameterSlope_succ,cycleMultiplier_succ]
    convert (ih.pow d).add hC using 1; ring

/-- Along a positively scaled perturbation with strictly inward leading direction,
the multiplier stays strictly inside the unit disk for all sufficiently small scales. -/
theorem eventually_norm_one_add_scaled_lt_one {n : ℕ} (hn : 0<n) {A : ℝ→ℂ}
    (hA : ContinuousAt A 0) (hre : (A 0).re<0) :
    ∀ᶠ t : ℝ in 𝓝 0,0<t→‖1+(t:ℂ)^n*A t‖<1 := by
  let H := fun t : ℝ=>2*(A t).re+t^n*‖A t‖^2
  have hH : ContinuousAt H 0 :=
    (continuous_const.continuousAt.mul (continuous_re.continuousAt.comp hA)).add
      ((continuous_id.continuousAt.pow n).mul (hA.norm.pow 2))
  have hH0 : H 0<0 := by
    dsimp [H]
    rw [zero_pow hn.ne',zero_mul,add_zero]
    linarith
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0,H t<0 :=
    hH.preimage_mem_nhds (Iio_mem_nhds hH0)
  filter_upwards [hsmall] with t ht ht0
  have hpow : 0<t^n := pow_pos ht0 _
  have he : ‖1+(t:ℂ)^n*A t‖^2=1+t^n*H t := by
    rw [Complex.sq_norm,Complex.normSq_apply,← ofReal_pow]
    simp only [add_re,one_re,add_im,one_im,zero_add,mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
    unfold H
    rw [show ‖A t‖^2=(A t).re*(A t).re+(A t).im*(A t).im by
      rw [Complex.sq_norm,Complex.normSq_apply]]
    ring
  have hsq : ‖1+(t:ℂ)^n*A t‖^2<1 := by rw [he]; linarith [mul_neg_of_pos_of_neg hpow ht]
  nlinarith [norm_nonneg (1+(t:ℂ)^n*A t)]

/-- At order k≥3, two distinct k-th roots of one parameter have strictly inward
leading multiplier directions of order k−1. This is the elementary phase selection. -/
theorem exists_two_inward_phases {k : ℕ} (hk : 3≤k) {L : ℂ} (hL : L≠0) :
    ∃ b v : ℂ,b≠v ∧ b^k=v^k ∧ (b^(k-1)*L).re<0 ∧ (v^(k-1)*L).re<0 := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/(k:ℂ))
  have hp : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζ0 : ζ≠0 := hp.ne_zero (by omega)
  have hζ1 : ζ≠1 := by
    intro he
    have hh := hp.pow_eq_one_iff_dvd 1 |>.1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<k)) (Nat.le_of_dvd (by norm_num) hh)
  have hζm : ζ≠-1 := by
    intro he
    have hh := hp.pow_eq_one_iff_dvd 2 |>.1 (by rw [he];norm_num)
    exact (not_le_of_gt (by omega : 2<k)) (Nat.le_of_dvd (by norm_num) hh)
  have hnζ : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one (by omega)
  have hnormsq : Complex.normSq ζ=1 := by rw [Complex.normSq_eq_norm_sq,hnζ];norm_num
  have hζre : -1<ζ.re := by
    have hb := Complex.abs_re_le_norm ζ
    rw [hnζ] at hb
    have hle : -1≤ζ.re := by exact (abs_le.1 hb).1
    by_contra! hh
    have hre : ζ.re=-1 := le_antisymm hh hle
    have hi : ζ.im=0 := by
      rw [Complex.normSq_apply,hre] at hnormsq
      nlinarith
    apply hζm
    apply Complex.ext <;> simp [hre,hi]
  have hζrec : ζ⁻¹.re=ζ.re := by rw [Complex.inv_re,hnormsq,div_one]
  have hplus : 1+ζ≠0 := by
    intro he
    apply hζm
    linear_combination he
  let b := (-(1+ζ)/L)^(((k-1:ℕ):ℂ)⁻¹)
  have hb : b^(k-1)=-(1+ζ)/L := Complex.cpow_nat_inv_pow _ (by omega)
  have hb0 : b≠0 := by
    intro he
    rw [he,zero_pow (by omega : k-1≠0)] at hb
    exact div_ne_zero (neg_ne_zero.mpr hplus) hL hb.symm
  let v := ζ*b
  have hbL : b^(k-1)*L=-(1+ζ) := by rw [hb,div_mul_cancel₀ _ hL]
  have hζpow : ζ^(k-1)=ζ⁻¹ := by
    apply (mul_right_cancel₀ hζ0)
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤k),hp.pow_eq_one,inv_mul_cancel₀ hζ0]
  have hvL : v^(k-1)*L=-(1+ζ⁻¹) := by
    dsimp only [v]
    rw [mul_pow,hζpow,mul_assoc,hbL]
    field_simp [hζ0]; ring
  refine ⟨b,v,?_,?_,?_,?_⟩
  · intro he
    apply hζ1
    apply mul_right_cancel₀ hb0
    simpa [v] using he.symm
  · rw [show v=ζ*b from rfl,mul_pow,hp.pow_eq_one,one_mul]
  · rw [hbL,neg_re,add_re,one_re]
    linarith
  · rw [hvL,neg_re,add_re,one_re,hζrec]
    linarith

/-- Exact positive period persists under simultaneous continuous motion of both coordinates. -/
theorem exact_period_eventually {d p : ℕ} {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    {ι : Type*} {l : Filter ι} {C Z : ι→ℂ}
    (hC : Tendsto C l (𝓝 c)) (hZ : Tendsto Z l (𝓝 z))
    (hfix : ∀ᶠ u in l,orbitPoint d (C u) (Z u) p=Z u) :
    ∀ᶠ u in l,ExactPeriodicPoint d (C u) (Z u) p := by
  have hpair := hC.prodMk_nhds hZ
  have hdifferent : ∀ᶠ u in l,∀ i∈Finset.range p,i≠0 → orbitPoint d (C u) (Z u) i≠Z u := by
    refine (Filter.eventually_all_finset (Finset.range p)).2 ?_
    intro i hi
    by_cases hi0 : i=0
    · exact Eventually.of_forall (fun _ hne=>False.elim (hne hi0))
    have hneq : orbitPoint d c z i≠z := by
      intro he
      have hmin := (show IsPeriodicPt (criticalIter d c) i z from he).minimalPeriod_le (Nat.pos_of_ne_zero hi0)
      rw [hz.2] at hmin
      exact (not_le_of_gt (Finset.mem_range.1 hi)) hmin
    have hlim : Tendsto (fun u=>orbitPoint d (C u) (Z u) i) l
        (𝓝 (orbitPoint d c z i)) :=
      (continuous_orbitPoint_joint d i).continuousAt.tendsto.comp hpair
    have h := (hlim.sub hZ).eventually_ne (sub_ne_zero.mpr hneq)
    exact h.mono fun _ hne _=>sub_ne_zero.mp hne
  filter_upwards [hfix,hdifferent] with u hu hdif
  have hp : IsPeriodicPt (criticalIter d (C u)) p (Z u) := hu
  have hminpos := hp.minimalPeriod_pos hz.1
  have hminle := hp.minimalPeriod_le hz.1
  refine ⟨hz.1,le_antisymm hminle ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  exact hdif _ (Finset.mem_range.2 hlt') (Nat.ne_of_gt hminpos)
    (iterate_minimalPeriod (f := criticalIter d (C u)) (x:=Z u))

/-- Two distinct nearby phase points cannot belong to the same exact p-cycle.
Only the actual finite separation of the original cycle is needed. -/
theorem nearby_phase_ne_of_same_orbit {d p : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) {ι : Type*} {l : Filter ι} {C X Y : ι→ℂ}
    (hC : Tendsto C l (𝓝 c)) (hX : Tendsto X l (𝓝 z)) (hY : Tendsto Y l (𝓝 z)) :
    ∀ᶠ u in l,PeriodicPointOfPeriod d (C u) (X u) p →
      (∃ i : ℕ,orbitPoint d (C u) (X u) i=Y u) → X u=Y u := by
  have hpair := hC.prodMk_nhds hX
  have hdifferent : ∀ᶠ u in l,∀ i∈Finset.range p,i≠0 → orbitPoint d (C u) (X u) i≠Y u := by
    refine (Filter.eventually_all_finset (Finset.range p)).2 ?_
    intro i hi
    by_cases hi0 : i=0
    · exact Eventually.of_forall (fun _ hne=>False.elim (hne hi0))
    have hneq : orbitPoint d c z i≠z := by
      intro he
      have hmin := (show IsPeriodicPt (criticalIter d c) i z from he).minimalPeriod_le (Nat.pos_of_ne_zero hi0)
      rw [hz.2] at hmin
      exact (not_le_of_gt (Finset.mem_range.1 hi)) hmin
    have hlim : Tendsto (fun u=>orbitPoint d (C u) (X u) i) l
        (𝓝 (orbitPoint d c z i)) :=
      (continuous_orbitPoint_joint d i).continuousAt.tendsto.comp hpair
    exact ((hlim.sub hY).eventually_ne (sub_ne_zero.mpr hneq)).mono fun _ hne _=>sub_ne_zero.mp hne
  filter_upwards [hdifferent] with u hu hp horbit
  obtain ⟨i,hi⟩ := horbit
  have hmod : orbitPoint d (C u) (X u) (i%p)=Y u :=
    ((show IsPeriodicPt (criticalIter d (C u)) p (X u) from hp.2).iterate_mod_apply i).trans hi
  have hzero : i%p=0 := by
    by_contra hne
    exact hu _ (Finset.mem_range.2 (Nat.mod_lt _ hz.1)) hne hmod
  rw [hzero,orbitPoint_zero] at hmod
  exact hmod


/-- A local analytic parameter branch through a multiplier-one exact cycle cannot
have vanishing order at least three, since then two distinct nearby points of
the same parameter and exact period are both attracting. -/
theorem parameter_branch_order_not_ge_three {d p k : ℕ} (hd : 2≤d) (hk : 3≤k)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1)
    {χ : ℂ→ℂ} (_hχ0 : χ z=c) (hχ : AnalyticAt ℂ χ z)
    (hfix : ∀ᶠ w in 𝓝 z,orbitPoint d (χ w) w p=w)
    (horder : analyticOrderAt (fun w=>χ w-c) z=(k:ℕ∞)) : False := by
  have hSlope := LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm
  let U := {w : ℂ | orbitPoint d (χ w) w p=w}
  obtain ⟨r,ψ,hr,hψ0,hψd,hψa,hmap,hinj,hpower⟩ :=
    exists_local_root_chart (by omega : 0<k) (hχ.sub analyticAt_const) horder (U:=U) hfix
  let C : ℂ→ℂ := fun u=>c+u^k
  have hCχ (u : ℂ) (hu : u∈ball 0 r) : C u=χ (ψ u) := by
    have he := hpower u hu
    change χ (ψ u)-c=u^k at he
    dsimp [C]
    linear_combination -he
  have hper (u : ℂ) (hu : u∈ball 0 r) : orbitPoint d (C u) (ψ u) p=ψ u := by
    rw [hCχ u hu]
    exact hmap hu
  have hCa : ∀ u : ℂ,AnalyticAt ℂ C u := fun u=>analyticAt_const.fun_add (analyticAt_id.pow k)
  have hψa0 : AnalyticAt ℂ ψ 0 := hψa 0 (mem_ball_self hr)
  have hderEq (u : ℂ) (hu : u∈ball 0 r) :
      parameterSlope d (C u) (ψ u) p*((k:ℂ)*u^(k-1))+
        cycleMultiplier d (C u) (ψ u) p*deriv ψ u=deriv ψ u := by
    have hCd : HasDerivAt C ((k:ℂ)*u^(k-1)) u := by
      exact (hasDerivAt_pow k u).const_add c
    have hD := hasDerivAt_double_moving_orbit d p hCd (hψa u hu).differentiableAt.hasDerivAt
    have heq : (fun w=>orbitPoint d (C w) (ψ w) p)=ᶠ[𝓝 u] ψ := by
      filter_upwards [isOpen_ball.mem_nhds hu] with w hw
      exact hper w hw
    exact hD.unique ((hψa u hu).differentiableAt.hasDerivAt.congr_of_eventuallyEq heq)
  let L : ℂ→ℂ := fun u=>-(parameterSlope d (C u) (ψ u) p*(k:ℂ))/deriv ψ u
  have hC0 : C 0=c := by simp [C,zero_pow (by omega : k≠0)]
  have hL : ContinuousAt L 0 := by
    have hpair : ContinuousAt (fun u : ℂ=>(C u,ψ u)) 0 :=
      (hCa 0).continuousAt.prodMk hψa0.continuousAt
    have hnum := (((continuous_parameterSlope_joint d p).continuousAt.comp hpair).mul
      (continuous_const.continuousAt (x:=(0:ℂ)) : ContinuousAt (fun _ : ℂ=>(k:ℂ)) 0)).neg
    exact hnum.div hψa0.deriv.continuousAt hψd
  have hL0 : L 0≠0 := by
    dsimp only [L]
    rw [hC0,hψ0]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hSlope (Nat.cast_ne_zero.mpr (by omega)))) hψd
  have hnear : ∀ᶠ u in 𝓝 (0:ℂ), u∈ball 0 r ∧ deriv ψ u≠0 :=
    Filter.Eventually.and (ball_mem_nhds (0:ℂ) hr)
      (hψa0.deriv.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hψd))
  have heq : ∀ᶠ u in 𝓝 (0:ℂ),
      cycleMultiplier d (C u) (ψ u) p=1+u^(k-1)*L u := by
    filter_upwards [hnear] with u hu
    have he := hderEq u hu.1
    unfold L
    field_simp [hu.2]
    linear_combination he
  obtain ⟨b,v,hbv,hpowers,hbre,hvre⟩ := exists_two_inward_phases hk hL0
  let B : ℝ→ℂ := fun t=>b*(t:ℂ)
  let V : ℝ→ℂ := fun t=>v*(t:ℂ)
  have hB : Continuous B := by unfold B;fun_prop
  have hV : Continuous V := by unfold V;fun_prop
  have hB0 : B 0=0 := by simp [B]
  have hV0 : V 0=0 := by simp [V]
  have hBt : Tendsto B (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by rw [← hB0];exact hB.tendsto _
  have hVt : Tendsto V (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by rw [← hV0];exact hV.tendsto _
  have hCBV (t : ℝ) : C (B t)=C (V t) := by
    dsimp [C,B,V];rw [mul_pow,mul_pow,hpowers]
  let X : ℝ→ℂ := ψ ∘ B
  let Y : ℝ→ℂ := ψ ∘ V
  let P : ℝ→ℂ := C ∘ B
  have hXt : Tendsto X (𝓝 (0:ℝ)) (𝓝 z) := by rw [← hψ0];exact hψa0.continuousAt.tendsto.comp hBt
  have hYt : Tendsto Y (𝓝 (0:ℝ)) (𝓝 z) := by rw [← hψ0];exact hψa0.continuousAt.tendsto.comp hVt
  have hPt : Tendsto P (𝓝 (0:ℝ)) (𝓝 c) := by rw [← hC0];exact (hCa 0).continuousAt.tendsto.comp hBt
  have hXper : ∀ᶠ t in 𝓝 (0:ℝ),orbitPoint d (P t) (X t) p=X t := by
    filter_upwards [hBt.eventually (ball_mem_nhds _ hr)] with t ht
    exact hper (B t) ht
  have hYper : ∀ᶠ t in 𝓝 (0:ℝ),orbitPoint d (P t) (Y t) p=Y t := by
    filter_upwards [hVt.eventually (ball_mem_nhds _ hr)] with t ht
    change orbitPoint d (C (B t)) (ψ (V t)) p=ψ (V t)
    rw [hCBV]
    exact hper (V t) ht
  have hXe := exact_period_eventually hz hPt hXt hXper
  have hYe := exact_period_eventually hz hPt hYt hYper
  let A₁ : ℝ→ℂ := fun t=>b^(k-1)*L (B t)
  let A₂ : ℝ→ℂ := fun t=>v^(k-1)*L (V t)
  have hAc₁ : ContinuousAt A₁ 0 := continuous_const.continuousAt.mul (hL.comp_of_eq hB.continuousAt hB0)
  have hAc₂ : ContinuousAt A₂ 0 := continuous_const.continuousAt.mul (hL.comp_of_eq hV.continuousAt hV0)
  have hAre₁ : (A₁ 0).re<0 := by simpa [A₁,hB0] using hbre
  have hAre₂ : (A₂ 0).re<0 := by simpa [A₂,hV0] using hvre
  have hsmall₁ := eventually_norm_one_add_scaled_lt_one (by omega : 0<k-1) hAc₁ hAre₁
  have hsmall₂ := eventually_norm_one_add_scaled_lt_one (by omega : 0<k-1) hAc₂ hAre₂
  have hXm : ∀ᶠ t : ℝ in 𝓝 0,0<t→‖cycleMultiplier d (P t) (X t) p‖<1 := by
    filter_upwards [hBt.eventually heq,hsmall₁] with t ht hs ht0
    change ‖cycleMultiplier d (C (B t)) (ψ (B t)) p‖<1
    rw [ht]
    convert hs ht0 using 2
    dsimp [B,A₁]
    rw [mul_pow]
    ring
  have hYm : ∀ᶠ t : ℝ in 𝓝 0,0<t→‖cycleMultiplier d (P t) (Y t) p‖<1 := by
    filter_upwards [hVt.eventually heq,hsmall₂] with t ht hs ht0
    change ‖cycleMultiplier d (C (B t)) (ψ (V t)) p‖<1
    rw [hCBV,ht]
    convert hs ht0 using 2
    dsimp [V,A₂]
    rw [mul_pow]
    ring
  have hsep := nearby_phase_ne_of_same_orbit hz hPt hXt hYt
  have hcontr : ∀ᶠ t : ℝ in 𝓝 0,0<t→False := by
    filter_upwards [hXe,hYe,hXm,hYm,hsep,hBt.eventually (ball_mem_nhds _ hr),
      hVt.eventually (ball_mem_nhds _ hr)] with t hxe hye hxm hym hsep hbound₁ hbound₂ ht0
    have horbit := attracting_cycles_same_orbit hd hxe.periodic hye.periodic (hxm ht0) (hym ht0)
    have he : ψ (B t)=ψ (V t) := hsep hxe.periodic horbit
    have hvb := hinj hbound₁ hbound₂ he
    change b*(t:ℂ)=v*(t:ℂ) at hvb
    exact hbv (mul_right_cancel₀ (ofReal_ne_zero.mpr ht0.ne') hvb)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.1 hcontr
  exact hball (δ/2) (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg (by positivity)];linarith))
    (by positivity)


/-- The analytic parameter graph through any actual exact multiplier-one cycle
has precisely quadratic ramification order. -/
theorem parabolic_parameter_branch_order_two {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1)
    {χ : ℂ→ℂ} (hχ0 : χ z=c) (hχ : AnalyticAt ℂ χ z)
    (hfix : ∀ᶠ w in 𝓝 z,orbitPoint d (χ w) w p=w) :
    analyticOrderAt (fun w=>χ w-c) z=2 := by
  have hSlope := LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm
  have hD := hasDerivAt_double_moving_orbit d p hχ.differentiableAt.hasDerivAt (hasDerivAt_id' z)
  have he := hD.unique ((hasDerivAt_id' z).congr_of_eventuallyEq hfix)
  rw [hχ0,hm] at he
  have hzder : deriv χ z=0 := (mul_eq_zero.1 (by linear_combination he :
    parameterSlope d c z p*deriv χ z=0)).resolve_left hSlope
  let f := fun w=>χ w-c
  have hf : AnalyticAt ℂ f z := hχ.sub analyticAt_const
  have hf0 : f z=0 := by simp [f,hχ0]
  have hnt : analyticOrderAt f z≠⊤ := by
    intro h
    have hconst := analyticOrderAt_eq_top.mp h
    have hmem : {w : ℂ | (criticalIter d c)^[p] w=w}∈𝓝 z := by
      filter_upwards [hconst,hfix] with w hw hwfix
      have hwc : χ w=c := sub_eq_zero.mp hw
      simpa only [hwc,orbitPoint] using hwfix
    have hfin := RationalRayLanding.finite_fixed_iterate hd c hz.1
    exact (infinite_of_mem_nhds z hmem) hfin
  let k := (analyticOrderAt f z).toNat
  have hk : (k:ℕ∞)=analyticOrderAt f z := ENat.natCast_toNat_eq_self.2 hnt
  have horder : analyticOrderAt (fun w=>χ w-c) z=(k:ℕ∞) := hk.symm
  have hderOrder := hχ.analyticOrderAt_deriv_add_one
  rw [hχ0,horder] at hderOrder
  have hderNt : analyticOrderAt (deriv χ) z≠⊤ := by
    intro h
    rw [h,top_add] at hderOrder
    exact (ENat.natCast_ne_top k) hderOrder.symm
  let j := (analyticOrderAt (deriv χ) z).toNat
  have hj : (j:ℕ∞)=analyticOrderAt (deriv χ) z := ENat.natCast_toNat_eq_self.2 hderNt
  have hj0 : j≠0 := by
    intro h
    have hz' : analyticOrderAt (deriv χ) z=0 := by rw [← hj,h];rfl
    exact (hχ.deriv.analyticOrderAt_ne_zero.2 hzder) hz'
  rw [← hj,← Nat.cast_succ] at hderOrder
  have hjk : j+1=k := ENat.natCast_inj.mp hderOrder
  have hk2 : 2≤k := by omega
  have hk3 : ¬3≤k := fun hk3=>parameter_branch_order_not_ge_three hd hk3 hz hm hχ0 hχ hfix horder
  have hk' : k=2 := by omega
  rw [horder,hk']
  rfl

/-- Genuine parabolic point: existence of an analytic local parameter coordinate
of exact ramification two, without assuming one-petal geometry. -/
theorem exists_quadratic_parabolic_parameter_branch {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    ∃ χ : ℂ→ℂ,χ z=c ∧ AnalyticAt ℂ χ z ∧
      (∀ᶠ w in 𝓝 z,orbitPoint d (χ w) w p=w) ∧
      analyticOrderAt (fun w=>χ w-c) z=2 := by
  obtain ⟨χ,hχ0,hχ,hfix⟩ := NonrepellingClosure.exists_analytic_parameter_branch_of_transverse hz.periodic.2
    (LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm)
  exact ⟨χ,hχ0,hχ,hfix,parabolic_parameter_branch_order_two hd hz hm hχ0 hχ hfix⟩


/-- Exact polynomial divided difference between the two parameter orbits.
Unlike a quotient, it is defined even when the parameters agree. -/
noncomputable def orbitParameterDifference (d : ℕ) (c a z : ℂ) : ℕ→ℂ
  | 0 => 0
  | n+1 => orbitParameterDifference d c a z n*
      (∑ j∈Finset.range d,(orbitPoint d c z n)^j*(orbitPoint d a z n)^(d-1-j))+1

theorem orbitPoint_parameter_difference (d n : ℕ) (c a z : ℂ) :
    orbitPoint d c z n-orbitPoint d a z n=(c-a)*orbitParameterDifference d c a z n := by
  induction n with
  | zero => simp [orbitParameterDifference]
  | succ n ih =>
    rw [orbitPoint_succ,orbitPoint_succ,orbitParameterDifference]
    have h := geom_sum₂_mul (orbitPoint d c z n) (orbitPoint d a z n) d
    rw [ih] at h
    linear_combination -h

/-- At equal parameters the divided difference is exactly the parameter derivative. -/
theorem orbitParameterDifference_diag (d n : ℕ) (c z : ℂ) :
    orbitParameterDifference d c c z n=parameterSlope d c z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbitParameterDifference,ih,parameterSlope_succ]
    have hsum : (∑ j∈Finset.range d,(orbitPoint d c z n)^j*(orbitPoint d c z n)^(d-1-j))=
        (d:ℂ)*(orbitPoint d c z n)^(d-1) := by
      calc
        _ = ∑ _j∈Finset.range d,(orbitPoint d c z n)^(d-1) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjd := Finset.mem_range.1 hj
          rw [← pow_add,Nat.add_sub_of_le (by omega : j≤d-1)]
        _ = _ := by simp
    rw [hsum]
    ring

theorem analyticAt_orbitParameterDifference_branch (d n : ℕ) (c : ℂ)
    {z : ℂ} {χ : ℂ→ℂ} (hχ : AnalyticAt ℂ χ z) :
    AnalyticAt ℂ (fun w=>orbitParameterDifference d c (χ w) w n) z := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun w=>orbitPoint d c w n) z :=
      AnalyticAt.comp (f:=fun w : ℂ=>(c,w)) (analyticAt_orbitPoint_joint d n (c,z))
        (analyticAt_const.prod analyticAt_id)
    have hb : AnalyticAt ℂ (fun w=>orbitPoint d (χ w) w n) z :=
      AnalyticAt.comp (f:=fun w=>(χ w,w)) (analyticAt_orbitPoint_joint d n (χ z,z))
        (hχ.prod analyticAt_id)
    change AnalyticAt ℂ (fun w=>orbitParameterDifference d c (χ w) w n*
      (∑ j∈Finset.range d,(orbitPoint d c w n)^j*(orbitPoint d (χ w) w n)^(d-1-j))+1) z
    exact (ih.fun_mul (Finset.analyticAt_fun_sum _ fun j _=>(ha.pow j).fun_mul (hb.pow _))).fun_add
      analyticAt_const

/-- Actual honest one-petal multiplicity: the germ f_c^p(w)-w has exact order two,
not merely quadratic parameter-graph ramification. -/
theorem actual_parabolic_return_order_two {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    analyticOrderAt (fun w=>orbitPoint d c w p-w) z=2 := by
  obtain ⟨χ,hχ0,hχ,hfix,horder⟩ := exists_quadratic_parabolic_parameter_branch hd hz hm
  let A : ℂ→ℂ := fun w=>orbitParameterDifference d c (χ w) w p
  have hA : AnalyticAt ℂ A z := analyticAt_orbitParameterDifference_branch d p c hχ
  have hA0 : A z≠0 := by
    dsimp [A]
    rw [hχ0,orbitParameterDifference_diag]
    exact LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm
  have hfac : (fun w=>orbitPoint d c w p-w)=ᶠ[𝓝 z] (fun w=>(χ w-c)*(-A w)) := by
    filter_upwards [hfix] with w hw
    have he := orbitPoint_parameter_difference d p c (χ w) w
    rw [hw] at he
    dsimp [A]
    linear_combination he
  rw [analyticOrderAt_congr hfac]
  have hχc : AnalyticAt ℂ (fun w=>χ w-c) z := hχ.sub analyticAt_const
  have hmul := analyticOrderAt_mul hχc hA.neg
  change analyticOrderAt (fun w=>(χ w-c)*(-A w)) z=
    analyticOrderAt (fun w=>χ w-c) z+analyticOrderAt (fun w=>-A w) z at hmul
  rw [hmul,horder]
  change (2:ℕ∞)+analyticOrderAt (-A) z=2
  rw [hA.neg.analyticOrderAt_eq_zero.2 (neg_ne_zero.mpr hA0),add_zero]

/-- Equivalently the physical second derivative of the actual return at the
parabolic point is nonzero. -/
theorem actual_parabolic_return_second_derivative_ne_zero {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    deriv (fun w=>cycleMultiplier d c w p) z≠0 := by
  let f := fun w=>orbitPoint d c w p-w
  have hf : AnalyticAt ℂ f z :=
    (AnalyticAt.comp (f:=fun w : ℂ=>(c,w)) (analyticAt_orbitPoint_joint d p (c,z))
      (analyticAt_const.prod analyticAt_id)).sub analyticAt_id
  have horder : analyticOrderAt f z=(1:ℕ)+1 := actual_parabolic_return_order_two hd hz hm
  have hderorder := analyticOrderAt_deriv_of_pos hf horder
  have hder2order : analyticOrderAt (deriv (deriv f)) z=0 :=
    analyticOrderAt_deriv_of_pos hf.deriv (show analyticOrderAt (deriv f) z=(0:ℕ)+1 from hderorder)
  have hne := hf.deriv.deriv.analyticOrderAt_eq_zero.mp hder2order
  have he : deriv f=fun w=>cycleMultiplier d c w p-1 := by
    funext w
    exact ((hasDerivAt_orbitPoint d c w p).sub (hasDerivAt_id' w)).deriv
  rw [he] at hne
  simpa only [deriv_sub_const] using hne

end GeneralMultibrot.ParabolicMultiplicity
