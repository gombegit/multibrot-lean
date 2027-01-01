/-
Actual satellite petal multiplicity q+1 for an exact period-p unicritical orbit
with primitive q-th-root multiplier, q≥2. Resonance and the strict attracting
phase count eliminate every higher petal multiple.
-/
module

public import GeneralMultibrot.SatelliteMultiplicity
public import GeneralMultibrot.SatellitePhaseCount
public import GeneralMultibrot.UnboundedSatelliteDescent

@[expose] public section

open Set Filter Topology Metric Function Complex Polynomial
open scoped BigOperators

namespace GeneralMultibrot.SatelliteMultiplicity
open GeneralMultibrot.UnboundedSatelliteBifurcation

/-- Actual divisor of the satellite displacement has positive finite analytic order. -/
theorem satellite_factor_positive_finite_order {d p q : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hq : 0<q)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ j : ℕ,0<j ∧ analyticOrderAt (displacementFactor d (p*q) c z) 0=(j:ℕ∞) := by
  let G := displacementFactor d (p*q) c z
  have hG : AnalyticAt ℂ G 0 := analyticAt_displacementFactor d (p*q) c z 0
  have hG0 : G 0=0 := by
    unfold G displacementFactor
    rw [add_zero,orbitInitialDifference_diag,cycleMultiplier_multiple hz.periodic,hμ.pow_eq_one,sub_self]
  have hpq : 0<p*q := Nat.mul_pos hz.1 hq
  have hfix : PeriodicPointOfPeriod d c z (p*q) :=
    ⟨hpq,by simpa only [orbitPoint,Function.iterate_mul] using
      Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hz.periodic.2) q⟩
  have hnt : analyticOrderAt G 0≠⊤ := by
    intro he
    have heq := analyticOrderAt_eq_top.mp he
    let S := {w : ℂ | (criticalIter d c)^[p*q] w=w}
    have hs : S.Finite := RationalRayLanding.finite_fixed_iterate hd c hpq
    let g : ℂ→ℂ := fun w=>z+w
    have hs' := hs.preimage (f:=g) (show InjOn g (g ⁻¹' S) from
      fun x _ y _ e=>add_left_cancel e)
    have hev : g ⁻¹' S∈𝓝 (0:ℂ) := by
      filter_upwards [heq] with w hw
      have h := centeredReturn_factor hfix w
      change G w=0 at hw
      change centeredReturn d (p*q) c z w=w+w*G w at h
      rw [hw,mul_zero,add_zero] at h
      change orbitPoint d c (z+w) (p*q)-z=w at h
      change orbitPoint d c (z+w) (p*q)=z+w
      linear_combination h
    exact (infinite_of_mem_nhds 0 hev) hs'
  let j := (analyticOrderAt G 0).toNat
  have hj : (j:ℕ∞)=analyticOrderAt G 0 := ENat.natCast_toNat_eq_self.2 hnt
  have hj0 : 0<j := by
    by_contra! h
    have hjz : j=0 := by omega
    have hGorder : analyticOrderAt G 0=0 := by rw [← hj,hjz];rfl
    exact hG.analyticOrderAt_ne_zero.2 hG0 hGorder
  exact ⟨j,hj0,hj.symm⟩

/-- Evaluation of the polynomial after iterated ordinary differentiation. -/
theorem iteratedDeriv_polynomial_eval (P : Polynomial ℂ) (n : ℕ) :
    deriv^[n] (fun w=>P.eval w)=fun w=>(Polynomial.derivative^[n] P).eval w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext w
    exact Polynomial.deriv _

theorem iteratedDeriv_polynomial_eval_zero (P : Polynomial ℂ) (n : ℕ) :
    deriv^[n] (fun w=>P.eval w) 0=(n.factorial:ℂ)*P.coeff n := by
  rw [iteratedDeriv_polynomial_eval]
  change (Polynomial.derivative^[n] P).eval 0=_
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self,nsmul_eq_mul]

/-- Analytic order equals the first nonzero coefficient of the actual polynomial. -/
theorem polynomial_coeff_of_analytic_order {P : Polynomial ℂ} {k : ℕ}
    (hk : analyticOrderAt (fun w=>P.eval w) 0=(k:ℕ∞)) :
    (∀ i<k,P.coeff i=0) ∧ P.coeff k≠0 := by
  have ha : AnalyticAt ℂ (fun w=>P.eval w) 0 := by
    rw [show (fun w=>P.eval w)=(fun w=>∑ i∈Finset.range (P.natDegree+1),P.coeff i*w^i) from
      funext (fun w=>eval_eq_sum_range (p:=P) w)]
    exact Finset.analyticAt_fun_sum _ fun i _=>analyticAt_const.fun_mul (analyticAt_id.pow i)
  constructor
  · intro i hi
    have ho := analyticOrderAt_iterated_deriv (k:=i) (f:=fun w=>P.eval w) (z₀:=(0:ℂ))
      hk.symm hi.le
    have ho0 : analyticOrderAt (deriv^[i] fun w=>P.eval w) 0≠0 := by
      rw [ho]
      exact_mod_cast (by omega : k-i≠0)
    have he := (ha.iterated_deriv i).analyticOrderAt_ne_zero.mp ho0
    rw [iteratedDeriv_polynomial_eval_zero] at he
    exact (mul_eq_zero.1 he).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  · have ho := analyticOrderAt_iterated_deriv (k:=k) (f:=fun w=>P.eval w) (z₀:=(0:ℂ)) hk.symm le_rfl
    rw [Nat.sub_self] at ho
    have he := (ha.iterated_deriv k).analyticOrderAt_eq_zero.mp ho
    rw [iteratedDeriv_polynomial_eval_zero] at he
    exact fun h=>he (by rw [h,mul_zero])

/-- Transfer the exact displacement factor order to the polynomial's moved coefficients. -/
theorem satellite_factor_order_coefficients {d p q j : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hq : 0<q) (hj : 0<j)
    (horder : analyticOrderAt (displacementFactor d (p*q) c z) 0=(j:ℕ∞)) :
    (∀ i : ℕ, 2 ≤ i → i ≤ j → (movedPolynomial d (p * q) c z).coeff i = 0) ∧
      (movedPolynomial d (p*q) c z).coeff (j+1)≠0 := by
  have hfix : PeriodicPointOfPeriod d c z (p*q) :=
    ⟨Nat.mul_pos hz.1 hq,by simpa only [orbitPoint,Function.iterate_mul] using
      Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hz.periodic.2) q⟩
  let P : Polynomial ℂ := movedPolynomial d (p*q) c z-X
  have he : (fun w=>P.eval w)=fun w=>w*displacementFactor d (p*q) c z w := by
    funext w
    have h := centeredReturn_factor hfix w
    change orbitPoint d c (z+w) (p*q)-z=w+w*displacementFactor d (p*q) c z w at h
    unfold P
    rw [eval_sub,eval_X,movedPolynomial_eval]
    linear_combination h
  have ho : analyticOrderAt (fun w=>P.eval w) 0=((j+1:ℕ):ℕ∞) := by
    rw [he]
    change analyticOrderAt (id*displacementFactor d (p*q) c z) 0=_
    rw [analyticOrderAt_mul analyticAt_id (analyticAt_displacementFactor d (p*q) c z 0),
      analyticOrderAt_id,horder,Nat.cast_succ,add_comm]
  obtain ⟨hl,hh⟩ := polynomial_coeff_of_analytic_order ho
  constructor
  · intro i hi hij
    have h := hl i (by omega)
    dsimp only [P] at h
    rw [Polynomial.coeff_sub, coeff_X_of_ne_one (by omega),sub_zero] at h
    exact h
  · dsimp only [P] at hh
    rw [Polynomial.coeff_sub, coeff_X_of_ne_one (by omega),sub_zero] at hh
    exact hh


/-- Actual satellite: the primitive multiplier of order q implies that the centered
fixed-point displacement divided by its coordinate has exactly order q.
Thus the physical displacement has order q+1, not any higher multiple. -/
theorem actual_satellite_factor_order {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    analyticOrderAt (displacementFactor d (p*q) c z) 0=(q:ℕ∞) := by
  classical
  have hm0 : cycleMultiplier d c z p≠0 := hμ.ne_zero (by omega)
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro he
    have hh := (hμ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) hh)
  have hunit := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  obtain ⟨j,hj,horder⟩ := satellite_factor_positive_finite_order hd hz (by omega) hμ
  have hdiv := satellite_factor_order_resonant hd hz (by omega) hμ horder
  have hqj := Nat.le_of_dvd hj hdiv
  obtain ⟨hl,hh⟩ := satellite_factor_order_coefficients hz (by omega) hj horder
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hder := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hm0 hm1 hunit.le
  have hroot : (cycleMultiplier d c (γ c) p)^q=1 := by rw [hγ0];exact hμ.pow_eq_one
  have hlow (i : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) : movedCoefficient d (p*q) γ i c=0 := by
    unfold movedCoefficient
    rw [hγ0]
    exact hl i hi hij
  have hhigh : movedCoefficient d (p*q) γ (j+1) c≠0 := by
    unfold movedCoefficient
    rw [hγ0]
    exact hh
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hgraph,⟨r,hr,hpair⟩,hlim⟩ :=
    UnboundedSatelliteDescent.actual_satellite_parameter_graph_general hd hz.1 (by omega) hj
      hγ hfix hroot hder hlow hhigh
  have hZc : Z 0=z := hZ0.trans hγ0
  let L : ℂ→ℂ := fun u=>if u=0 then -(j:ℂ) else (cycleMultiplier d (C u) (Z u) (p*q)-1)/u^j
  have hL0 : L 0=-(j:ℂ) := by simp [L]
  have hLne : L 0≠0 := by rw [hL0]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hj.ne')
  have hLc : ContinuousAt L 0 := by
    rw [continuousAt_iff_punctured_nhds,hL0]
    first | apply hlim.congr' | apply hlim.1.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u≠0 := hu
    exact (ite_eq_right hne).symm
  obtain ⟨s,hs,hgs⟩ := Metric.eventually_nhds_iff_ball.1 hgraph
  let R := min r s
  have hR : 0<R := lt_min hr hs
  have hRr : R≤r := min_le_left _ _
  have hRs : R≤s := min_le_right _ _
  have hballr (u : ℂ) (hu : u∈ball 0 R) : ‖u‖<r := (mem_ball_zero_iff.1 hu).trans_le hRr
  have hballS (u : ℂ) (hu : u∈ball 0 R) : u∈ball 0 s :=
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hu).trans_le hRs)
  have hCpow (u : ℂ) (hu : u∈ball 0 R) (v : ℂ) (hv : v∈ball 0 R) (he : u^j=v^j) :
      C u=C v := (hpair u v (hballr u hu) (hballr v hv) he).1
  have hZinj (u : ℂ) (hu : u∈ball 0 R) (v : ℂ) (hv : v∈ball 0 R)
      (he : C u=C v) (hze : Z u=Z v) : u=v := by
    have hp1 := (hgs u (hballS u hu)).1
    have hp2 := (hgs v (hballS v hv)).1
    have hp : u^j=v^j := by rw [← hp1,← hp2,he]
    by_contra hne
    exact (hpair u v (hballr u hu) (hballr v hv) hp).2 hne hze
  have hper (u : ℂ) (hu : u∈ball 0 R) (_hne : u≠0) :
      orbitPoint d (C u) (Z u) (p*q)=Z u := (hgs u (hballS u hu)).2.1
  have hmul (u : ℂ) (_hu : u∈ball 0 R) (hne : u≠0) :
      cycleMultiplier d (C u) (Z u) (p*q)=1+u^j*L u := by
    unfold L
    rw [ite_eq_right hne]
    field_simp [pow_ne_zero j hne]; ring
  have hjq := root_graph_sheet_count_le hd (by omega : 0<q) hj hz hR hC0 hZc
    hC.continuousAt hZ.continuousAt hLc hLne hCpow hZinj hper hmul
  have he : j=q := le_antisymm hjq hqj
  rwa [he] at horder

/-- Actual physical centered return displacement: q+1 petal order. -/
theorem actual_satellite_return_order {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    analyticOrderAt (fun w=>centeredReturn d (p*q) c z w-w) 0=((q+1:ℕ):ℕ∞) := by
  have hfix : PeriodicPointOfPeriod d c z (p*q) :=
    ⟨Nat.mul_pos hz.1 (by omega), by
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hz.periodic.2) q)⟩
  have he : (fun w=>centeredReturn d (p*q) c z w-w)=id*displacementFactor d (p*q) c z := by
    funext w
    rw [centeredReturn_factor hfix]
    change w+w*displacementFactor d (p*q) c z w-w=w*displacementFactor d (p*q) c z w
    ring
  rw [he,analyticOrderAt_mul analyticAt_id (analyticAt_displacementFactor d (p*q) c z 0),
    analyticOrderAt_id,actual_satellite_factor_order hd hq hz hμ,Nat.cast_succ,add_comm]

/-- All low-order satellite Taylor coefficients vanish, and the q+1 coefficient is nonzero.
This closes the actual local factorization hypothesis in arbitrary degree. -/
theorem actual_satellite_coefficients {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    (∀ i : ℕ, 2 ≤ i → i ≤ q → (movedPolynomial d (p*q) c z).coeff i=0) ∧
      (movedPolynomial d (p*q) c z).coeff (q+1)≠0 :=
  satellite_factor_order_coefficients hz (by omega) (by omega) (actual_satellite_factor_order hd hq hz hμ)

end GeneralMultibrot.SatelliteMultiplicity
