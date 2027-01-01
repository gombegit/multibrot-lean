/-
Private GeneralMultibrot research development.
Exact degree-k satellite multiplier asymptotic from a local k-petal
factorization of the actual translated return. Petal order and local
analytic chart existence remain explicit source geometric inputs.
-/
module

public import GeneralMultibrot.UnboundedParameterChart
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

open Filter Topology Complex Function Set

namespace GeneralMultibrot.UnboundedSatelliteBifurcation

def factoredReturn (k : ℕ) (H J : ℂ→ℂ) (a u : ℂ) : ℂ :=
  u+u*(a+u^k*H u+a*u*J u)

/-- Exact derivative of the translated local return, before any
asymptotic approximation. -/
theorem factoredReturn_hasDerivAt (k : ℕ) {H J : ℂ→ℂ} {a u h j : ℂ}
    (hH : HasDerivAt H h u) (hJ : HasDerivAt J j u) :
    HasDerivAt (factoredReturn k H J a)
      (1+a+((k+1:ℕ):ℂ)*u^k*H u+u^(k+1)*h+a*(2*u*J u+u^2*j)) u := by
  have hI : HasDerivAt (fun x : ℂ=>x) 1 u := hasDerivAt_id u
  have hPow : HasDerivAt (fun x : ℂ=>x^(k+1)) (((k+1:ℕ):ℂ)*u^k) u := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k+1) u
  have hSq : HasDerivAt (fun x : ℂ=>x^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  have hA := hI.const_mul a
  have hB := hPow.mul hH
  have hC := (hSq.mul hJ).const_mul a
  have HH := ((hI.add hA).add hB).add hC
  convert HH using 1
  · funext x
    change factoredReturn k H J a x=x+a*x+x^(k+1)*H x+a*(x^2*J x)
    unfold factoredReturn
    rw [pow_succ]
    ring
  · ring

/-- The exact multiplier ratio at any actual noncentral fixed point of
the local factored return. The k-petal leading term is eliminated by the
fixed-point equation; no asymptotic error is assumed. -/
theorem factoredReturn_fixed_multiplier_ratio {k : ℕ} {H J : ℂ→ℂ} {a u h j : ℂ}
    (ha : a≠0) (hu : u≠0) (hHu : H u≠0)
    (hfix : factoredReturn k H J a u=u)
    (hH : HasDerivAt H h u) (hJ : HasDerivAt J j u) :
    (deriv (factoredReturn k H J a) u-1)/a =
      -(k:ℂ)+(1-(k:ℂ))*u*J u-u*(1+u*J u)*h/(H u)+u^2*j := by
  have hroot : a+u^k*H u+a*u*J u=0 := by
    unfold factoredReturn at hfix
    exact (mul_eq_zero.mp (show u*(a+u^k*H u+a*u*J u)=0 by linear_combination hfix)).resolve_left hu
  have hroot' : u^k*H u= -a*(1+u*J u) := by linear_combination hroot
  have hrew : u^(k+1)*h = -a*(1+u*J u)*u*h/H u := by
    apply (eq_div_iff hHu).2
    rw [pow_succ]
    calc
      u^k*u*h*H u=u*h*(u^k*H u) := by ring
      _ = _ := by rw [hroot']; ring
  rw [(factoredReturn_hasDerivAt k hH hJ).deriv, hrew, Nat.cast_succ]
  have hrew' : ((k:ℂ)+1)*u^k*H u=((k:ℂ)+1)*(-a*(1+u*J u)) := by
    rw [mul_assoc,hroot']
  rw [hrew']
  field_simp [ha,hHu]
  ring

/-- Satellite multiplier asymptotic for actual moving points of the
factorized return. The convergence of the analytic factors and their
derivatives is explicit, while the limiting coefficient is derived. -/
theorem factoredReturn_multiplier_ratio_tendsto {ι : Type*} {l : Filter ι} {k : ℕ}
    {a u : ι→ℂ} {H J : ι→ℂ→ℂ} {h j : ι→ℂ} {H0 J0 h0 j0 : ℂ}
    (hu0 : Tendsto u l (𝓝 0))
    (hH0 : Tendsto (fun i=>H i (u i)) l (𝓝 H0)) (hHne : H0≠0)
    (hJ0 : Tendsto (fun i=>J i (u i)) l (𝓝 J0))
    (hh0 : Tendsto h l (𝓝 h0)) (hj0 : Tendsto j l (𝓝 j0))
    (hdata : ∀ᶠ i in l, a i≠0 ∧ u i≠0 ∧ factoredReturn k (H i) (J i) (a i) (u i)=u i ∧
      HasDerivAt (H i) (h i) (u i) ∧ HasDerivAt (J i) (j i) (u i)) :
    Tendsto (fun i=>(deriv (factoredReturn k (H i) (J i) (a i)) (u i)-1)/a i) l (𝓝 (-(k:ℂ))) := by
  have hprod := hu0.mul hJ0
  have hone := (tendsto_const_nhds : Tendsto (fun _ : ι=>(1:ℂ)) l (𝓝 1)).add hprod
  have hfirst := (tendsto_const_nhds : Tendsto (fun _ : ι=>1-(k:ℂ)) l (𝓝 (1-(k:ℂ)))).mul hu0 |>.mul hJ0
  have hsecond := (((hu0.mul hone).mul hh0).div hH0 hHne)
  have hthird := (hu0.pow 2).mul hj0
  have H := (((tendsto_const_nhds : Tendsto (fun _ : ι=>-(k:ℂ)) l (𝓝 (-(k:ℂ)))).add hfirst).sub hsecond).add hthird
  simp only [mul_zero,zero_mul,add_zero,zero_div,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at H
  have hHe := hH0.eventually_ne hHne
  apply H.congr'
  filter_upwards [hdata,hHe] with i hi hiH
  exact (factoredReturn_fixed_multiplier_ratio hi.1 hi.2.1 hiH hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2).symm

def displacedReturn (d n : ℕ) (γ : ℂ→ℂ) (c u : ℂ) : ℂ := orbitPoint d c (γ c+u) n-γ c

theorem displacedReturn_hasDerivAt (d n : ℕ) (γ : ℂ→ℂ) (c u : ℂ) :
    HasDerivAt (displacedReturn d n γ c) (cycleMultiplier d c (γ c+u) n) u := by
  have hI : HasDerivAt (fun x : ℂ=>γ c+x) 1 u := by
    convert (hasDerivAt_const u (γ c)).add (hasDerivAt_id' (x:=u)) using 1
    simp
  have h := (hasDerivAt_orbitPoint d c (γ c+u) n).comp u hI
  convert h.sub_const (γ c) using 1
  · rfl
  · simp

/-- Actual local satellite multiplier ratio. The input factorization
is of the genuine p*k-return translated at the continuing parent
point. Equality and all derivatives are taken on its actual moving
arguments, not on an unrelated scalar orbit. -/
theorem actual_satellite_multiplier_ratio_tendsto_general {ι : Type*} {l : Filter ι} {d p q k : ℕ}
    {c0 z0 : ℂ} {γ : ℂ→ℂ} {L : ℂ→ℂ} (hγ0 : γ c0=z0) (hγ : ContinuousAt γ c0)
    (_hL : L=fun c=>cycleMultiplier d c (γ c) p)
    {c z : ι→ℂ} (hc : Tendsto c l (𝓝 c0)) (hz : Tendsto z l (𝓝 z0))
    {H J : ℂ→ℂ→ℂ}
    (hH : ContinuousAt (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0)) (hHne : H c0 0≠0)
    (hJ : ContinuousAt (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0))
    (hHd : ContinuousAt (fun v : ℂ × ℂ=>deriv (H v.1) v.2) (c0,0))
    (hJd : ContinuousAt (fun v : ℂ × ℂ=>deriv (J v.1) v.2) (c0,0))
    (hFact : ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,0), displacedReturn d (p*q) γ v.1 v.2 =
      factoredReturn k (H v.1) (J v.1) (L v.1^q-1) v.2)
    (hData : ∀ᶠ i in l, z i≠γ (c i) ∧ L (c i)^q≠1 ∧ orbitPoint d (c i) (z i) (p*q)=z i ∧
      DifferentiableAt ℂ (H (c i)) (z i-γ (c i)) ∧ DifferentiableAt ℂ (J (c i)) (z i-γ (c i))) :
    Tendsto (fun i=>(cycleMultiplier d (c i) (z i) (p*q)-1)/(L (c i)^q-1)) l (𝓝 (-(k:ℂ))) := by
  let u := fun i=>z i-γ (c i)
  let a := fun i=>L (c i)^q-1
  have hγlim : Tendsto (fun i=>γ (c i)) l (𝓝 z0) := hγ0 ▸ hγ.tendsto.comp hc
  have hu : Tendsto u l (𝓝 0) := by simpa [u] using hz.sub hγlim
  have hcu := hc.prodMk_nhds hu
  have hHlim : Tendsto (fun i=>H (c i) (u i)) l (𝓝 (H c0 0)) := hH.tendsto.comp hcu
  have hJlim : Tendsto (fun i=>J (c i) (u i)) l (𝓝 (J c0 0)) := hJ.tendsto.comp hcu
  have hHdlim : Tendsto (fun i=>deriv (H (c i)) (u i)) l (𝓝 (deriv (H c0) 0)) := hHd.tendsto.comp hcu
  have hJdlim : Tendsto (fun i=>deriv (J (c i)) (u i)) l (𝓝 (deriv (J c0) 0)) := hJd.tendsto.comp hcu
  have hevent : ∀ᶠ i in l, ∀ᶠ v in 𝓝 (u i), displacedReturn d (p*q) γ (c i) v=factoredReturn k (H (c i)) (J (c i)) (a i) v := by
    obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff.mp hFact
    have hCl := Metric.tendsto_nhds.1 hc δ hδ
    have hUl := Metric.tendsto_nhds.1 hu δ hδ
    filter_upwards [hCl,hUl] with i hic hiu
    have hV : ∀ᶠ v in 𝓝 (u i), dist v (0:ℂ)<δ := Metric.isOpen_ball.eventually_mem hiu
    filter_upwards [hV] with v hv
    exact Hδ (show dist (c i,v) (c0,0)<δ by rw [Prod.dist_eq]; exact max_lt_iff.2 ⟨hic,hv⟩)
  have hfacts : ∀ᶠ i in l, a i≠0 ∧ u i≠0 ∧ factoredReturn k (H (c i)) (J (c i)) (a i) (u i)=u i ∧
      HasDerivAt (H (c i)) (deriv (H (c i)) (u i)) (u i) ∧
      HasDerivAt (J (c i)) (deriv (J (c i)) (u i)) (u i) := by
    filter_upwards [hData,hevent] with i hi he
    have hEq := he.self_of_nhds
    have hfix : displacedReturn d (p*q) γ (c i) (u i)=u i := by
      unfold displacedReturn u
      rw [show γ (c i)+(z i-γ (c i))=z i by ring,hi.2.2.1]
    refine ⟨sub_ne_zero.2 hi.2.1,sub_ne_zero.2 hi.1, hEq.symm.trans hfix,hi.2.2.2.1.hasDerivAt,hi.2.2.2.2.hasDerivAt⟩
  have hratio := factoredReturn_multiplier_ratio_tendsto hu hHlim hHne hJlim hHdlim hJdlim hfacts
  apply hratio.congr'
  filter_upwards [hevent] with i hi
  have hiEq : displacedReturn d (p*q) γ (c i) =ᶠ[𝓝 (u i)] factoredReturn k (H (c i)) (J (c i)) (a i) := hi
  have hh := (displacedReturn_hasDerivAt d (p*q) γ (c i) (u i)).congr_of_eventuallyEq hiEq.symm
  rw [hh.deriv]
  unfold u a
  rw [show γ (c i)+(z i-γ (c i))=z i by ring]

theorem actual_satellite_multiplier_ratio_tendsto {ι : Type*} {l : Filter ι} {d p k : ℕ}
    {c0 z0 : ℂ} {γ : ℂ→ℂ} {L : ℂ→ℂ} (hγ0 : γ c0=z0) (hγ : ContinuousAt γ c0)
    (_hL : L=fun c=>cycleMultiplier d c (γ c) p)
    {c z : ι→ℂ} (hc : Tendsto c l (𝓝 c0)) (hz : Tendsto z l (𝓝 z0))
    {H J : ℂ→ℂ→ℂ}
    (hH : ContinuousAt (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0)) (hHne : H c0 0≠0)
    (hJ : ContinuousAt (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0))
    (hHd : ContinuousAt (fun v : ℂ × ℂ=>deriv (H v.1) v.2) (c0,0))
    (hJd : ContinuousAt (fun v : ℂ × ℂ=>deriv (J v.1) v.2) (c0,0))
    (hFact : ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,0), displacedReturn d (p*k) γ v.1 v.2 =
      factoredReturn k (H v.1) (J v.1) (L v.1^k-1) v.2)
    (hData : ∀ᶠ i in l, z i≠γ (c i) ∧ L (c i)^k≠1 ∧ orbitPoint d (c i) (z i) (p*k)=z i ∧
      DifferentiableAt ℂ (H (c i)) (z i-γ (c i)) ∧ DifferentiableAt ℂ (J (c i)) (z i-γ (c i))) :
    Tendsto (fun i=>(cycleMultiplier d (c i) (z i) (p*k)-1)/(L (c i)^k-1)) l (𝓝 (-(k:ℂ))) := actual_satellite_multiplier_ratio_tendsto_general hγ0 hγ _hL hc hz hH hHne hJ hHd hJd hFact hData

/-! ## Removing the hSat derivative assumption from the local strip -/

/-- From the actual satellite multiplier ratio, and the genuine local
child multiplier chart, obtain the exact derivative normalization of
the parent logarithmic chart at the satellite root. -/
theorem satellite_derivative_normalization_from_ratio {ι : Type*} {l : Filter ι} [l.NeBot]
    {d k : ℕ} (hd : 2≤d) (hk : 0<k) {L P : ℂ→ℂ} {ξ : ℂ}
    (hξ : ξ≠0) (hξk : ξ^k=1) (hL0 : L (P 1)=ξ)
    (hL : AnalyticAt ℂ L (P 1)) (hP : AnalyticAt ℂ P 1) (s : ι→ℂ)
    (hs : Tendsto s l (𝓝 1)) (hsne : ∀ᶠ i in l,s i≠1)
    (hDenNe : ∀ᶠ i in l, L (P (s i))^k≠1)
    (hratio : Tendsto (fun i=>(s i^(d-1)-1)/(L (P (s i))^k-1)) l (𝓝 (-(k:ℂ)))) :
    (k:ℂ)^2*(deriv L (P 1)*deriv P 1)/(ξ*((d-1:ℕ):ℂ))=-1 := by
  let N := fun w : ℂ=>w^(d-1)-1
  let D := fun w : ℂ=>L (P w)^k-1
  have hN0 : N 1=0 := by simp [N]
  have hD0 : D 1=0 := by unfold D; rw [hL0,hξk,sub_self]
  have hN : HasDerivAt N (((d-1:ℕ):ℂ)) 1 := by
    convert (hasDerivAt_pow (d-1) (1:ℂ)).sub_const 1 using 1
    simp
  have hLP := hL.differentiableAt.hasDerivAt.comp 1 hP.differentiableAt.hasDerivAt
  have hD : HasDerivAt D ((k:ℂ)*ξ^(k-1)*(deriv L (P 1)*deriv P 1)) 1 := by
    have H := (hLP.pow k).sub_const 1
    convert H using 1
    · rfl
    · rw [Function.comp_apply,hL0]
  have hNs : Tendsto (fun i=>dslope N 1 (s i)) l (𝓝 ((d-1:ℕ):ℂ)) := by
    have hh := (continuousAt_dslope_same.2 hN.differentiableAt).tendsto.comp hs
    rw [dslope_same,hN.deriv] at hh
    exact hh
  have hDs : Tendsto (fun i=>dslope D 1 (s i)) l (𝓝 ((k:ℂ)*ξ^(k-1)*(deriv L (P 1)*deriv P 1))) := by
    have hh := (continuousAt_dslope_same.2 hD.differentiableAt).tendsto.comp hs
    rw [dslope_same,hD.deriv] at hh
    exact hh
  have hProd := hratio.mul hDs
  have heq : (fun i=>(s i^(d-1)-1)/(L (P (s i))^k-1)*dslope D 1 (s i)) =ᶠ[l]
      (fun i=>dslope N 1 (s i)) := by
    filter_upwards [hsne,hDenNe] with i hi hDi
    rw [dslope_of_ne D hi,dslope_of_ne N hi,slope_def_field,slope_def_field,hN0,hD0,sub_zero,sub_zero]
    change (N (s i))/(D (s i))*(D (s i)/(s i-1))=N (s i)/(s i-1)
    field_simp [show D (s i)≠0 from sub_ne_zero.2 hDi]
  have hEq := tendsto_nhds_unique hNs (hProd.congr' heq)
  have hDne : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hξpow : ξ^(k-1)=ξ⁻¹ := by
    have he : ξ^(k-1)*ξ=1 := by rw [← pow_succ,show k-1+1=k by omega,hξk]
    calc
      ξ^(k-1)=(ξ^(k-1)*ξ)*ξ⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hξ,mul_one]
      _=ξ⁻¹ := by rw [he,one_mul]
  rw [hξpow] at hEq
  apply (div_eq_iff (mul_ne_zero hξ hDne)).2
  have hh : (k:ℂ)^2*(deriv L (P 1)*deriv P 1)= -(ξ*((d-1:ℕ):ℂ)) := by
    have h := congrArg (fun x : ℂ=>ξ*x) hEq
    field_simp [hξ] at h ⊢
    linear_combination h
  simpa using hh

/-! ## Actual parameter-dependent polynomial coefficients -/

open Polynomial
open scoped BigOperators

def movedPolynomial (d n : ℕ) (c z : ℂ) : Polynomial ℂ :=
  (formalOrbit d c n).comp (X+C z)-C z

theorem movedPolynomial_eval (d n : ℕ) (c z u : ℂ) :
    (movedPolynomial d n c z).eval u=orbitPoint d c (z+u) n-z := by
  unfold movedPolynomial
  rw [eval_sub,eval_comp]
  simp [add_comm]

def universalMoved (d n : ℕ) : Polynomial (Polynomial (Polynomial ℂ)) :=
  (formalOrbit d (C (X:Polynomial ℂ)) n).comp (X+C (X:Polynomial (Polynomial ℂ)))-C (X:Polynomial (Polynomial ℂ))

def evalAZ (c z : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ := eval₂RingHom (evalRingHom c) z

theorem universalMoved_map (d n : ℕ) (c z : ℂ) :
    (universalMoved d n).map (evalAZ c z)=movedPolynomial d n c z := by
  unfold universalMoved movedPolynomial evalAZ
  simp [Polynomial.map_comp,Polynomial.eval₂RingHom]

theorem analyticAt_poly_eval (P : Polynomial ℂ) (c : ℂ) : AnalyticAt ℂ (fun a=>P.eval a) c := by
  have he : (fun a=>P.eval a)=(fun a=>∑ i∈Finset.range (P.natDegree+1),P.coeff i*a^i) := by
    funext a
    exact eval_eq_sum_range a
  rw [he]
  have h : AnalyticAt ℂ (∑ i∈Finset.range (P.natDegree+1),fun a : ℂ=>P.coeff i*a^i) c := by
    apply Finset.analyticAt_sum
    intro i hi
    fun_prop
  convert h using 1
  funext a
  simp

theorem analyticAt_evalAZ (P : Polynomial (Polynomial ℂ)) {γ : ℂ→ℂ} {c : ℂ}
    (hγ : AnalyticAt ℂ γ c) : AnalyticAt ℂ (fun a=>evalAZ a (γ a) P) c := by
  have he : (fun a=>evalAZ a (γ a) P)=(fun a=>∑ i∈Finset.range (P.natDegree+1),(P.coeff i).eval a*(γ a)^i) := by
    funext a
    exact eval₂_eq_sum_range (evalRingHom a) (γ a)
  rw [he]
  have h : AnalyticAt ℂ (∑ i∈Finset.range (P.natDegree+1),fun a : ℂ=>(P.coeff i).eval a*(γ a)^i) c := by
    apply Finset.analyticAt_sum
    intro i hi
    exact (analyticAt_poly_eval (P.coeff i) c).mul (hγ.pow i)
  convert h using 1
  funext a
  simp

theorem moved_coeff_analyticAt (d n j : ℕ) {γ : ℂ→ℂ} {c : ℂ} (hγ : AnalyticAt ℂ γ c) :
    AnalyticAt ℂ (fun a=>(movedPolynomial d n a (γ a)).coeff j) c := by
  have he : (fun a=>(movedPolynomial d n a (γ a)).coeff j)=
      (fun a=>evalAZ a (γ a) ((universalMoved d n).coeff j)) := by
    funext a
    rw [← universalMoved_map,coeff_map]
  rw [he]
  exact analyticAt_evalAZ _ hγ

theorem movedPolynomial_natDegree_le {d : ℕ} (hd : 2≤d) (n : ℕ) (c z : ℂ) :
    (movedPolynomial d n c z).natDegree≤d^n := by
  obtain ⟨hmon,hdeg⟩ := monic_degree_formalOrbit hd n c
  have hC : ((C z):Polynomial ℂ).natDegree=0 := natDegree_C _
  unfold movedPolynomial
  apply le_trans (natDegree_sub_le _ _)
  rw [hC,max_eq_left (Nat.zero_le _)]
  apply le_trans natDegree_comp_le
  rw [natDegree_X_add_C,hdeg,mul_one]

theorem moved_coeff_zero {d n : ℕ} {c z : ℂ} (hfix : orbitPoint d c z n=z) :
    (movedPolynomial d n c z).coeff 0=0 := by
  rw [coeff_zero_eq_eval_zero,movedPolynomial_eval,add_zero,hfix,sub_self]

theorem moved_coeff_one (d n : ℕ) (c z : ℂ) :
    (movedPolynomial d n c z).coeff 1=cycleMultiplier d c z n := by
  have hD : HasDerivAt (fun u=> (movedPolynomial d n c z).eval u) (cycleMultiplier d c z n) 0 := by
    have h := displacedReturn_hasDerivAt d n (fun _=>z) c 0
    have he : (fun u=> (movedPolynomial d n c z).eval u)=displacedReturn d n (fun _=>z) c := by
      funext u
      exact movedPolynomial_eval d n c z u
    rw [he]
    simpa only [add_zero] using h
  have h := hD.unique ((movedPolynomial d n c z).hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative, Nat.zero_add,Nat.cast_zero,zero_add,mul_one] at h
  exact h.symm

def movedCoefficient (d n : ℕ) (γ : ℂ→ℂ) (j : ℕ) (c : ℂ) : ℂ :=
  (movedPolynomial d n c (γ c)).coeff j

def finitePowerFamily (N : ℕ) (b : ℕ→ℂ→ℂ) (c u : ℂ) : ℂ :=
  ∑ i∈Finset.range N,b i c*u^i

theorem finitePowerFamily_analyticAt (N : ℕ) {b : ℕ→ℂ→ℂ} {c u : ℂ}
    (hb : ∀ i∈Finset.range N, AnalyticAt ℂ (b i) c) :
    AnalyticAt ℂ (fun v : ℂ × ℂ=>finitePowerFamily N b v.1 v.2) (c,u) := by
  have h : AnalyticAt ℂ (∑ i∈Finset.range N,fun v : ℂ × ℂ=>b i v.1*v.2^i) (c,u) := by
    apply Finset.analyticAt_sum
    intro i hi
    exact ((hb i hi).comp (analyticAt_fst : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.1) (c,u))).fun_mul
      ((analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.2) (c,u)).pow i)
  convert h using 1
  funext v
  unfold finitePowerFamily
  simp

theorem finitePowerFamily_hasDerivAt (N : ℕ) (b : ℕ→ℂ→ℂ) (c u : ℂ) :
    HasDerivAt (finitePowerFamily N b c) (∑ i∈Finset.range N,b i c*(i:ℂ)*u^(i-1)) u := by
  unfold finitePowerFamily
  apply HasDerivAt.fun_sum
  intro i hi
  have h := (hasDerivAt_pow i u).const_mul (b i c)
  convert h using 1
  ring

theorem finitePowerFamily_deriv_analyticAt (N : ℕ) {b : ℕ→ℂ→ℂ} {c u : ℂ}
    (hb : ∀ i∈Finset.range N, AnalyticAt ℂ (b i) c) :
    AnalyticAt ℂ (fun v : ℂ × ℂ=>deriv (finitePowerFamily N b v.1) v.2) (c,u) := by
  have he : (fun v : ℂ × ℂ=>deriv (finitePowerFamily N b v.1) v.2)=
      (∑ i∈Finset.range N,fun v : ℂ × ℂ=>b i v.1*(i:ℂ)*v.2^(i-1)) := by
    funext v
    rw [(finitePowerFamily_hasDerivAt N b v.1 v.2).deriv]
    simp
  rw [he]
  apply Finset.analyticAt_sum
  intro i hi
  have hB := (hb i hi).comp (analyticAt_fst : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.1) (c,u))
  have hU := (analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.2) (c,u)).pow (i-1)
  exact (hB.fun_mul analyticAt_const).fun_mul hU

theorem function_eq_zero_add_dslope (f : ℂ→ℂ) (c0 c : ℂ) :
    f c=f c0+(c-c0)*dslope f c0 c := by
  by_cases h : c=c0
  · subst c; simp
  · rw [dslope_of_ne f h,slope_def_field,mul_div_cancel₀ _ (sub_ne_zero.2 h)]
    ring

theorem eval_movedPolynomial_range {d : ℕ} (hd : 2≤d) (n : ℕ) (γ : ℂ→ℂ) (c u : ℂ)
    {N : ℕ} (hN : d^n<N) :
    displacedReturn d n γ c u=∑ i∈Finset.range N,movedCoefficient d n γ i c*u^i := by
  let P := movedPolynomial d n c (γ c)
  have hp : P.natDegree<N := lt_of_le_of_lt (movedPolynomial_natDegree_le hd n c (γ c)) hN
  unfold displacedReturn
  rw [← movedPolynomial_eval d n c (γ c) u]
  change P.eval u=∑ i∈Finset.range N,P.coeff i*u^i
  rw [eval_eq_sum_range]
  apply Finset.sum_subset (Finset.range_subset_range.2 hp)
  intro i _ hi
  have hdeg : P.natDegree < i := by simpa [Finset.mem_range] using hi
  rw [coeff_eq_zero_of_natDegree_lt hdeg,zero_mul]

/-- Actual analytic k-petal factorization of the unicritical translated
return. The ONLY order assumption is the exact petal multiplicity at
the parabolic parameter (low coefficients vanish, coefficient k+1 is
nonzero); analytic parameter dependence of all actual coefficients is
proved above from the universal polynomial. -/
theorem actual_petal_factorization_general {d p q k : ℕ} (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {γ : ℂ→ℂ} {c0 : ℂ} (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c)
    (hroot : (cycleMultiplier d c0 (γ c0) p)^q=1)
    (hDeriv : deriv (fun c=>cycleMultiplier d c (γ c) p) c0≠0)
    (hPetalLow : ∀ i : ℕ, 2 ≤ i → i ≤ k → movedCoefficient d (p*q) γ i c0=0)
    (hPetalHigh : movedCoefficient d (p*q) γ (k+1) c0≠0) :
    ∃ H J : ℂ→ℂ→ℂ,
      H c0 0≠0 ∧ AnalyticAt ℂ (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>deriv (H v.1) v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>deriv (J v.1) v.2) (c0,0) ∧
      (∀ c u : ℂ,DifferentiableAt ℂ (H c) u ∧ DifferentiableAt ℂ (J c) u) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,0), displacedReturn d (p*q) γ v.1 v.2=
        factoredReturn k (H v.1) (J v.1) ((cycleMultiplier d v.1 (γ v.1) p)^q-1) v.2 := by
  let n := p*q
  let C := movedCoefficient d n γ
  let L := fun c=>cycleMultiplier d c (γ c) p
  let a := fun c=>L c^q-1
  have ha0 : a c0=0 := by unfold a L; rw [hroot,sub_self]
  have hL : AnalyticAt ℂ L c0 := analyticAt_branch_multiplier hγ
  have ha : AnalyticAt ℂ a c0 := (hL.pow q).sub analyticAt_const
  have hane : deriv a c0≠0 := by
    have hh := (hL.differentiableAt.hasDerivAt.pow q).sub_const 1
    have hEq : deriv a c0=(q:ℂ)*L c0^(q-1)*deriv L c0 := hh.deriv
    have hLne : L c0≠0 := by intro h; change (L c0)^q=1 at hroot; rw [h,zero_pow hq.ne'] at hroot; norm_num at hroot
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hq.ne') (pow_ne_zero _ hLne)) hDeriv
  have haSlope : AnalyticAt ℂ (dslope a c0) c0 := ha.dslope _
  have haSlopeNe : dslope a c0 c0≠0 := by rw [dslope_same]; exact hane
  let B := fun i c=>dslope (C (i+2)) c0 c/dslope a c0 c
  let H := finitePowerFamily (d^n+1) (fun i=>C (k+1+i))
  let J := finitePowerFamily (k-1) B
  have hC : ∀ i : ℕ, AnalyticAt ℂ (C i) c0 := fun i=>moved_coeff_analyticAt d n i hγ
  have hB : ∀ i : ℕ, AnalyticAt ℂ (B i) c0 := fun i => ((hC (i+2)).dslope c0).fun_div haSlope haSlopeNe
  have hHa := finitePowerFamily_analyticAt (d^n+1) (c:=c0) (u:=0) (fun i _=>hC (k+1+i))
  have hJa := finitePowerFamily_analyticAt (k-1) (c:=c0) (u:=0) (fun i _=>hB i)
  have hHda := finitePowerFamily_deriv_analyticAt (d^n+1) (c:=c0) (u:=0) (fun i _=>hC (k+1+i))
  have hJda := finitePowerFamily_deriv_analyticAt (k-1) (c:=c0) (u:=0) (fun i _=>hB i)
  have hH0 : H c0 0≠0 := by
    unfold H finitePowerFamily
    rw [Finset.sum_range_succ']
    simpa [zero_pow (Nat.succ_ne_zero _)] using hPetalHigh
  refine ⟨H,J,hH0,hHa,hJa,hHa.continuousAt,hJa.continuousAt,hHda.continuousAt,hJda.continuousAt,?_ ,?_⟩
  · intro c u
    exact ⟨(finitePowerFamily_hasDerivAt _ _ c u).differentiableAt,(finitePowerFamily_hasDerivAt _ _ c u).differentiableAt⟩
  · have hNear := haSlope.continuousAt.eventually_ne haSlopeNe
    have hF := continuous_fst.continuousAt (x:=(c0,(0:ℂ)))
    filter_upwards [hF.tendsto.eventually hNear,hF.tendsto.eventually hfix] with v hSlope hFixed
    let c := v.1
    let u := v.2
    have hC0 : C 0 c=0 := moved_coeff_zero ((show IsPeriodicPt (criticalIter d c) p (γ c) from hFixed).mul_const q)
    have hC1 : C 1 c=1+a c := by
      unfold C movedCoefficient n a L
      rw [moved_coeff_one,cycleMultiplier_period_mul ⟨hp,hFixed⟩]
      ring
    have hLowCoeff : ∀ i∈Finset.range (k-1), C (i+2) c=a c*B i c := by
      intro i hi
      have hbase : C (i+2) c0=0 := hPetalLow _ (by omega) (by have := Finset.mem_range.1 hi; omega)
      have h1 := function_eq_zero_add_dslope (C (i+2)) c0 c
      have h2 := function_eq_zero_add_dslope a c0 c
      rw [hbase,zero_add] at h1
      rw [ha0,zero_add] at h2
      unfold B
      rw [h2,h1]
      have hSlope' : dslope a c0 c≠0 := hSlope
      field_simp [hSlope']
    have hHigh : ∑ i∈Finset.range (d^n+1),C (k+1+i) c*u^(k+1+i)=u^(k+1)*H c u := by
      unfold H finitePowerFamily
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add]
      ring
    have hLow : ∑ i∈Finset.range (k-1),C (i+2) c*u^(i+2)=a c*u^2*J c u := by
      unfold J finitePowerFamily
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hLowCoeff i hi,pow_add]
      ring
    have he := eval_movedPolynomial_range (d:=d) hd n γ c u (N:=k+1+(d^n+1)) (by omega)
    change displacedReturn d n γ c u=∑ i∈Finset.range (k+1+(d^n+1)),C i c*u^i at he
    rw [Finset.sum_range_add,hHigh] at he
    have hsplit : ∑ i∈Finset.range (k+1),C i c*u^i=
        C 0 c+C 1 c*u+∑ i∈Finset.range (k-1),C (i+2) c*u^(i+2) := by
      rw [Finset.sum_range_succ']
      have hmid := Finset.sum_range_succ' (fun j : ℕ=>C (j+1) c*u^(j+1)) (k-1)
      rw [Nat.sub_add_cancel (show 1≤k by omega)] at hmid
      rw [hmid]
      simp only [pow_zero,mul_one]
      ring
    rw [hsplit,hC0,hC1,hLow] at he
    change displacedReturn d n γ c u=factoredReturn k (H c) (J c) (a c) u
    rw [he]
    unfold factoredReturn
    rw [pow_succ u k]
    ring

theorem actual_petal_factorization {d p k : ℕ} (hd : 2≤d) (hp : 0<p) (hk : 0<k)
    {γ : ℂ→ℂ} {c0 : ℂ} (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c)
    (hroot : (cycleMultiplier d c0 (γ c0) p)^k=1)
    (hDeriv : deriv (fun c=>cycleMultiplier d c (γ c) p) c0≠0)
    (hPetalLow : ∀ i : ℕ, 2 ≤ i → i ≤ k → movedCoefficient d (p*k) γ i c0=0)
    (hPetalHigh : movedCoefficient d (p*k) γ (k+1) c0≠0) :
    ∃ H J : ℂ→ℂ→ℂ,
      H c0 0≠0 ∧ AnalyticAt ℂ (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>H v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>J v.1 v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>deriv (H v.1) v.2) (c0,0) ∧
      ContinuousAt (fun v : ℂ × ℂ=>deriv (J v.1) v.2) (c0,0) ∧
      (∀ c u : ℂ,DifferentiableAt ℂ (H c) u ∧ DifferentiableAt ℂ (J c) u) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,0), displacedReturn d (p*k) γ v.1 v.2=
        factoredReturn k (H v.1) (J v.1) ((cycleMultiplier d v.1 (γ v.1) p)^k-1) v.2 := actual_petal_factorization_general hd hp hk hk hγ hfix hroot hDeriv hPetalLow hPetalHigh

end GeneralMultibrot.UnboundedSatelliteBifurcation
