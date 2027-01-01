/-
The actual normalized-critical-value parameter lemniscate domain
and final primitive size transfer in arbitrary degree. This only
needs a genuine copy's containment in the normalized return sublevel
and a uniform bound on its boundary in the conformal disk chart.
The uniform bounds themselves remain a separate problem.
-/
module
public import GeneralMultibrot.ActualPrimitiveCenterRadius
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.UnboundedChartDistortion
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.UnboundedChartDistortion
namespace GeneralMultibrot.ActualPrimitiveParameterDomain
set_option maxHeartbeats 2500000

/-- A genuine connected component of the actual polynomial
normalized-critical-value sublevel. -/
def domain (P:ℂ[X])(L:ℝ)(a:ℂ):Set ℂ:=
  connectedComponentIn (P.eval ⁻¹' ball (0:ℂ) L) a

/-- A nonconstant actual parameter polynomial yields a true bounded
simply connected lemniscate component. -/
theorem actual_polynomial_domain_properties (P:ℂ[X])
    (hP:0 < P.degree){L:ℝ}(hL:0 < L){a:ℂ}(ha:‖P.eval a‖ < L):
    IsOpen (domain P L a)∧Bornology.IsBounded (domain P L a)∧
      IsSimplyConnected (domain P L a)∧a∈domain P L a:=by
  let V:=ball (0:ℂ) L
  let U:=P.eval ⁻¹' V
  let Ω:=domain P L a
  have hV:IsOpen V:=isOpen_ball
  have hVb:Bornology.IsBounded V:=isBounded_ball
  have hVf:IsPreconnected Vᶜ:=by
    have he:Vᶜ={z:ℂ|‖z‖∈Ici L}:=by ext z;simp [V,mem_ball_zero_iff,not_lt]
    rw [he]
    exact (connected_norm_preimage (isConnected_Ici (a:=L)) (fun r hr=>hL.trans_le hr)).isPreconnected
  have hF:=P.isProperMap_eval hP
  have hFo:IsOpenMap P.eval:=(P.isOpenQuotientMap_eval (Nat.ne_of_gt (natDegree_pos_iff_degree_pos.2 hP))).isOpenMap
  have hU:IsOpen U:=hV.preimage hF.continuous
  have hΩo:IsOpen Ω:=hU.connectedComponentIn
  have hUb:Bornology.IsBounded U:=(hF.isCompact_preimage (isCompact_closedBall (0:ℂ) L)).isBounded.subset
    (preimage_mono ball_subset_closedBall)
  have hΩb:Bornology.IsBounded Ω:=hUb.subset (connectedComponentIn_subset _ _)
  have hΩf:IsPreconnected Ωᶜ:=open_preimage_component_full hF.continuous hFo hV hVb hVf hΩb
  have haΩ:a∈Ω:=mem_connectedComponentIn (mem_ball_zero_iff.2 ha)
  have hΩs:IsSimplyConnected Ω:=by
    have hh:=simply_connected_component_full_complement hΩo hΩb hΩf haΩ
    have hEq:connectedComponentIn Ω a=Ω:=
      (show IsPreconnected Ω from isPreconnected_connectedComponentIn).connectedComponentIn haΩ
    rwa [hEq] at hh
  exact ⟨hΩo,hΩb,hΩs,haΩ⟩

/-- The actual all-degree center-normalized polynomial is
nonconstant, with no artificial multiplicity term. -/
theorem normalizedCriticalPolynomial_degree_pos {d n:ℕ}(hd:2≤d){c:ℂ}
    (H:HyperbolicMultiplierChart d (n+1) c){σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n):
    0 < (normalizedCriticalPolynomial d n σ).degree:=by
  have hh:=(actual_center_normalized_radius hd H hσ).2
  apply natDegree_pos_iff_degree_pos.1
  by_contra! he
  have hdeg:(normalizedCriticalPolynomial d n σ).natDegree=0:=by omega
  obtain ⟨b,hb⟩:=Polynomial.natDegree_eq_zero.1 hdeg
  rw [←hb,show (fun t:ℂ=>(C b).eval t)=fun _=>b from by funext t;simp,deriv_const,norm_zero,zero_mul,zero_pow (by omega:d-1≠0),mul_zero] at hh
  exact zero_ne_one hh

/-- Actual inverse and forward Riemann charts for the true
normalized return parameter domain, prescribed at the actual
hyperbolic center. -/
theorem actual_normalized_parameter_domain {d n:ℕ}(hd:2≤d){c:ℂ}
    (H:HyperbolicMultiplierChart d (n+1) c){σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    {L:ℝ}(hL:0 < L):
    let Ω:=domain (normalizedCriticalPolynomial d n σ) L H.center
    IsOpen Ω∧Nonempty (DiskCoordinates Ω H.center):=by
  have he:‖(normalizedCriticalPolynomial d n σ).eval H.center‖ < L:=by
    have h0: (normalizedCriticalPolynomial d n σ).eval H.center=0:=(actual_center_normalized_radius hd H hσ).1
    rw [h0,norm_zero]
    exact hL
  obtain ⟨hO,hB,hS,ha⟩:=actual_polynomial_domain_properties
    (normalizedCriticalPolynomial d n σ) (normalizedCriticalPolynomial_degree_pos hd H hσ) hL he
  exact ⟨hO,actual_disk_coordinates hO hS hB ha⟩

/-- A connected actual copy containing the true center cannot cross
to a different component of the parameter lemniscate, provided
the actual normalized critical value is bounded there. -/
theorem connected_copy_sub_normalized_domain {d n:ℕ}{σ:ℂ}{L:ℝ}{a:ℂ}{N:Set ℂ}
    (hN:IsPreconnected N)(ha:a∈N)
    (hB:∀z∈N,‖(normalizedCriticalPolynomial d n σ).eval z‖ < L):
    N⊆domain (normalizedCriticalPolynomial d n σ) L a:=
  hN.subset_connectedComponentIn ha (fun z hz=>mem_ball_zero_iff.2 (hB z hz))

/-- Schwarz lemma and the exact general-degree center identity give
the conformal radius of the physical parameter domain comparable to
the actual hyperbolic center radius. No copy-size assumption is used. -/
theorem actual_normalized_parameter_radius_le {d n:ℕ}(hd:2≤d){c:ℂ}
    (H:HyperbolicMultiplierChart d (n+1) c){σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    {L:ℝ}(hL:0 < L)
    (D:DiskCoordinates (domain (normalizedCriticalPolynomial d n σ) L H.center) H.center):
    ‖deriv D.φ 0‖≤(d:ℝ)*L*‖deriv H.ψ 0‖:=by
  let P:=normalizedCriticalPolynomial d n σ
  let B:=fun t:ℂ=>P.eval t
  have hB0:B H.center=0:=(actual_center_normalized_radius hd H hσ).1
  have hExact:(d:ℝ)*(‖deriv B H.center‖*‖deriv H.ψ 0‖)^(d-1)=1:=
    (actual_center_normalized_radius hd H hσ).2
  have hBd:Differentiable ℂ B:=P.differentiable
  have hComp:DifferentiableOn ℂ (B∘D.φ) (ball 0 1):=hBd.differentiableOn.comp D.φd D.φb.mapsTo
  have hComp0:(B∘D.φ) 0=0:=by rw [Function.comp_apply,D.φ0,hB0]
  have hMap:MapsTo (B∘D.φ) (ball 0 1) (closedBall ((B∘D.φ) 0) L):=by
    intro w hw
    rw [hComp0]
    have hx:D.φ w∈B ⁻¹' ball (0:ℂ) L:=
      connectedComponentIn_subset (B ⁻¹' ball (0:ℂ) L) H.center (D.φb.mapsTo hw)
    exact ball_subset_closedBall hx
  have hS:=Complex.norm_deriv_le_div_of_mapsTo_ball hComp hMap one_pos
  rw [div_one,deriv_comp] at hS
  · rw [D.φ0,norm_mul] at hS
    let X:=‖deriv B H.center‖*‖deriv H.ψ 0‖
    have hX:0≤X:=by dsimp [X];positivity
    have hX' : 1≤(d:ℝ)*X:=by
      by_contra! hh
      have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
      have hX1:X≤1:=by nlinarith [mul_le_mul_of_nonneg_right hd1 hX]
      have hXP:X^(d-1)≤X:=by
        conv_rhs=>rw [←pow_one X]
        exact pow_le_pow_of_le_one hX hX1 (by omega)
      have hProd: (d:ℝ)*X^(d-1)≤(d:ℝ)*X:=mul_le_mul_of_nonneg_left hXP (by positivity)
      change (d:ℝ)*X^(d-1)=1 at hExact
      linarith
    have hBn:0 < ‖deriv B H.center‖:=by
      by_contra! h
      have hzero:=le_antisymm h (norm_nonneg _)
      dsimp [X] at hX'
      rw [hzero,zero_mul,mul_zero] at hX'
      norm_num at hX'
    apply (le_of_mul_le_mul_left ?_ hBn)
    calc
      ‖deriv B H.center‖*‖deriv D.φ 0‖≤L:=hS
      _≤L*((d:ℝ)*X):=by simpa using mul_le_mul_of_nonneg_left hX' hL.le
      _=_:=by dsimp [X];ring
  · exact hBd _
  · exact D.φd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

/-- Actual whole-set diameter transfer, using the genuine
polynomial domain and true disk chart; the bound is from its
boundary and maximum principle, not from sampled parameter centers.
The last hypothesis is precisely the still-required uniform
boundary-chart estimate for an actual primitive copy. -/
theorem actual_primitive_whole_copy_size_from_boundary_chart
    {d n:ℕ}(hd:2≤d){c:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
    {σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    {L ρ:ℝ}(hL:0 < L)(hρ:0≤ρ)(hρ1:ρ < 1)
    {N:Set ℂ}(hN:IsCompact N)(hConn:IsPreconnected N)(hCent:H.center∈N)
    (hB:∀z∈N,‖(normalizedCriticalPolynomial d n σ).eval z‖ < L)
    (D:DiskCoordinates (domain (normalizedCriticalPolynomial d n σ) L H.center) H.center)
    (hBd:∀z∈frontier N,‖D.ψ z‖≤ρ):
    ∀u∈N,∀v∈N,‖u-v‖≤
      (2*(d:ℝ)*L*Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ))))*‖deriv H.ψ 0‖:=by
  let Ω:=domain (normalizedCriticalPolynomial d n σ) L H.center
  have hSub:N⊆Ω:=connected_copy_sub_normalized_domain hConn hCent hB
  have hNcl:closure N=N:=hN.isClosed.closure_eq
  have hD:=GeneralMultibrot.RigidityQuantitative.compact_boundary_norm_bound hN
    (D.ψd.mono (by rw [hNcl];exact hSub)) hBd
  have hR:=actual_normalized_parameter_radius_le hd H hσ hL D
  have hφa:AnalyticOnNhd ℂ D.φ (ball 0 1):=D.φd.analyticOnNhd isOpen_ball
  let A:=Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ)))
  have hRad:∀u∈N,‖u-H.center‖≤(d:ℝ)*L*‖deriv H.ψ 0‖*A:=by
    intro u hu
    have hh:=schlicht_difference_upper hφa D.φb.injOn hρ hρ1 (hD u hu)
    rw [D.left u (hSub hu),D.φ0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le)
  intro u hu v hv
  calc
    ‖u-v‖=‖(u-H.center)-(v-H.center)‖:=by congr 1;ring
    _≤‖u-H.center‖+‖v-H.center‖:=norm_sub_le _ _
    _≤_:=by
      dsimp [A] at hRad
      nlinarith only [hRad u hu,hRad v hv]

end GeneralMultibrot.ActualPrimitiveParameterDomain
