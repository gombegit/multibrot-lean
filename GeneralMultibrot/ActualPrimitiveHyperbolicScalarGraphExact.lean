/- Direct local graph-zero equality on a genuine nonzero attracting
fixed-point model neighborhood. The physical multiplier is computed
on the literal original normalized polynomial return (affine
conjugacy cancels the scale). The model multiplier is the actual
analytic fixed-point branch. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
public import GeneralMultibrot.ActualPrimitiveModelAttractingFixedBranch
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierAnyCommon
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
namespace GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
set_option maxHeartbeats 4000000

/-- The derivative of the literal normalized original return equals
the true original derivative at the unscaled point. -/
theorem actual_normalized_return_deriv_eq {d p:ℕ}{c:ℂ}{A:ℂ→ℂ}(hA:A c≠0)(z:ℂ):
    deriv (normalizedReturn d p A c) z=deriv ((criticalIter d c)^[p]) (z/A c):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  have hDiv:HasDerivAt (fun z:ℂ=>z/A c) (1/(A c)) z:=by
    simpa using (hasDerivAt_id z).div_const (A c)
  have hF:HasDerivAt F (deriv F (z/A c)) (z/A c):=
    (differentiable_iterate d c p (z/A c)).hasDerivAt
  have hDer:= (hF.comp z hDiv).const_mul (A c)
  have hEq:A c*(deriv F (z/A c)*(1/(A c)))=deriv F (z/A c):=by field_simp [hA] <;> ring
  have hD:HasDerivAt (normalizedReturn d p A c) (deriv F (z/A c)) z:=by
    rw [←hEq]
    exact hDer
  exact hD.deriv

theorem actual_hyperbolic_scalar_graph_iff {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(hUp:IsCompact (closure Up))(a c₀:ℂ)
    (hStrict:c₀∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){y:ℂ}{V:Set ℂ}
    (hV:IsOpen V)
    (q:ℂ→Tan d V)(ξ μ:Tan d V→ℂ)(ζ «λ»:ℂ→ℂ)
    (hReturn:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c))
       (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure V))
    (hScale:∀ᶠ c in 𝓝 c₀,coeffScale d n σ c≠0)
    (hPhysical:∀ᶠ c in 𝓝 c₀,ξ (q c)∈V∧
      fn (q c) (ξ (q c))=ξ (q c)∧
      μ (q c)=deriv (fn (q c)) (ξ (q c))∧‖μ (q c)‖<1)
    (hModel:∀ᶠ b in 𝓝 y,criticalIter d b (ζ b)=ζ b∧ζ b≠0∧
      «λ» b=(d:ℂ)*(ζ b)^(d-1)∧‖«λ» b‖<1)
    (hSample:∀ᶠ c in 𝓝 c₀,∃b z:ℂ,criticalIter d b z=z∧
      (d:ℂ)*z^(d-1)=μ (q c)∧
      ∃K N:Set ℂ,K⊆X.Q∧IsOpen N∧K⊆N∧N⊆V∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
        J ''K=filledJuliaSet d b∧
        (∀u∈N,J (fn (q c) u)=criticalIter d b (J u))∧
        (∀ᵐ u:ℂ,u∈K→DifferentiableAt ℂ J u)):
    ∀ᶠ t in (𝓝 y)×ˢ𝓝 c₀,t.1∈Y→
      ((t.2,t.1)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y↔μ (q t.2)-«λ» t.1=0):=by
  have hOpen:=actual_model_openClass_isOpen X d (n+1) (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hUp a
  filter_upwards[tendsto_snd.eventually (hOpen.mem_nhds hStrict),
    tendsto_snd.eventually hReturn,tendsto_snd.eventually hScale,
    tendsto_snd.eventually hPhysical,tendsto_fst.eventually hModel,
    tendsto_snd.eventually hSample] with t htStrict htRet htScale htPhys htModel htSample htY
  obtain ⟨hξV,hξFix,hμEq,hμAtt⟩:=htPhys
  obtain ⟨hζFix,hζ0,hLambdaArgEq,hLambdaArgAtt⟩:=htModel
  constructor
  · intro hΓ
    let α:=coeffScale d n σ t.2
    let z:=ξ (q t.2)
    let x:=z/α
    have hx:(criticalIter d t.2)^[n+1] x=x:=by
      have he:=htRet (subset_closure hξV)
      change fn (q t.2) z=α*((criticalIter d t.2)^[n+1]) (z/α) at he
      rw[hξFix] at he
      apply mul_left_cancel₀ htScale
      rw[←he]
      change z=α*(z/α)
      exact (mul_div_cancel₀ z (show α≠0 from htScale)).symm
    have hμ:μ (q t.2)=deriv ((criticalIter d t.2)^[n+1]) x:=by
      rw[hμEq]
      have hEq:fn (q t.2)=ᶠ[𝓝 z]normalizedReturn d (n+1) (coeffScale d n σ) t.2:=
        Filter.eventually_of_mem (hV.mem_nhds hξV) (fun w hw=>htRet (subset_closure hw))
      rw[hEq.deriv_eq,actual_normalized_return_deriv_eq htScale]
    have hAtt:‖(d:ℂ)*(ζ t.1)^(d-1)‖<1:=hLambdaArgEq ▸ hLambdaArgAtt
    have hAttX:‖deriv ((criticalIter d t.2)^[n+1]) x‖<1:=hμ ▸ hμAtt
    have hE:=actual_eligible_hyperbolic_multiplier_eq hd X σ L Up a t.2 hΓ hζFix hAtt hx hAttX
    exact sub_eq_zero.2 (hμ.trans (hE.trans hLambdaArgEq.symm))
  · intro hZero
    obtain ⟨b,z,hzFix,hzMu,K,N,hKQ,hNo,hKN,hNV,J,β,hJ,hJ0,hMap,hConj,hHybrid⟩:=htSample
    have hEqual:(d:ℂ)*(ζ t.1)^(d-1)=(d:ℂ)*z^(d-1):=
      hLambdaArgEq.symm.trans ((sub_eq_zero.1 hZero).symm.trans hzMu.symm)
    have hz0:z≠0:=by
      intro hz
      rw[hz,zero_pow (by omega),mul_zero] at hEqual
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hζ0) hEqual
    have hPhysicalConj:∀u∈N,J (normalizedReturn d (n+1) (coeffScale d n σ) t.2 u)=criticalIter d b (J u):=by
      intro u hu
      rw[←htRet (subset_closure (hNV hu))]
      exact hConj u hu
    exact actual_hyperbolic_multiplier_zero_eligible hd hp X σ L Up a t.2 htStrict htY (hYM htY)
      hζFix hzFix hz0 hEqual hKQ hNo hKN hJ hJ0 hMap hPhysicalConj hHybrid

end GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
