/- Genuine local physical/model multiplier scalar at ANY attracting
model graph point, including the actual zero center. The graph may
use a heterogeneous physical chart and an arbitrary independently
chosen normalized proper return. At zero the scalar has exact
order d−1, from the checked original multiplier-center theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoom
public import GeneralMultibrot.ActualPrimitiveMatedAttractingScalarSamplesAll
public import GeneralMultibrot.ActualPrimitiveAttractingScalarGraphIncludingCenter
public import GeneralMultibrot.ActualPrimitiveModelFixedBranchIncludingCenter
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.ActualPrimitiveHyperbolicScalarNontrivial
public import GeneralMultibrot.ActualPrimitiveNormalizedCenterMultiplierExisting
public import GeneralMultibrot.ActualPrimitiveCenterLimitScaleExact
public import GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoom
open GeneralMultibrot.ActualPrimitiveMatedAttractingScalarSamplesAll
open GeneralMultibrot.ActualPrimitiveAttractingScalarGraphIncludingCenter
open GeneralMultibrot.ActualPrimitiveModelFixedBranchIncludingCenter
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveHyperbolicScalarNontrivial
open GeneralMultibrot.ActualPrimitiveNormalizedCenterMultiplierExisting
open GeneralMultibrot.ActualPrimitiveCenterLimitScaleExact
open GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
set_option maxHeartbeats 3800000

theorem actual_eligible_attracting_local_scalar_all_full
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ)(Up:Set ℂ)(hUp:IsCompact (closure Up))(a:ℂ)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){c₀ y w:ℂ}
    (hΓ:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)
    (hStrict:c₀∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    ∃M «λ» x ζ:ℂ→ℂ,AnalyticAt ℂ M c₀∧AnalyticAt ℂ «λ» y∧M c₀=«λ» y∧
      AnalyticAt ℂ x c₀∧AnalyticAt ℂ ζ y∧
      (∀ᶠ c in 𝓝 c₀,PeriodicPointOfPeriod d c (x c) (n+1)∧
        M c=cycleMultiplier d c (x c) (n+1)∧‖M c‖<1)∧
      (∀ᶠ t in 𝓝 y,PeriodicPointOfPeriod d t (ζ t) 1∧
        «λ» t=cycleMultiplier d t (ζ t) 1∧‖«λ» t‖<1)∧
      (¬∀ᶠ c in 𝓝 c₀,M c-«λ» y=0)∧
      (∀ᶠ t in (𝓝 y)×ˢ𝓝 c₀,t.1∈Y→
        ((t.2,t.1)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y↔M t.2-«λ» t.1=0))∧
      (y=0→analyticOrderAt (fun c=>M c-«λ» y) c₀=(d-1:ℕ)):=by
  have hyM:y∈multibrotSet d:=hYM hΓ.1
  obtain ⟨hA0,H,βH,hH,hH0,hHAE,V,hV,hVb,hV0,hVQ,s,hs,hCap,hConj⟩:=
    actual_eligible_normalized_hybrid_room hd X σ L Up a hyM hΓ
  let A:=coeffScale d n σ
  let S:Set ℂ:={c|A c≠0}
  have hS:IsOpen S:=isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const
  have hcS:c₀∈S:=hA0
  have hSA:∀c∈S,(scalePolynomial d n σ).eval c≠0:=fun c hc=>hc
  obtain ⟨q,hq,hRet⟩:=actual_original_normalized_Banach_family hd σ hσ hVb hSA
  have hRet':∀ᶠ c in 𝓝 c₀,EqOn (fn (q c)) (normalizedReturn d (n+1) A c) (closure V):=
    Filter.eventually_of_mem (hS.mem_nhds hcS) fun _ hc=>hRet _ hc
  have hScale:∀ᶠ c in 𝓝 c₀,A c≠0:=hS.mem_nhds hcS
  have hBase:EqOn (fn (q c₀)) (conjugateIter d y H) V:=fun z hz=>
    (hRet _ hcS (subset_closure hz)).trans (hConj (subset_closure hz))
  obtain ⟨ξ,μ,hξ,hξ0,hξFix,hμ,hμAn,hμBase,hμAtt,hSamples⟩:=
    actual_mated_attracting_scalar_samples_all hd hyM hw hAtt hH hH0 hHAE
      hV hV0 hVb (q c₀) hBase hs hCap
  obtain ⟨ζ,«λ»,hζ,hζ0,hLambdaArg,hLambdaArgEq,hModel⟩:=actual_model_fixed_branch_including_center hd hw hAtt
  let M:=μ∘q
  have hMA:AnalyticAt ℂ M c₀:=hμAn.comp (hq _ hcS)
  have hVal:M c₀=«λ» y:=by change μ (q c₀)=«λ» y;rw[hμBase,hLambdaArgEq,hζ0]
  have hQCont:= (hq _ hcS).continuousAt.tendsto
  have hFixed:∀ᶠ c in 𝓝 c₀,ξ (q c)∈V∧fn (q c) (ξ (q c))=ξ (q c)∧
      μ (q c)=deriv (fn (q c)) (ξ (q c)):=by
    filter_upwards[hQCont.eventually hξFix] with c hc
    exact ⟨hc.2,hc.1,hμ (q c)⟩
  have hPhysical:∀ᶠ c in 𝓝 c₀,ξ (q c)∈V∧fn (q c) (ξ (q c))=ξ (q c)∧
      μ (q c)=deriv (fn (q c)) (ξ (q c))∧‖μ (q c)‖<1:=by
    filter_upwards[hFixed,hQCont.eventually hμAtt] with c hc hA
    exact ⟨hc.1,hc.2.1,hc.2.2,hA⟩
  have hSample:∀ᶠ c in 𝓝 c₀,∃b z:ℂ,criticalIter d b z=z∧
      (d:ℂ)*z^(d-1)=μ (q c)∧
      ∃K N:Set ℂ,K⊆X.Q∧IsOpen N∧K⊆N∧N⊆V∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
        J ''K=filledJuliaSet d b∧
        (∀u∈N,J (fn (q c) u)=criticalIter d b (J u))∧
        (∀ᵐ u:ℂ,u∈K→DifferentiableAt ℂ J u):=by
    filter_upwards[hQCont.eventually hSamples] with c hc
    obtain ⟨b,z,hb,hz,hMu,K,N,hKV,hN,hKN,hNV,J,β,hJ,hJ0,hMap,hC,hAE⟩:=hc
    exact ⟨b,z,hz,hMu,K,N,hKV.trans (subset_closure.trans hVQ),hN,hKN,hNV,J,β,hJ,hJ0,hMap,hC,hAE⟩
  have hGraph:=actual_attracting_scalar_graph_iff_including_center hd hp X σ L Up hUp a c₀
    hStrict hYM hV q ξ μ ζ «λ» hRet' hScale hPhysical
    (hModel.mono fun t ht=>⟨ht.1,hLambdaArgEq t,ht.2⟩) hSample
  let x(c:ℂ):ℂ:=ξ (q c)/A c
  have hAA:AnalyticAt ℂ A c₀:=(scalePolynomial d n σ).differentiable.analyticAt _
  have hxA:AnalyticAt ℂ x c₀:=(hξ.comp (hq _ hcS)).div hAA hA0
  have hP:=actual_normalized_physical_fixed_multiplier hV q ξ μ hRet' hScale hFixed
  have hPPhys:∀ᶠ c in 𝓝 c₀,PeriodicPointOfPeriod d c (x c) (n+1)∧
      M c=cycleMultiplier d c (x c) (n+1)∧‖M c‖<1:=by
    filter_upwards[hP,hPhysical] with c hc hAttr
    exact ⟨⟨by omega,hc.1⟩,hc.2,hAttr.2.2.2⟩
  have hPModel:∀ᶠ t in 𝓝 y,PeriodicPointOfPeriod d t (ζ t) 1∧
      «λ» t=cycleMultiplier d t (ζ t) 1∧‖«λ» t‖<1:=by
    filter_upwards[hModel] with t ht
    exact ⟨⟨by omega,by simpa [orbitPoint] using ht.1⟩,by rw[hLambdaArgEq,cycleMultiplier_one],ht.2⟩
  refine ⟨M,«λ»,x,ζ,hMA,hLambdaArg,hVal,hxA,hζ,hPPhys,hPModel,actual_hyperbolic_multiplier_parameter_nontrivial hd
    (by omega:0<n+1) hV q ξ μ hRet' hScale hFixed, hGraph,?_⟩
  intro hy
  have hw0:w=0:=by
    by_contra hn
    have he:w^d=w:=by simpa[criticalIter,hy] using hw
    have hp:w^(d-1)=1:=by
      apply mul_right_cancel₀ hn
      rwa[←pow_succ,Nat.sub_add_cancel (by omega:1≤d),one_mul]
    rw[hp,mul_one] at hAtt
    have :‖(d:ℂ)‖≥1:=by rw[Complex.norm_natCast];exact_mod_cast (show 1≤d by omega)
    exact not_lt_of_ge this hAtt
  have hLambdaArg0:«λ» y=0:=by rw[hLambdaArgEq,hζ0,hw0,zero_pow (by omega:d-1≠0),mul_zero]
  have hP0:normalizedReturn d (n+1) A c₀ 0=0:=by
    rw[hConj (subset_closure hV0),conjugateIter]
    have hI0:H.symm 0=0:=H.injective (by rw[H.apply_symm_apply,hH0])
    rw[hI0,criticalIter_zero (by omega:0<d),hy,hH0]
  have hc0:criticalOrbit d c₀ (n+1)=0:=by
    apply (mul_eq_zero.1 ?_).resolve_left hA0
    simpa[normalizedReturn,criticalOrbit] using hP0
  have hCenter:=actual_center_of_nonzero_scale_zero_orbit hA0 hc0
  have hξZero:ξ (q c₀)=0:=by rw[hξ0,hw0,hH0]
  have hOrd:=actual_normalized_center_multiplier_order_existing hd hCenter hAA hA0 hV q
    (hq _ hcS) ξ μ hξ hξZero hRet' hFixed
  simpa[M,Function.comp_def,hLambdaArg0] using hOrd
end GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
