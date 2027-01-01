/- Genuine nearby attracting fixed-multiplier samples carry global
hybrid coordinates whose model labels belong to one FINITE set
(positive period multiplier resultant), with a common collar and
quasiconformal bound. No injectivity of the polynomial multiplier
map or global straightening continuity is presumed. -/
module
public import GeneralMultibrot.ActualPrimitiveNearbyAttractingMarkedUniformFrame
public import GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
public import GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveNearbyAttractingMarkedUniformFrame
open GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
open GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
namespace GeneralMultibrot.ActualPrimitiveFiniteMultiplierHybridSamples
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_nearby_fixed_multiplier_hybrid_samples {d p N:ℕ}(hd:2≤d)(hp:0<p)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(q₀:Tan d X)
    (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    (hCritical:(0:ℂ)∈fill L)
    {b «λ»:ℂ}(hb:∀i<p,(fn q₀)^[i] b∈L.U)
    (hFix:(fn q₀)^[p] b=b)(hD:HasDerivAt ((fn q₀)^[p]) «λ» b)
    (hLambdaArg:‖«λ»‖<1)(hLambdaArg0:«λ»≠0)
    (hAttract:Tendsto (fun k:ℕ=>(fn q₀)^[p*k+N] 0) atTop (𝓝 b))
    (z:Tan d X→ℂ)(hZ:ContinuousAt z q₀)(hz:z q₀=b)
    (hPer:∀ᶠ q in 𝓝 q₀,(fn q)^[p] (z q)=z q)
    (mu:Tan d X→ℂ)
    (hMu:∀q,mu q=∏i∈Finset.range p,deriv (fn q) ((fn q)^[i] (z q))):
    ∃Δ≥1,∃ξ>0,
      ∀ᶠ q in 𝓝 q₀,mu q=«λ»→
        ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
        ∃a:ℂ,a∈multibrotSet d∧
          (∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill K=filledJuliaSet d a∧
          (∀ᵐ w:ℂ,w∈fill K→DifferentiableAt ℂ J w)∧
          (∀w,greenPotential d a (J w)<ξ→w∈K.U∧J (fn q w)=criticalIter d a (J w)):=by
  obtain ⟨ℓ,B,ρ,r,hℓ,hB,hρ,hρ1,hr,hFrames⟩:=
    actual_nearby_attracting_marked_uniform_frame hd hp hX hX0 q₀ L hUX hCritical
      hb hFix hD hLambdaArg hAttract
  obtain ⟨Δ,hΔ,hHybrid⟩:=actual_uniform_global_framed_hybrid hd hρ hρ1
    (div_pos hB hℓ) (show 0<(1:ℝ) by norm_num)
  have hNear:∀ᶠ q in 𝓝 q₀,z q∈ball b r:=hZ.tendsto.eventually_mem (hz.symm ▸ ball_mem_nhds b hr)
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  refine ⟨Δ,hΔ,1/(d:ℝ),div_pos one_pos hdR,?_⟩
  filter_upwards[hFrames,hPer,hNear] with q hFrame hP hZr hMuEq
  obtain ⟨K,hKU,hKV,hZero,hBasin,hSlo,hShi,hTlo,hThi,hBound⟩:=hFrame
  have hRat:‖deriv K.target.φ 0‖≤B/ℓ*‖deriv K.source.φ 0‖:=by
    exact hThi.trans (by rw[div_mul_eq_mul_div,le_div_iff₀ hℓ];nlinarith)
  obtain ⟨a,ha,O,hO,hKO,hOU,J,β,hJ,hJK,hJ0,hMap,hConj,hAE,hCollar⟩:=
    hHybrid K hZero hBound hRat
  have hInterior:z q∈interior (fill K):=hBasin hZr
  have hOrbit:∀i:ℕ,(fn q)^[i] (z q)∈fill K:=by
    intro i j
    rw[←iterate_add_apply]
    exact interior_subset hInterior (j+i)
  have hOrbO:∀i<p,(fn q)^[i] (z q)∈O:=fun i _=>hKO (hOrbit i)
  have hOrbX:∀i<p,(fn q)^[i] (z q)∈X:=fun i hi=>hUX (subset_closure
    (hKU (hOU (hOrbO i hi))))
  have hDq:HasDerivAt ((fn q)^[p]) (mu q) (z q):=by
    rw[hMu]
    exact actual_iterate_derivative_product hX p hOrbX
  have hMul:=actual_marked_hybrid_multiplier_eq hO hJ hAE
    ((fn_diff q).1.mono (hOU.trans (hKU.trans (subset_closure.trans hUX))))
    hConj hInterior hOrbO hP hDq.differentiableAt (differentiable_iterate d a p _)
  rw[hDq.deriv,hMuEq,deriv_iterate_eq_cycleMultiplier] at hMul
  have hIter:∀i,(criticalIter d a)^[i] (J (z q))=J ((fn q)^[i] (z q)):=by
    intro i
    induction i with
    |zero=>rfl
    |succ i ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hConj _ (hKO (hOrbit i))]
  have hPeriodic:PeriodicPointOfPeriod d a (J (z q)) p:=by
    refine ⟨hp,?_⟩
    change (criticalIter d a)^[p] (J (z q))=J (z q)
    rw[hIter,hP]
  have hC:∀w,greenPotential d a (J w)<1/(d:ℝ)→w∈K.U∧J (fn q w)=criticalIter d a (J w):=by
    intro w hw
    obtain ⟨v,hv,he⟩:=hCollar hw
    have hwO:w∈O:=J.injective he ▸ hv
    exact ⟨hOU hwO,hConj w hwO⟩
  exact ⟨K,hKU,hKV,hZero,a,ha,⟨J (z q),hPeriodic,hMul.symm⟩,
    J,β,hJ,hJK,hJ0,hMap,hAE,hC⟩
end GeneralMultibrot.ActualPrimitiveFiniteMultiplierHybridSamples
