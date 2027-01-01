/- Direct uniform sample generator for actual noncenter mated
models: one QC constant for all base periods and labels, actual
analytic multiplier graph on each normalized full Tan slice and
actual marked hybrid data of every nearby same-multiplier germ. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformFiniteMultiplierHybridSamples
public import GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveUniformFiniteMultiplierHybridSamples
open GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
namespace GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_uniform_mated_noncenter_multiplier_samples {d:ℕ}(hd:2≤d)
    {ρ₀ σ b₀ M₀:ℝ}(hρ0:0≤ρ₀)(hσ0:(1:ℝ)/2<σ)(hσ1:σ<1)(hσρ:ρ₀<σ^d)
    (hb₀:0<b₀)(hM₀:0<M₀):
    ∃Δ≥1,∀{p:ℕ}{y w:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
      (hp:ExactPeriodicPoint d y w p)
      (hAtt:‖cycleMultiplier d y w p‖<1)(hMul0:cycleMultiplier d y w p≠0)
      {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)(q₀:Tan d X)
      (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
      (hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ₀)
      (hSource:b₀≤‖deriv L.source.φ 0‖)
      (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv L.target.φ α‖≤M₀)
      {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
      (hMap:H ''filledJuliaSet d y=fill L)
      (hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
      (hConj:EqOn (fn q₀) (conjugateIter d y H) X),
      ∃mu:Tan d X→ℂ,AnalyticAt ℂ mu q₀∧mu q₀=cycleMultiplier d y w p∧
        fderiv ℂ mu q₀≠0∧
        ∀ᶠ q in 𝓝 q₀,mu q=mu q₀→
          ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
            ∃a:ℂ,a∈multibrotSet d∧
            (∃w':ℂ,PeriodicPointOfPeriod d a w' p∧cycleMultiplier d a w' p=mu q₀)∧
            ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
              J ''fill K=filledJuliaSet d a∧
              (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
              (∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈K.U∧J (fn q z)=criticalIter d a (J z)):=by
  obtain ⟨Δ,hΔ,hSamples⟩:=actual_uniform_nearby_fixed_multiplier_hybrid_samples hd
    hρ0 hσ0 hσ1 hσρ hb₀ hM₀
  refine ⟨Δ,hΔ,?_⟩
  intro p y w hy hy0 hp hAtt hMul0 X hX hX0 hXb q₀ L hUX hBound hSource hTarget
    H βH hH hH0 hMap hHAE hConj
  obtain ⟨N,hCritical,hCrit0,hOrb,hFix,hD,hb0,hDistinct,hReg,hProd,hAttract⟩:=
    actual_mated_noncenter_orbit_data hd hy hy0 hp hAtt hMul0 hX hX0 q₀ L hUX hH hH0 hMap hHAE hConj
  have hOrbX:∀i<p,(fn q₀)^[i] (H w)∈X:=fun i hi=>hUX (subset_closure (hOrb i hi))
  have hAt:‖∏i∈Finset.range p,deriv (fn q₀) ((fn q₀)^[i] (H w))‖<1:=hProd.symm ▸ hAtt
  obtain ⟨z,mu,v,hz,hz0,hPer,hMu,hMuAn,hNon⟩:=actual_noncenter_multiplier_submersion
    (by omega:0<d) hX hX0 hXb hp.1 q₀ (H w) hOrbX hFix hb0 hDistinct hReg hAt
  have hMu0:mu q₀=cycleMultiplier d y w p:=by rw[hMu q₀,hz0,hProd]
  have hMuN:fderiv ℂ mu q₀≠0:=by intro he;exact hNon (by rw[he];rfl)
  refine ⟨mu,hMuAn,hMu0,hMuN,?_⟩
  rw[hMu0]
  exact hSamples hp.1 hX hX0 q₀ L hUX hCritical hBound hSource hTarget hOrb hFix hD
    hAtt hMul0 hAttract z hz.continuousAt hz0 hPer mu hMu
end GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
