/- From a true normalized mated attracting fixedpoint germ (including
the superattracting fixedpoint), construct the analytic scalar branch
and ALL nearby connected actual hybrid samples on the same physical
cap. No canonical projector or nonzero centered derivative needed. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedAttractingFixedOrbitAll
public import GeneralMultibrot.ActualPrimitiveSingleFrameBounds
public import GeneralMultibrot.ActualPrimitiveAttractingFixedBranchIncludingCenter
public import GeneralMultibrot.ActualPrimitiveUniformAttractingHybridSamplesIncludingCenter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveSingleFrameBounds
open GeneralMultibrot.ActualPrimitiveMatedAttractingFixedOrbitAll
open GeneralMultibrot.ActualPrimitiveAttractingFixedBranchIncludingCenter
open GeneralMultibrot.ActualPrimitiveUniformAttractingHybridSamplesIncludingCenter
namespace GeneralMultibrot.ActualPrimitiveMatedAttractingScalarSamplesAll
set_option maxHeartbeats 4000000

theorem actual_mated_attracting_scalar_samples_all
    {d:ℕ}(hd:2≤d){y w:ℂ}(hy:y∈multibrotSet d)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {V:Set ℂ}(hV:IsOpen V)(hV0:(0:ℂ)∈V)(hVb:Bornology.IsBounded V)
    (q₀:Tan d V)(hConj:EqOn (fn q₀) (conjugateIter d y H) V)
    {t:ℝ}(ht:0<t)(hCap:{z:ℂ|matedGreen d y H z<t}⊆V):
    ∃ξ μ:Tan d V→ℂ,AnalyticAt ℂ ξ q₀∧ξ q₀=H w∧
      (∀ᶠ q in 𝓝 q₀,fn q (ξ q)=ξ q∧ξ q∈V)∧
      (∀q,μ q=deriv (fn q) (ξ q))∧
      AnalyticAt ℂ μ q₀∧μ q₀=(d:ℂ)*w^(d-1)∧
      (∀ᶠ q in 𝓝 q₀,‖μ q‖<1)∧
      ∀ᶠ q in 𝓝 q₀,∃a z:ℂ,a∈multibrotSet d∧criticalIter d a z=z∧
        (d:ℂ)*z^(d-1)=μ q∧
        ∃K N:Set ℂ,K⊆V∧IsOpen N∧K⊆N∧N⊆V∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
          J ''K=filledJuliaSet d a∧
          (∀u∈N,J (fn q u)=criticalIter d a (J u))∧
          (∀ᵐ u:ℂ,u∈K→DifferentiableAt ℂ J u):=by
  let r:=t/(2*(d:ℝ))
  have hr:0<r:=by dsimp[r];positivity
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdr:(d:ℝ)*r<t:=by dsimp[r];field_simp;linarith
  have hCapR:{z:ℂ|matedGreen d y H z≤(d:ℝ)*r}⊆V:=fun z hz=>hCap (hz.trans_lt hdr)
  obtain ⟨L,hU,hT,hUV,hFill,hZero⟩:=actual_mated_tan_proper_frame hd hy H hH0 hV hV0 q₀ hr hCapR hConj
  obtain ⟨ρ,σ,b,M,hρ,hσ,hσ1,hρσ,hb,hM,hBound,hSource,hTarget⟩:=
    actual_single_frame_bounds (by omega:0<d) L
  obtain ⟨N,hCritical,hHU,hFix,hD,hAttr⟩:=
    actual_mated_attracting_fixed_orbit_all hd hy hw hAtt hV hV0 q₀ L hUV hH hH0 hFill.symm hHAE hConj
  have hHV:H w∈V:=hUV (subset_closure hHU)
  have hAt':‖deriv (fn q₀) (H w)‖<1:=hD.deriv.symm ▸ hAtt
  obtain ⟨ξ,μ,hξ,hξ0,hξFix,hμ,hμAn,hμ0⟩:=
    actual_attracting_fixed_branch_including_center (by omega:0<d) hV hV0 hVb q₀ hHV hFix hAt'
  have hμBase:μ q₀=(d:ℂ)*w^(d-1):=hμ0.trans hD.deriv
  have hμAtt:∀ᶠ q in 𝓝 q₀,‖μ q‖<1:=
    (hμAn.continuousAt.norm.tendsto).eventually_mem (Iio_mem_nhds (hμBase.symm ▸ hAtt))
  obtain ⟨Δ,hΔ,hSamples⟩:=actual_uniform_nearby_attracting_hybrid_samples_including_center hd hρ hσ hσ1 hρσ hb hM
  have hμProd:∀q,μ q=∏i∈Finset.range (1:ℕ),deriv (fn q) ((fn q)^[i] (ξ q)):=by
    intro q
    simpa using hμ q
  have hOrb:∀i<1,(fn q₀)^[i] (H w)∈L.U:=by
    intro i hi
    have :i=0:=by omega
    subst i
    simpa using hHU
  have hFix':(fn q₀)^[1] (H w)=H w:=by simpa using hFix
  have hD':HasDerivAt ((fn q₀)^[1]) ((d:ℂ)*w^(d-1)) (H w):=by simpa using hD
  have hAttr':Tendsto (fun k:ℕ=>(fn q₀)^[1*k+N] 0) atTop (𝓝 (H w)):=by simpa using hAttr
  have hs:=hSamples (p:=1) (N:=N) (by omega:0<1) hV hV0 q₀ L hUV hCritical
    hBound hSource hTarget hOrb hFix' hD' hAtt hAttr' ξ hξ.continuousAt hξ0
    (hξFix.mono fun q hq=>by simpa using hq.1) μ hμProd
  refine ⟨ξ,μ,hξ,hξ0,hξFix,hμ,hμAn,hμBase,hμAtt,?_⟩
  filter_upwards[hs] with q hq
  obtain ⟨K,hKU,hKV,hK0,hInterior,a,ha,⟨z,hz,hMul⟩,J,β,hJ,hJK,hJ0,hMap,hAE,hCollar⟩:=hq
  let O:={u:ℂ|greenPotential d a (J u)<1/(d:ℝ)}
  have hO:IsOpen O:=isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk J.continuous)) continuous_const
  have hKO:fill K⊆O:=fun u hu=>by
    change greenPotential d a (J u)<1/(d:ℝ)
    rw[greenPotential_zero_of_mem_filled hd (hMap ▸ mem_image_of_mem _ hu)]
    positivity
  have hOV:O⊆V:=fun u hu=>hUV (subset_closure (hKU ((hCollar u hu).1)))
  have hz':criticalIter d a z=z:=by simpa [orbitPoint] using hz.2
  refine ⟨a,z,ha,hz',by simpa using hMul,fill K,O,hKO.trans hOV,hO,hKO,hOV,
    J,β,hJ,hJ0,hMap,fun u hu=>(hCollar u hu).2,hAE⟩
end GeneralMultibrot.ActualPrimitiveMatedAttractingScalarSamplesAll
