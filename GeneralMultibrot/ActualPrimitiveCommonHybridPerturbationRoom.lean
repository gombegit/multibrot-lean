/- Both the regular original-frame hybrids and the later common-frame
small perturbation hybrids are bounded by ONE preselected Δ and
ONE preselected positive collar ξ. This prevents a later increase
of the reverse-class radius hypothesis after chart election. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformPerturbationResewing
public import GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
public import GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
open GeneralMultibrot.ActualPrimitiveUniformPerturbationResewing
open GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
namespace GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
set_option maxHeartbeats 4000000

structure PerturbationRoom {d:ℕ}(b B ρ Δ ξ:ℝ) where
  σ:ℝ
  ρ₀:ℝ
  b₀:ℝ
  M₀:ℝ
  sigmaHalf:(1:ℝ)/2<σ
  sigmaLt:σ<1
  rhoNonneg:0≤ρ₀
  rhoSmall:ρ₀<σ^d
  bPos:0<b₀
  MPos:0<M₀
  compactFrame:∀{G:ℂ→ℂ}(L:Frame d G)
    (hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
    (hSrc:b≤‖deriv L.source.φ 0‖)(hTar:‖deriv L.target.φ 0‖≤B),
    ∃M:Frame d G,closure M.U⊆L.U∧closure M.V⊆L.V∧fill M=fill L∧
      (∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)∧
      b₀≤‖deriv M.source.φ 0‖∧
      (∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀)
  resew:∀{y:ℂ}(hy:y∈multibrotSet d){F:ℂ→ℂ}(M:Frame d F)(hZero:(0:ℂ)∈fill M)
    (hCut:∀z∈closure M.U,‖M.target.ψ z‖≤(1+ρ₀/σ^d)/2)
    (hRat:‖deriv M.target.φ 0‖≤(4*M₀/b₀)*‖deriv M.source.φ 0‖)
    (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
    (hJ₀Img:J₀ ''fill M=filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)
    (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
    (hAE₀:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J₀ z),
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''fill M=filledJuliaSet d y∧
      (∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z))

theorem actual_common_hybrid_perturbation_room {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hρ:0≤ρ)(hρ1:ρ<1):
    ∃Δ ξ:ℝ,1≤Δ∧0<ξ∧CorridorHybridFactory d b B C ρ Δ ξ∧
      Nonempty (PerturbationRoom (d:=d) b B ρ Δ ξ):=by
  have hPow:Continuous (fun t:ℝ=>t^d):=continuous_id.pow d
  have hrPow:∀ᶠ r in 𝓝[<] (1:ℝ),ρ<r^d:=
    (hPow.continuousAt.eventually (Ioi_mem_nhds (show ρ<(1:ℝ)^d by simpa using hρ1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hρr⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1))).and hrPow).exists
  obtain ⟨s,σ,ρ₀,b₀,M₀,Δp,ξp,hrs,hsh,hs1,hρs,hρ₀,hσh,hσ1,hρσ,hb₀,hM₀,hΔp,hξp,hCompact,hResew⟩:=
    actual_uniform_perturbation_resewing_constants hd hb hB hr.1 hr.2 hρ hρ1
  obtain ⟨Δr,ξr,hΔr,hξr,hRegular⟩:=actual_uniform_corridor_frame_hybrid_room hd (C:=C) hb hB hρ hρ1
  let Δ:=max Δp Δr
  let ξ:=min ξp ξr
  refine ⟨Δ,ξ,hΔp.trans (le_max_left _ _),lt_min hξp hξr,?_,⟨⟨σ,ρ₀,b₀,M₀,hσh,hσ1,hρ₀,hρσ,hb₀,hM₀,?_,?_⟩⟩⟩
  · intro Y hYM T
    obtain ⟨J,β,hJ,hJK,hJ0,hMap,hAE,hRoom,hConj⟩:=hRegular hYM T
    exact ⟨J,β,hJ,hJK.trans (le_max_right _ _),hJ0,hMap,hAE,
      fun z hz=>hRoom z (hz.trans_le (min_le_right _ _)),
      fun z hz=>hConj z (hz.trans_le (min_le_right _ _))⟩
  · intro G L hCut hSrc hTar
    have hFill:=actual_frame_core_strict_inner_disk (by omega:0<d) L hr.1 hr.2 hρr hCut
    exact hCompact L hCut (hFill.trans (image_mono ball_subset_closedBall)) hSrc hTar
  · intro y hy F M hZero hCut hRat J₀ β₀ hJ₀ hJ₀0 hImg O hO hKO hConj hAE
    obtain ⟨J,β,hJ,hJK,hJ0,hMap,hAE',hConj'⟩:=hResew hy M hZero hCut hRat J₀ β₀ hJ₀ hJ₀0 hImg hO hKO hConj hAE
    exact ⟨J,β,hJ,hJK.trans (le_max_left _ _),hJ0,hMap,hAE',
      fun z hz=>hConj' z (hz.trans_le (min_le_left _ _))⟩

end GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
