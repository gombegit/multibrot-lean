/- Fixed-label physical cross-chart transfer at the EXACT recovered
common frame. All analytic perturbations live in the same compact
operating Tan domain, the new tiny class uses a preselected quantitative
reseaming callback, and the old two scalars are not reselected. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonTinyScalarProvider
public import GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
public import GeneralMultibrot.ActualPrimitiveScalarUnitPhysicalSequenceRatio
public import GeneralMultibrot.ActualPrimitiveFrameChangeReturn
public import GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveCommonTinyScalarProvider
open GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
open GeneralMultibrot.ActualPrimitiveScalarUnitPhysicalSequenceRatio
open GeneralMultibrot.ActualPrimitiveFrameChangeReturn
open GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
namespace GeneralMultibrot.ActualPrimitiveRecoveredFramePhysicalScalarRatio
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_recovered_frame_physical_scalar_ratio
    {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)(hXb:Bornology.IsBounded X)(hX0:(0:ℂ)∈X)
    {p₀:Tan d X}{G:ℂ→ℂ}(M:Frame d G)
    (hMX:closure M.U⊆X)(hG:EqOn G (fn p₀) M.U)
    {r₀ ρ₀ σ b₀ M₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1)
    (hρ0:0≤ρ₀)(hρr:ρ₀<r₀^d)(hσ0:(1:ℝ)/2<σ)(hσ1:σ<1)(hσρ:ρ₀<σ^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hBound:∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)
    (hSource:b₀≤‖deriv M.source.φ 0‖)
    (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀)
    {y:ℂ}(hy:y∈frontier (multibrotSet d))(hy0:y≠0)
    (J:ℂ≃ₜℂ)(β:BeltramiCoeff)(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''fill M=filledJuliaSet d y)
    (hAE:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)(hOM:O⊆M.U)
    (hConj:∀z∈O,J (G z)=criticalIter d y (J z))
    (X₁ X₂:CopyCorridorRoomChart d hd)(D₁:BoundaryScalarDatum X₁)(D₂:BoundaryScalarDatum X₂)
    (hy₁:X₁.a=y)(hy₂:X₂.a=y)
    (hKQ₁:fill M⊆X₁.model.Q)(hKQ₂:fill M⊆X₂.model.Q)
    {Δ ξ R₁ R₂:ℝ}(hRev₁:ReverseAt D₁ Δ ξ R₁)(hRev₂:ReverseAt D₂ Δ ξ R₂)
    (hR₁:X₁.model.R<R₁)(hR₂:X₂.model.R<R₂)
    (hW₁:closure X₁.model.W⊆closure X)(hW₂:closure X₂.model.W⊆closure X)
    (hV₁:cap d X₁.a X₁.J.symm D₁.e⊆X)(hV₂:cap d X₂.a X₂.J.symm D₂.e⊆X)
    (hClose₁:∀z∈closure X₁.model.W,dist (fn p₀ z) (X₁.G z)≤X₁.model.R)
    (hClose₂:∀z∈closure X₂.model.W,dist (fn p₀ z) (X₂.G z)≤X₂.model.R)
    (hAna₁:AnalyticAt ℂ D₁.Ψ (tanRestrict hV₁ p₀))
    (hAna₂:AnalyticAt ℂ D₂.Ψ (tanRestrict hV₂ p₀))
    (hD₁:(fderiv ℂ D₁.Ψ (tanRestrict hV₁ p₀)).comp (tanRestrict hV₁)≠0)
    (hD₂:(fderiv ℂ D₂.Ψ (tanRestrict hV₂ p₀)).comp (tanRestrict hV₂)≠0)
    (hUniform:∀{F:ℂ→ℂ}(N:Frame d F)(hZero:(0:ℂ)∈fill N)
      (hCut:∀z∈closure N.U,‖N.target.ψ z‖≤(1+ρ₀/σ^d)/2)
      (hRat:‖deriv N.target.φ 0‖≤(4*M₀/b₀)*‖deriv N.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill N=filledJuliaSet d y)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill N⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill N=filledJuliaSet d y∧
        (∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z)))
    {c:ℕ→ℂ}{q:ℕ→ℂ→Tan d X}(hq:∀j,ContinuousAt (q j) (c j))
    (hLim:Tendsto (fun j=>q j (c j)) atTop (𝓝 p₀)):
    ∃κ>0,∀ε>0,∀ᶠ j in atTop,
      ‖D₁.Ψ (tanRestrict hV₁ (q j (c j)))‖<ε∧
      (∀ᶠ z in 𝓝 (c j),‖D₂.Ψ (tanRestrict hV₂ (q j z))‖≤
        κ*‖D₁.Ψ (tanRestrict hV₁ (q j z))‖):=by
  letI:=ActualPrimitiveBanachSlice.complete (by omega:0<d) hX hX0
  have h0M:(0:ℂ)∈M.U:=by
    have h0K:(0:ℂ)∈fill M:=by
      have hh:J 0∈J ''fill M:=by rw[hMap,hJ0];exact (mem_multibrotSet_iff_zero_mem_filled d y).1 ((isClosed_multibrotSet d).frontier_subset hy)
      obtain ⟨z,hz,he⟩:=hh
      exact J.injective he ▸ hz
    exact fill_sub_source M h0K
  obtain ⟨L,hLU,hLV,hSf,hSp,hTf,hTp,hω,hFill⟩:=actual_frame_change_return M hG h0M
  have hLUX:closure L.U⊆X:=by rwa[hLU]
  have hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ₀:=by rw[hLU,hTp];exact hBound
  have hSrc:b₀≤‖deriv L.source.φ 0‖:=by rwa[hSf]
  have hTar:∀α∈closedBall (0:ℂ) (1/2),‖deriv L.target.φ α‖≤M₀:=by rw[hTf];exact hTarget
  have hInner:=actual_frame_core_strict_inner_disk (by omega:0<d) L hr₀ hr₀1 hρr hCut
  have hLO:fill L⊆O:=by rwa[hFill]
  have hLOX:O⊆X:=hOM.trans (subset_closure.trans hMX)
  have hLConj:∀z∈O,J (fn p₀ z)=criticalIter d y (J z):=fun z hz=>by
    rw[←hG (hOM hz)]
    exact hConj z hz
  have hLMap:J ''fill L=filledJuliaSet d y:=by rwa[hFill]
  have hLAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z:=by rwa[hFill]
  have hLQ₁:fill L⊆X₁.model.Q:=by rwa[hFill]
  have hLQ₂:fill L⊆X₂.model.Q:=by rwa[hFill]
  obtain ⟨f,hf,hf0,hfD,hTiny⟩:=actual_common_tiny_scalar_provider hd hX hXb hX0
    L hLUX hr₀ hr₀1 hρ0 hσ0 hσ1 hσρ hb₀ hM₀ hCut hSrc hTar hInner
    hy hy0 J β hJ hJ0 hLMap hLAE hO X₁.model.Qopen X₂.model.Qopen hLO hLQ₁ hLQ₂ hLOX hLConj hUniform
  obtain ⟨u,hu,hu0,hUnit⟩:=actual_tiny_class_opposite_scalar_unit hd hX hX0 X₁ X₂ D₁ D₂ hy₁ hy₂ hRev₁ hRev₂
    hR₁ hR₂ hW₁ hW₂ hV₁ hV₂ hClose₁ hClose₂ hAna₁ hAna₂ hD₁ hD₂ hf hf0 hfD hTiny
  have hCont:ContinuousAt (D₁.Ψ∘tanRestrict hV₁) p₀:=
    hAna₁.continuousAt.comp (tanRestrict hV₁).continuous.continuousAt
  have hZ:D₁.Ψ (tanRestrict hV₁ p₀)=0:=by
    obtain ⟨K,hK,hK0,hK₁,hK₂,hInv,J,β,hJ,hJK,hJ0,hMap,hAE,hConj⟩:=
      hTiny.self_of_nhds hf0
    have hRev:=hRev₁ hK hK0 hK₁ hInv (fun z hz=>(hClose₁ z hz).trans hR₁.le)
      hJ hJK hJ0 (hy₁.symm ▸ hMap) hAE (hy₁.symm ▸ hConj)
      (tanRestrict hV₁ p₀) (fn_tanRestrict_eq hV₁ p₀)
    rw[D₁.literal,hRev,sub_self,map_zero]
  exact actual_scalar_unit_physical_sequence_ratio hCont hZ hu.continuousAt hUnit hq hLim
end GeneralMultibrot.ActualPrimitiveRecoveredFramePhysicalScalarRatio
