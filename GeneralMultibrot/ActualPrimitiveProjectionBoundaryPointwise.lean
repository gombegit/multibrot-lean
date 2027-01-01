/- Moving-label pointwise convergence for the same fixed output
physical slice of an actual boundary-label projection. Genuine
normalized mates are constructed on every subsequence, on the same
physical output, and compared through actual full high exterior
maps; only a fixed exterior mark removes finite root rotations.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectionBoundaryMates
public import GeneralMultibrot.ActualPrimitiveMovingLabelPointwiseComparison
public import GeneralMultibrot.ActualPrimitiveUniformExternalMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveProjectionBoundaryMates
open GeneralMultibrot.ActualPrimitiveMovingLabelPointwiseComparison
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily (matedGreen)
namespace GeneralMultibrot.ActualPrimitiveProjectionBoundaryPointwise
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_projection_boundary_pointwise
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d)){H:ℂ≃ₜℂ}(hH0:H 0=0)
    {X:Set ℂ}(hX:IsOpen X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)(hCap:cap d y H ξ⊆X)
    {χ:ℂ→ℝ}(hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:Tan d X}(hq:q∈ball q₀ P.ε)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hlLim:Tendsto labels atTop (𝓝 y))
    (J:ℕ→ℂ≃ₜℂ)(β:ℕ→BeltramiCoeff)(L:ℕ→ℂ→ℂ)
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJ0:∀j,J j 0=0)
    (hHybrid:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J j) z)
    (hHol:∀j,DifferentiableOn ℂ (conjugateIter d (labels j) (J j))
      (J j '' {z|greenPotential d (labels j) z<h}))
    (hNrm:∀j,Nrm d (conjugateIter d (labels j) (J j)))
    (hL:∀j z,c/(d:ℝ)<greenPotential d (labels j) z→
      L j (J j z)=P.Φ q (H (cross d hd (labels j) y z)))
    (hLhol:∀j,DifferentiableOn ℂ (L j) (J j '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    (hLinj:∀j,InjOn (L j) (J j '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    {ε δ:ℝ}(hε:0<ε)(hIso:∀«λ»:ℂ,«λ»^(d-1)=1→‖«λ»-1‖<ε→«λ»=1)
    (hδ:0<δ){mark:ℂ}(hm:mark≠0)(hmExt:mark∉filledJuliaSet d y)
    (hRatio:∀x y:ℂ,dist x (H mark)<δ→dist y (H mark)<δ→‖x/y-1‖<ε)
    (hOldMark:dist (P.J q mark) (H mark)<δ)
    (hNewMark:∀ᶠ j in atTop,dist (J j mark) (H mark)<δ):
    let W:=cap d y H e
    ∀g:ℕ→Tan d W,
      (∀j,EqOn (fn (g j)) (conjugateIter d (labels j) (J j)) (closure W))→
      Tendsto g atTop (𝓝 (P.proj q)):=by
  dsimp only
  intro g hg
  let W:=cap d y H e
  let s:=c/(d:ℝ)
  have hh:0<h:=ha'.trans (haa.trans hah)
  have hc:0<c:=hh.trans (hhb.trans hbc)
  have hs:0<s:=div_pos hc (by positivity)
  have hsh:s<h:=hce.trans heh
  have he:0<e:=hs.trans hce
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hWz⟩:=actual_mated_open_cap hd hyM H he
  have hW0:(0:ℂ)∈W:=hH0 ▸ hWz
  have hHeight:∀j z,s<greenPotential d (labels j) z→
      s<greenPotential d y (cross d hd (labels j) y z):=by
    intro j z hz
    have hExt:z∉filledJuliaSet d (labels j):=by
      intro he
      rw[greenPotential_zero_of_mem_filled hd he] at hz;linarith only [hz,hs]
    rwa[(cross_green_inverse hd (hl j) hyM z hExt).2.1]
  apply actual_moving_label_pointwise_from_mates_of_isolation hd hε hIso hWo hW0 hl
    H (P.J q) (P.Φ q) (P.L q) hsh (P.Leq q hq) (P.Lhol q hq)
    (fun j=>cross d hd (labels j) y) hHeight
    J β L hJ hJ0 hHybrid hHol hNrm hL hLhol hLinj g (P.proj q) hg
  intro φ hφ
  obtain ⟨ψ,hψ,f,R,βR,hf,hMarked,hData⟩:=actual_projection_boundary_mates hd hy hH0 hX hBase
    ha' haa hah hhb hbc hcξ had hce heh hCap hPlateau hHigh P hq
    (fun j=>hl (φ j)) (fun j=>hlNe (φ j)) (hlLim.comp hφ.tendsto_atTop)
  let Iinv(j:ℕ):ℂ→ℂ:=P.J q∘cross d hd (labels (φ (ψ j))) y∘(R j).symm
  refine ⟨ψ,hψ,R,βR,Iinv,f,hf,fun j=>(hData j).1,
    fun j=>(hData j).2.1,fun j=>(hData j).2.2.1,fun j=>(hData j).2.2.2.1,
    fun j=>(hData j).2.2.2.2.1,?_,?_,fun j=>(hData j).2.2.2.2.2.1,mark,hm,?_⟩
  · intro j z hz
    simp[Iinv]
  · intro j
    apply (hData j).2.2.2.2.2.2.mono
    apply image_mono
    intro z hz he
    change s < greenPotential d (labels (φ (ψ j))) z at hz
    rw[greenPotential_zero_of_mem_filled hd he] at hz;linarith only [hz,hs]
  · have hNear:∀ᶠ j in atTop,dist (R j mark) (H mark)<δ:=
      (hMarked mark hmExt).eventually_mem (isOpen_ball.mem_nhds (mem_ball.2 hOldMark))
    filter_upwards[hNear,(hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually hNewMark] with j hj hj'
    exact hRatio _ _ hj' hj
end GeneralMultibrot.ActualPrimitiveProjectionBoundaryPointwise
