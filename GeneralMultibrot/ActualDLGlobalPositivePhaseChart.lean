/- The genuine positive-residue parent chart, a noncritical
phase tail followed by the globally normalized hybrid chart,
has a globally normalized homeomorphic extension agreeing on
an open neighborhood of its entire old compact little set. -/
module
public import GeneralMultibrot.ActualDLGlobalizeLocalUnivalent
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualDLGlobalizeLocalUnivalent GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildChartImages GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualGRLocalReturnShrink
namespace GeneralMultibrot.ActualDLGlobalPositivePhaseChart
set_option maxHeartbeats 1400000

/-- Exact global normalization for any true positive old residue.
The slope at infinity is unchanged, so simultaneous global
ray ordering uses the same positive orientation. -/
theorem actual_global_positive_phase_chart {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c a:ℂ}(P:MarkedReturnData d p c)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))(i:Fin p):
    let K:=(criticalIter d c)^[i.val+1] ''littleFill P.L
    let G:=(criticalIter d c)^[p-i.val-1]
    ∃H:ℂ≃ₜℂ,∃U:Set ℂ,IsOpen U∧K⊆U∧EqOn H (J∘G) U∧
      H ''K=filledJuliaSet d a∧Tendsto (fun z:ℂ=>H z/z) (cobounded ℂ) (𝓝 α):=by
  let f:=criticalIter d c
  let K:=f^[i.val+1] ''littleFill P.L
  let G:=f^[p-i.val-1]
  obtain ⟨V,V',hTail,hKC,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg
  obtain ⟨hK0c,hK0p,hK0f,hK0n⟩:=actual_little_fill_geometry hd hp P.L P.component P.bounded P.full P.skip P.zero
  have hRet:=actual_return_image_little_fill hd P.L P.component P.connected P.bounded P.zero
  obtain ⟨hKC',hKc,hKf⟩:=actual_arbitrary_phase_compact_full hd hp P.L hK0c hK0p hK0f P.zero hRet (i.val+1)
  have hKn:K.Nontrivial:=by
    have hh:(G ''K).Nontrivial:=hTail.symm ▸ hK0n
    obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hne⟩:=hh
    exact ⟨u,hu,v,hv,fun he=>hne (congrArg G he)⟩
  have hGV:InjOn G V:=fun z hz w hw he=>hTi hz hw (congrArg J he)
  obtain ⟨A,U,hU,hKU,hUV,hEq,ρ,hρ,hA⟩:=
    actual_globalize_local_univalent hKC' hKc.isPreconnected hKf hKn hVo (hKV.trans hV'V)
      (iterate_holo d c _).differentiableOn hGV
  let H:=A.trans J
  have hH:EqOn H (J∘G) U:=fun w hw=>congrArg J (hEq hw)
  have hHImg:H ''K=filledJuliaSet d a:=((hH.mono hKU).image_eq).trans hTimg
  have hHInf:Tendsto (fun z:ℂ=>H z/z) (cobounded ℂ) (𝓝 α):=hInf.congr'
    ((tendsto_norm_cobounded_atTop.eventually_ge_atTop ρ).mono fun z hz=>by change J z/z=J (A z)/z;rw[hA z hz])
  exact ⟨H,U,hU,hKU,hH,hHImg,hHInf⟩

end GeneralMultibrot.ActualDLGlobalPositivePhaseChart
