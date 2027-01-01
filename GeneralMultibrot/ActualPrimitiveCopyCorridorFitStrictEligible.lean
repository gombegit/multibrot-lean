/- Strict re-entry into the actual compact eligible graph, not merely
OO membership. A literal original framed return fitting a selected
atlas chart re-enters that chart with the *same* model label and core;
the chart's newly selected Weak source is identified by exact hybrid
eligibility, not presumed to be the original larger frame source. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
set_option maxHeartbeats 3000000

private theorem actual_corridor_frame_fit_is_OO_of_eq {d p:ℕ}(hd:2≤d){A:ℂ→ℂ}{c a:ℂ}
    (hA:A c≠0)(hc:‖c‖<4)(R:MarkedReturnData d p c)
    (hV:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d p c W a)
    {F:ℂ→ℂ}(L:Frame d F)(hF:F=normalizedReturn d p A c)
    (hImage:L.U=(fun z:ℂ=>A c*z) ''R.L.U)
    (hFill:fill L=(fun z:ℂ=>A c*z) ''littleFill R.L)
    (X:CopyCorridorRoomChart d hd)(hFit:CopyCorridorFits L X):
    c∈X.model.openClass d p A X.cap X.Up a:=by
  subst F
  exact actual_copy_corridor_original_fit_is_OO hd hA hc R hV hPhase hLink L hImage hFill X hFit

theorem actual_copy_corridor_frame_fit_strict_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){b B C ρ:ℝ}
    {c a σ:ℂ}(hc:‖c‖<4)(hA:coeffScale d n σ c≠0)
    (R:MarkedReturnData d (n+1) c)
    (hV:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a)
    (T:CorridorFrame d Y b B C ρ)
    (hP:T.P=normalizedReturn d (n+1) (coeffScale d n σ) c)
    (hImage:T.L.U=(fun z:ℂ=>coeffScale d n σ c*z) ''R.L.U)
    (hFill:fill T.L=(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L)
    (X:CopyCorridorRoomChart d hd)(hFit:CopyCorridorFits T.L X):
    c∈X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a∧
    (c,T.a)∈ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y:=by
  let A:=coeffScale d n σ
  have hOO:c∈X.model.openClass d (n+1) A X.cap X.Up a:=
    actual_corridor_frame_fit_is_OO_of_eq hd hA hc R hV hPhase hLink T.L hP hImage hFill X hFit
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X.model A (coeff_scale_continuous d n σ)
    X.cap X.Up (subset_closure hOO)
  let K:=fill T.L
  have hModel:T.a∈multibrotSet d:=hYM T.label
  have hEq:K=T.J.symm ''filledJuliaSet d T.a:=by
    rw[←T.img,image_image];simp[K]
  have hK:IsCompact K:=hEq.symm ▸ (isCompact_filledJuliaSet hd T.a).image T.J.symm.continuous
  have hKc:IsPreconnected K:=hEq.symm ▸
    ((connected_filledJulia_and_boundary hd hModel).1.isPreconnected).image _ T.J.symm.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    rw[hEq,←T.J.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd T.a).isPreconnected.image _ T.J.symm.continuous.continuousOn
  have hZero:(0:ℂ)∈filledJuliaSet d T.a:=(mem_multibrotSet_iff_zero_mem_filled d T.a).1 hModel
  obtain ⟨v,hv,hvN⟩:=actual_model_uniform_filled_anchor hd hModel
  have hv0:v≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hvN))
  have hKn:K.Nontrivial:=hEq.symm ▸
    ⟨T.J.symm 0,mem_image_of_mem _ hZero,T.J.symm v,mem_image_of_mem _ hv,
      fun he=>hv0 (T.J.symm.injective he).symm⟩
  have hKQ:K⊆X.model.Q:=hFit.2.2.1
  obtain ⟨R',hRU,hRV,hM,hExact,hSep,hLinked,J,β,hQC,hJ0,hJImg,O,hO,hKO,hConj,hAE⟩:=
    actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1) X.model A W hK hKc hKf hKn
      T.zero hKQ T.qc T.center T.img T.Oopen T.core
      (fun z hz=>by rw[←hP];exact T.conj z hz) T.ae
  exact ⟨hOO,T.label,subset_closure hOO,W,R',hRU,hRV,hM,hSep,hLinked,J,β,hQC,hJ0,hJImg,O,hO,hKO,hConj,hAE⟩
end GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
