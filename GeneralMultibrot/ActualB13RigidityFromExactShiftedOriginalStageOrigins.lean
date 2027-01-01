/-  Actual bounded-tower rigidity from the exact literal model and original
Stage provenance. All B13/B14 retained ranks, root geometry and finite
one-F comparisons are produced here, after selecting the bounded width
towers. No finite comparison, phase equality, Side, Cmp, or uniform QC
bound is an input. -/
module
public import GeneralMultibrot.ActualB13CanonicalCellSeedSelection
public import GeneralMultibrot.ActualB13ShiftedOriginPairedCellPhases
public import GeneralMultibrot.ActualB13CanonicalDictionaryFromShiftedOriginPackets
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 15000000

theorem actual_bounded_retained_rigidity_from_exact_shifted_original_stages
    {d N:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:Indistinguishable d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd C.Ca.a bound Ba)(Tb:Tower hd C.Cb.a bound Bb)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (O:∀j,ActualShiftedOriginStageData (E:=Ext) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j)
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (haB:C.Ca.a∈frontier (multibrotSet d))
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by
  classical
  let D(j:ℕ):ActualShiftedOriginPacket (O j):=
    Classical.choice (actual_shifted_origin_packet hd hN Ext hExt ha hb hCut Ja Jb hJa hJb (O j))
  have hJa':IsHomeomorph C.Ca.J:=by
    rw[←show (Ja:ℂ→ℂ)=C.Ca.J from funext hJa];exact Ja.isHomeomorph
  have hJb':IsHomeomorph C.Cb.J:=by
    rw[←show (Jb:ℂ→ℂ)=C.Cb.J from funext hJb];exact Jb.isHomeomorph
  have hInfA':Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α):=by simpa only[←hJa] using hInfA
  have hInfB':Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β):=by simpa only[←hJb] using hInfB
  have hCells(j:ℕ):phaseAngle (Ta.cell j).A=phaseAngle (Tb.cell j).A∧
      phaseAngle (Ta.cell j).B=phaseAngle (Tb.cell j).B:=
    actual_shifted_origin_paired_cell_phases hd Ext hExt ha hb hCut C P hAligned hJa' hJb' hα hβ hInfA' hInfB' (D j)
  have hPhA(n:ℕ):phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A:=(hCells (n+1)).1
  have hPhB(n:ℕ):phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B:=(hCells (n+1)).2
  have h:=actual_canonical_cell_seed_common_landing Ta Tb hPhA
  obtain ⟨Q⟩:=actual_select_retained_pair_canonical_seed Ta Tb C.Ca.ha C.Cb.ha hp hq hPhA hBA hBB hLs0 hLs
  have hPhase(n:ℕ):phaseAngle (Q.Sa.seedAngle n)=phaseAngle (Q.Sb.seedAngle n):=by rw[Q.hSa,Q.hSb]
  apply actual_canonical_selected_pair_rigidity Q haB hPhA hBA hBB hLs0 hLs Control
  intro Control' _ _ _ _ _ _ J
  exact actual_canonical_dictionary_from_shifted_origin_packets hd hN Ext hExt ha hb C P hCut hAligned Ja Jb hJa hJb
    hQA hQB hα hβ hInfA hInfB hCcap Control' Q.Sa Q.Sb Q.TA Q.TB hp O D hX0A hX0B hYA hYB
    hPhase hPhA hPhB h.2.2.1 h.2.2.2

end GeneralMultibrot.ActualNormalizedFilledEnd
