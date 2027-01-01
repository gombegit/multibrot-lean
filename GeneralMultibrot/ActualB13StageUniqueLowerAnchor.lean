/- Actual same-filled-return uniqueness of the critical-value
divider. Any chosen physical CellSystem of that fill has its
canonical value vertex equal to the actual Stage mark, and an
arbitrary actual lower-period zero-phase point maps to that
same vertex. This permits exact source→fixed model mark
identification without independently choosing a new divider. -/
module
public import GeneralMultibrot.ActualB13PairedRawStageExactFill
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualParameterBoettcher
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_stage_unique_lower_value_anchor {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(S:Stage hd E c p q){z:ℂ}
    (hz:z∈criticalIter d c '' stageZeroSurvivor S c)
    {m:ℕ}(hm:0<m)(hmn:m<p*q)(hFix:orbitPoint d c z m=z):
    z=S.x:=by
  obtain ⟨y,hy,hyR,hyA,hyB,_,L,hU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hKC,hGlobal,hExact,hRet,hLower⟩:=
    S.phase hE S.aInCopy S.a_ne_root
  have hYe:y=S.x:=tendsto_nhds_unique hyA S.aLeft
  have hEq:stageZeroSurvivor S c=littleFill L:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw[←hExact]
    exact actual_first_phase_fill_full_preimage hd S.pos L hU h0
  have hZ:z∈criticalIter d c '' littleFill L:=hEq ▸ hz
  exact (hLower z hZ m hm hmn hFix).trans hYe

theorem actual_cell_value_anchor_of_same_stage {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(S:Stage hd E c p q)(L:LittleReturn d c (p*q))
    (hFill:littleFill L=stageZeroSurvivor S c){H:ℝ}{X:Set ℂ}
    (C:CellSystem hd c H L X):C.y=S.x:=by
  let j:Fin (p*q):=⟨0,S.pos⟩
  have hMem:C.y∈X∩((criticalIter d c)^[j.val+1] '' littleFill L):=by
    rw[C.contact j]
    simp[j]
  have hY:C.y∈criticalIter d c ''stageZeroSurvivor S c:=by
    simpa only[j,Nat.zero_add,iterate_one,hFill] using hMem.2
  exact actual_stage_unique_lower_value_anchor hd E hE S hY C.per.1 C.smaller C.per.periodic.2

theorem actual_zero_anchor_maps_to_same_cell {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(S:Stage hd E c p q)(L:LittleReturn d c (p*q))
    (hFill:littleFill L=stageZeroSurvivor S c){H:ℝ}{X:Set ℂ}
    (C:CellSystem hd c H L X){z:ℂ}(hz:z∈littleFill L)
    {m:ℕ}(hm:0<m)(hmn:m<p*q)(hFix:orbitPoint d c z m=z):
    criticalIter d c z=C.y:=by
  rw[actual_cell_value_anchor_of_same_stage hd E hE S L hFill C]
  apply actual_stage_unique_lower_value_anchor hd E hE S
    (m:=m) (mem_image_of_mem _ (hFill ▸ hz)) hm hmn
  change (criticalIter d c)^[m] (criticalIter d c z)=criticalIter d c z
  rw[←iterate_succ_apply,iterate_succ_apply',show (criticalIter d c)^[m] z=z from hFix]

end GeneralMultibrot.ActualNormalizedFilledEnd
