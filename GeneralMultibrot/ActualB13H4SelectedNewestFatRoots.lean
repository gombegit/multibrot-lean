/- Instantiate actual newest phase roots directly on the fixed
selected record, rather than assuming its selected star is
the earlier Fat divider. -/
module
public import GeneralMultibrot.ActualB13CompleteRecordAtFixedLag
public import GeneralMultibrot.ActualDLH4SelectedAbsoluteFatRoots
public import GeneralMultibrot.ActualDynamicalBoettcher
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false

theorem actual_H4_selected_record_both_fat_phase_roots
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R):
    letI:NeZero (towerPeriod 1 Sel.T'.relative (i+1)):=⟨by have:=Sel.hp;omega⟩
    let R:=Sel.selection
    let g:=criticalIter d Sel.A.support.a
    let St:=(Sel.Rel.Z i).cell
    let l:=R.selected.Ref.ref.D.arc.e
    let r:=R.selected.Ref.ref.D.arc.f
    ∃k₀ k₁:Fin (towerPeriod 1 T.q (j+i+2)),
      k₀.val=(Sel.Rel.packet.r l).val∧k₁.val=(Sel.Rel.packet.r r).val∧
      R.x.val=g^[l.val] St.y∧R.x.val=g^[r.val] St.y∧
      Sel.A.support.J.symm R.x.val=(F.C k₀).H.symm F.β∧
      Sel.A.support.J.symm R.x.val=(F.C k₁).H.symm F.β:=by
  classical
  letI:NeZero (towerPeriod 1 Sel.T'.relative (i+1)):=⟨by have:=Sel.hp;omega⟩
  dsimp only
  let R:=Sel.selection
  let l:=R.selected.Ref.ref.D.arc.e
  let r:=R.selected.Ref.ref.D.arc.f
  have hp:=actual_DL_relative_absolute_period Sel.A Sel.Rel
  let k₀:Fin (towerPeriod 1 T.q (j+i+2)):=⟨(Sel.Rel.packet.r l).val,by rw [hp];exact (Sel.Rel.packet.r l).isLt⟩
  let k₁:Fin (towerPeriod 1 T.q (j+i+2)):=⟨(Sel.Rel.packet.r r).val,by rw [hp];exact (Sel.Rel.packet.r r).isLt⟩
  obtain ⟨hRoot₀,hRoot₁⟩:=actual_H4_selected_newest_both_roots Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁
    Sel.hp R.D R.initial R.returns R.H1 R.newest R.selected.Ref
  obtain ⟨hFat₀,hFat₁⟩:=actual_H4_selected_absolute_fat_roots Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁
    Sel.hp R.D R.initial R.returns R.H1 hED hc (X.G (j+i)) (X.G (j+i+1)) F R.newest R.selected.Ref k₀ k₁ rfl rfl
  exact ⟨k₀,k₁,rfl,rfl,hRoot₀,hRoot₁,hFat₀,hFat₁⟩

theorem actual_H4_selected_record_shared_original_fat_roots
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
:
    letI:NeZero (towerPeriod 1 Sel.T'.relative (i+1)):=⟨by have:=Sel.hp;omega⟩
    let R:=Sel.selection
    let g:=criticalIter d Sel.A.support.a
    let St:=(Sel.Rel.Z i).cell
    let l:=R.selected.Ref.ref.D.arc.e
    let r:=R.selected.Ref.ref.D.arc.f
    ∃F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R,∃k₀ k₁:Fin (towerPeriod 1 T.q (j+i+2)),
      k₀.val=(Sel.Rel.packet.r l).val∧k₁.val=(Sel.Rel.packet.r r).val∧
      R.x.val=g^[l.val] St.y∧R.x.val=g^[r.val] St.y∧
      Sel.A.support.J.symm R.x.val=(F.C k₀).H.symm F.β∧
      Sel.A.support.J.symm R.x.val=(F.C k₁).H.symm F.β:=by
  classical
  dsimp only
  obtain ⟨F⟩:=actual_original_fat_stage_packet (X.G (j+i)) (X.G (j+i+1)) hED hc
  exact ⟨F,actual_H4_selected_record_both_fat_phase_roots Sel hED hc F⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
