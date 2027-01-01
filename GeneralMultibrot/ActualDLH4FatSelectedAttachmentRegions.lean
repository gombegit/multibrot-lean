/- Attachment regions used by the measured complete contact
and the native mixed terminal. They arise from the actual
original base bush, whole periodic E and same earlier cap. -/
module
public import GeneralMultibrot.ActualDLPhysicalFlowerAttachment
public import GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
@[expose] public section
open GeneralMultibrot.ActualDLMaximalPruning (Attached)
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLPhysicalFlowerAttachment GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLActualTree
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection

theorem actual_H4_fat_selected_attachment_regions {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(hq:0<q)
    {Y K Ephys:Set ℂ}(A:FilledEnd Y K)(hEK:Ephys⊆K)
    {x:ℂ}(hE:Ephys=connectedComponentIn
      (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (hBc:IsCompact (actualFlower N.L k))(hBp:IsPreconnected (actualFlower N.L k))
    (hBG:actualFlower N.L k⊆filledJuliaSet d c):
    Ephys⊆filledJuliaSet d c∧Attached hd c (actualFlower N.L k)∧
      ∀z∈(A.H '' Ephys)\(A.H ''actualFlower N.L k),
        ∃D:PhysicalAttachment (A.H ''Ephys) (A.H ''actualFlower N.L k)
          (A.D\A.H ''actualFlower N.L k),z∈D.B:=by
  have hEG:Ephys⊆filledJuliaSet d c:=by
    have hRet:Ephys⊆((criticalIter d c)^[p*s])⁻¹'filledJuliaSet d c:=fun z hz=>
      hBG (connectedComponentIn_subset (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x (hE ▸ hz))
    rwa [iterate_filled_preimage hd c] at hRet
  have hAtt:Attached hd c (actualFlower N.L k):=(actual_flower_attached_from_level hc F.per.1 hq N
    F.level F.per F.multiplier F.phaseFixed k hBp).2
  exact ⟨hEG,hAtt,actual_sewn_attachment_regions hc A hEc hEp hEG hEK hBc hBase hAtt⟩

end GeneralMultibrot.ActualALMeasuredSelection
