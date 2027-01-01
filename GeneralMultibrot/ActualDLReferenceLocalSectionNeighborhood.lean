/- A true selected physical covering inverse through the fixed
old divider supplies all small local connector neighborhoods
needed for the paired actual inside beta-window arms. The
branch image is an entire open inverse component, hence no
local derivative or separately assumed inverse model. -/
module
public import GeneralMultibrot.ActualDLReferencePinnedInverse
@[expose] public section
open Set Function Topology Complex
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

theorem actual_H4_local_section_neighborhoods {X Y Z W:Set ℂ}{F g:ℂ → ℂ}
    (hX:IsOpen X)(hZ:IsOpen Z)(hZY:Z⊆Y)(hZc:IsPreconnected Z)
    (hFM:MapsTo F X Y)(hFc:ContinuousOn F X)(hCov:IsCoveringMap hFM.restrict)
    (hg:ContinuousOn g Z)(hgm:MapsTo g Z X)(hgF:∀z∈Z,F (g z)=z)
    {α:ℂ}(hα:α∈Z)(hgα:g α=α)(hW:IsOpen W)(hαW:α∈W):
    ∃D E:Set ℂ,IsOpen D ∧ IsOpen E ∧ α∈D ∧ α∈E ∧ D⊆Z∩W ∧ E⊆Z∩W∧
      MapsTo g E D ∧ InjOn F D:=by
  have hImg:=actual_H4_inverse_section_component hX hZ hZY hZc hFM hFc hCov hg hgm hgF hα
  have hImo:IsOpen (g ''Z):=by
    rw [hImg]
    exact (hFc.isOpen_inter_preimage hX hZ).connectedComponentIn
  let D: Set ℂ:=(g ''Z)∩(Z∩W)
  have hDo:IsOpen D:=hImo.inter (hZ.inter hW)
  have hαD:α∈D:=⟨⟨α,hα,hgα⟩,hα,hαW⟩
  let E: Set ℂ:=(Z∩g⁻¹'D)∩W
  have hEo:IsOpen E:=(hg.isOpen_inter_preimage hZ hDo).inter hW
  have hαE:α∈E:=⟨⟨hα,(show g α∈D by rw [hgα];exact hαD)⟩,hαW⟩
  refine ⟨D,E,hDo,hEo,hαD,hαE,inter_subset_right,fun z hz=>⟨hz.1.1,hz.2⟩,
    fun z hz=>hz.1.2,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,_⟩ _ ⟨⟨w,hw,rfl⟩,_⟩ he
  exact congrArg g ((hgF _ hz).symm.trans (he.trans (hgF _ hw)))

end GeneralMultibrot.ActualDLRealAttachment
