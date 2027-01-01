/- Exact same selected H1/S3 registry endpoint phases.
Once the chosen physical reference is completed at its actual
fine compact labels, its returned H1 compact labels determine
the palette index, by the literal cap map and disjointness.
The corresponding model fine components are the true full
polynomial inverse components of THOSE exact target flowers.
No arbitrary ray-phase or separate fine-island choice. Source pending. -/
module
public import GeneralMultibrot.ActualALLagSelectedDepthIdentity
public import GeneralMultibrot.ActualFilledPairChildCycle

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualPhaseAFlowerGrowth
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (t:ℕ)(D:RelativeFineTimeData A M t)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "B"=>A.time.A t
local notation "B₀"=>A.time.A 0
local notation "J₀"=>A.support.J
local notation "g"=>criticalIter d A.support.a
local notation "C"=>relativeCoarsePhysical A M

theorem actual_AL_selected_fine_endpoint_return (l:Fin D.P.m):
    MapsTo D.R.G (actualSewnFineHole A M t D l) ((A.time.A 0).H '' C (D.P.index l)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hV:D.P.D l⊆G.K t:=D.P.sub l
  have hMap:=D.P.maps l hv
  have hF:((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) v∈G.K 0:=
    M.marked.coarseSub _ hMap
  rw [actual_marked_return_cap_point B B₀ D.R (hV hv) hF]
  exact mem_image_of_mem _ hMap

theorem actual_AL_selected_fine_endpoint_phase
    (l:Fin D.P.m)(k:Fin p){z:ℂ}
    (hz:z∈actualSewnFineHole A M t D l)(hRet:D.R.G z∈(A.time.A 0).H ''C k):
    D.P.index l=k:=by
  by_contra h
  have hDis:Disjoint ((A.time.A 0).H ''C (D.P.index l)) ((A.time.A 0).H ''C k):=
    Set.disjoint_image_of_injective (A.time.A 0).H.injective (M.marked.coarse.disjoint h)
  exact disjoint_left.1 hDis (actual_AL_selected_fine_endpoint_return A M t D l hz) hRet

theorem actual_AL_selected_fine_model_component (l:Fin D.P.m):
    g^[t] (D.P.z l)∈actualFlower (M.S (i+1)).P.L (D.P.index l)∧
    D.P.L l=connectedComponentIn
      ((g^[t])⁻¹'(actualFlower (M.S (i+1)).P.L (D.P.index l))) (D.P.z l):=by
  have hImg:J₀ '' C (D.P.index l)=actualFlower (M.S (i+1)).P.L (D.P.index l):=M.packet.Cimg _
  rw [←hImg]
  exact D.P.modelComp l

theorem actual_AL_selected_model_reference_phases
    (β ψ ξ:C(I,ℂ))(hEq:∀u,D.R.G (β u)=ξ u)
    {l₀ l₁:Fin D.P.m}{k₀ k₁:Fin p}
    (hβ₀:β 0∈actualSewnFineHole A M t D l₀)
    (hβ₁:β 1∈actualSewnFineHole A M t D l₁)
    (hξ₀:ξ 0∈(A.time.A 0).H ''C k₀)(hξ₁:ξ 1∈(A.time.A 0).H ''C k₁)
    (hψ₀:ψ 0∈D.P.L l₀)(hψ₁:ψ 1∈D.P.L l₁):
    D.P.index l₀=k₀∧D.P.index l₁=k₁∧
      ψ 0∈connectedComponentIn ((g^[t])⁻¹'(actualFlower (M.S (i+1)).P.L k₀)) (D.P.z l₀)∧
      ψ 1∈connectedComponentIn ((g^[t])⁻¹'(actualFlower (M.S (i+1)).P.L k₁)) (D.P.z l₁):=by
  have h₀:=actual_AL_selected_fine_endpoint_phase A M t D l₀ k₀ hβ₀ ((hEq 0).symm ▸ hξ₀)
  have h₁:=actual_AL_selected_fine_endpoint_phase A M t D l₁ k₁ hβ₁ ((hEq 1).symm ▸ hξ₁)
  refine ⟨h₀,h₁,?_,?_⟩
  · have h:ψ 0∈connectedComponentIn
        ((g^[t])⁻¹'(actualFlower (M.S (i+1)).P.L (D.P.index l₀))) (D.P.z l₀):=
      (actual_AL_selected_fine_model_component A M t D l₀).2 ▸ hψ₀
    rwa [h₀] at h
  · have h:ψ 1∈connectedComponentIn
        ((g^[t])⁻¹'(actualFlower (M.S (i+1)).P.L (D.P.index l₁))) (D.P.z l₁):=
      (actual_AL_selected_fine_model_component A M t D l₁).2 ▸ hψ₁
    rwa [h₁] at h

end GeneralMultibrot.ActualALMeasuredSelection
