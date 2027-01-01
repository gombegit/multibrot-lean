/- True inner inverse-star endpoints. The fixed inverse disk
 meets the periodic inverse host, by exact closure of the old
 petal. Its intersection over the unique genuine cut sector
 is connected by the actual regular inverse sheet, not by a
 symbolic host label. The entire endpoint compact is therefore
 the real primary inflated component. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRotatedPrimaryHostClosure
public import GeneralMultibrot.ActualALModelRegionOneIsland
public import GeneralMultibrot.ActualALModelInverseStarGeometry
public import GeneralMultibrot.ActualFineStarCoverSheets
public import GeneralMultibrot.ActualB13ProperOpenIntermediateComponent
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualALModelRegionOneIsland
open GeneralMultibrot.ActualALInnerPrimaryHostClosure GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualFineStarCoverSheets
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree
namespace GeneralMultibrot.ActualALInnerFixedStarHost
set_option maxHeartbeats 3600000

theorem actual_AL_fixed_star_rotated_endpoint {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(O:ReturnGeom L)(G:ReturnGeom M)
    (S:CellSystem hd c H L X)
    (N:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)
    {J:ℂ→ℂ}{V₀:Set ℂ}{a:ℂ}(T:HybridGeom (a:=a) L J V₀)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower M i) H)
    (i:Fin p)(n:ℕ)(x:↥X)(hx:x.val=(criticalIter d c)^[i.val] S.y)
    (hFix:((criticalIter d c)^[n]) x.val=x.val)
    (j:Fin (B (((finRotate p:Fin p→Fin p)^[n]) i)).m)
    (hj:((B (((finRotate p:Fin p→Fin p)^[n]) i)).b j:ℂ)=x.val)
    {z:ℂ}(hz:z∈actualFlower M i)(ψ:C(I,ℂ))
    (h0:((criticalIter d c)^[n]) (ψ 0)∈actualFlower M (((finRotate p:Fin p→Fin p)^[n]) i))
    (hψ:∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn
      (((criticalIter d c)^[n])⁻¹'actualStarDisk S B x) x.val):
    ψ 0∈connectedComponentIn (((criticalIter d c)^[n])⁻¹'actualFlower M (((finRotate p:Fin p→Fin p)^[n]) i)) z:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let k:Fin p:=((finRotate p:Fin p→Fin p)^[n]) i
  let U:=cell d hd c X H (S.sample k)
  let C:=connectedComponentIn (F⁻¹'U) z
  let Δ:=actualStarDisk S B x
  let W:=connectedComponentIn (F⁻¹'Δ) x.val
  have hGeo:=actual_state_next_flowers hd hq hc hy hH L M O G S N hSub
  have hBU:actualFlower M k⊆U:=(hGeo k).2.2.2.2.2.2
  have hxC:x.val∈closure C:=hx.symm ▸ (actual_AL_primary_host_closure_at_time hd hq hc hy hH L M O G S N hSub T i n hz).2
  obtain ⟨hD,_⟩:=actual_AL_stage_star_domains hd hq hc hy hH L M O G S N hSub B (n)
  have hxΔ:F x.val∈Δ:=by rw [show F x.val = x.val from hFix]; exact (hD x).2.2.2.1
  have hWo:IsOpen W:=((hD x).1.preimage (return_continuous d c (n))).connectedComponentIn
  obtain ⟨u,huW,huC⟩:=mem_closure_iff_nhds.1 hxC _ (hWo.mem_nhds (mem_connectedComponentIn hxΔ))
  let E:=Δ∩U
  have hE:E=(B k).sector j:=actual_AL_star_host_unique_sector S B k x j hj
  have hEc:IsPreconnected E:=by rw [hE]; exact ((B k).sectorSC j).isPathConnected.isConnected.isPreconnected
  have hConn:IsPreconnected (W∩F⁻¹'E):=actual_inverse_star_sector_preconnected hd c (hD x).1 (hD x).2.1
    (hD x).2.2.1 (hD x).2.2.2.2.1 inter_subset_left hEc hxΔ
  have hu: u∈W∩F⁻¹'E:=⟨huW,show u ∈ F ⁻¹' Δ from connectedComponentIn_subset _ _ huW,show u ∈ F ⁻¹' U from connectedComponentIn_subset _ _ huC⟩
  have hWU:W∩F⁻¹'E⊆C:=by
    unfold C
    rw [connectedComponentIn_eq huC]
    exact hConn.subset_connectedComponentIn hu (fun _ hw=>hw.2.2)
  have hUo:IsOpen U:=(S.jordan k).isOpen
  have hQ:Continuous (F∘ψ):=(return_continuous d c (n)).comp ψ.continuous
  let A: Set I:=(F∘ψ)⁻¹'U
  have hAo:IsOpen A:=hUo.preimage hQ
  have hA0:(0:I)∈A:=hBU h0
  have hDense:(0:I)∈closure (Ioo (0:I) 1):=by
    rw [closure_Ioo (by norm_num:(0:I)≠1)]
    exact ⟨le_rfl,by norm_num⟩
  have hCl:(0:I)∈closure (A∩Ioo 0 1):=by
    apply mem_closure_iff.2
    intro O hO h0'
    obtain ⟨r,hr,hrI⟩:=mem_closure_iff.1 hDense (O∩A) (hO.inter hAo) ⟨h0',hA0⟩
    exact ⟨r,hr.1,hr.2,hrI⟩
  have hSubC:MapsTo ψ (A∩Ioo 0 1) C:=by
    intro r hr
    have hW':ψ r∈W:=hψ r hr.2
    exact hWU ⟨hW',show ψ r ∈ F ⁻¹' Δ from connectedComponentIn_subset _ _ hW',hr.1⟩
  have hEnd:ψ 0∈C:=actual_open_component_closure_inside (hUo.preimage (return_continuous d c (n)))
    (hSubC.closure ψ.continuous hCl) (hBU h0)
  have hMove:∀i:Fin p,MapsTo f (actualFlower M i) (actualFlower M (finRotate p i)):=actual_flower_forward_rotate M
  have hFz:F z∈actualFlower M k:=GeneralMultibrot.ActualFineIslandComponentChain.actual_cycle_iterate_maps (finRotate p) (actualFlower M) hMove n i hz
  obtain ⟨w,hw,_,_,hOne⟩:=actual_AL_model_region_one_island hd hq hc hy hH L M O G S N hSub k n z (hBU hFz)
  have hzC:z∈C:=mem_connectedComponentIn (hBU hFz)
  have hzP:z∈C∩F⁻¹'actualFlower M k:=⟨hzC,hFz⟩
  rw [hOne] at hzP
  rw [←connectedComponentIn_eq hzP,←hOne]
  exact ⟨hEnd,h0⟩

end GeneralMultibrot.ActualALInnerFixedStarHost
