/- True inner inverse-star endpoints. The fixed inverse disk
 meets the periodic inverse host, by exact closure of the old
 petal. Its intersection over the unique genuine cut sector
 is connected by the actual regular inverse sheet, not by a
 symbolic host label. The entire endpoint compact is therefore
 the real primary inflated component. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALInnerPrimaryHostClosure
public import GeneralMultibrot.ActualALModelRegionOneIsland
public import GeneralMultibrot.ActualALModelInverseStarGeometry
public import GeneralMultibrot.ActualFineStarCoverSheets
public import GeneralMultibrot.ActualB13ProperOpenIntermediateComponent
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval Bornology Metric
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualALModelRegionOneIsland
open GeneralMultibrot.ActualALInnerPrimaryHostClosure GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualFineStarCoverSheets
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALInnerFixedStarHost
set_option maxHeartbeats 3600000

/-- The complete inverse of any connected subset of a regular
simply connected disk, on ONE actual inverse component, is
connected. All points of this inverse component are accounted
for by the same true analytic marked-sheet census. -/
theorem actual_inverse_star_sector_preconnected {d n:ℕ}(hd:2≤d)(c:ℂ)
    {D E:Set ℂ}(hDo:IsOpen D)(hDs:IsSimplyConnected D)(hDb:IsBounded D)
    (hCV:D⊆(criticalValueSet d c n)ᶜ)(hE:E⊆D)(hEc:IsPreconnected E)
    {x:ℂ}(hx:((criticalIter d c)^[n]) x∈D):
    IsPreconnected (connectedComponentIn (((criticalIter d c)^[n])⁻¹'D) x∩
      ((criticalIter d c)^[n])⁻¹'E):=by
  classical
  let F:=((criticalIter d c)^[n])
  let X:=F⁻¹'D
  let W:=connectedComponentIn X x
  let A:=ball (0:ℂ) 1
  obtain ⟨Q⟩:=actual_disk_coordinates hDo hDs hDb hx
  have hX:IsOpen X:=hDo.preimage (iterate_holo d c n).continuous
  have hm:MapsTo F X D:=fun _ hz=>hz
  have hCov:IsCoveringMap hm.restrict:=((iterate_isCoveringMapOn hd c n).mono hCV).isCoveringMap_restrictPreimage
  have hFin:{z:ℂ|z∈X∧F z=Q.φ 0}.Finite:= (GeneralMultibrot.ActualSelectedDiskCapture.actual_iterate_fiber_finite hd c (Q.φ 0) n).subset (fun _ hz=>hz.2)
  obtain ⟨L,hL,hComp,hCount⟩:=actual_complete_marked_star_sheets
    (A:=A) (X:=X) (Y:=D) (G:=F) (q:=Q.φ)
    isOpen_ball (convex_ball _ _) hX (iterate_holo d c n).differentiableOn
    (fun z hz=>iterate_deriv_ne_zero hd c n (hCV hz)) hm hCov Q.φd Q.φb.mapsTo Q.φb.injOn
    (mem_ball_self one_pos) hFin rfl
  have hEq:X∩F⁻¹'(Q.φ '' A)=X:=by rw [Q.φb.image_eq,inter_self]
  obtain ⟨j,hj,_⟩:=hCount x (hEq.symm ▸ hx)
  have he:x=L j 0:=(hComp j).2 x hj Q.φ0.symm
  have hW:W=L j '' A:=by rw [(hComp j).1,hEq,←he]
  have hImage:W∩F⁻¹'E=L j '' (Q.ψ '' E):=by
    rw [hW]
    apply subset_antisymm
    · rintro w ⟨⟨z,hz,rfl⟩,hw⟩
      have hReturn:F (L j z)=Q.φ z:=(hL j).2.2.2 _ hz
      have hφ:Q.φ z∈E:=hReturn ▸ hw
      exact ⟨Q.ψ (Q.φ z),mem_image_of_mem _ hφ,congrArg (L j) (Q.right z hz)⟩
    · rintro w ⟨z,⟨v,hv,rfl⟩,rfl⟩
      have hψ:Q.ψ v∈A:=Q.ψb.mapsTo (hE hv)
      exact ⟨mem_image_of_mem _ hψ,by change F (L j (Q.ψ v)) ∈ E; rw [(hL j).2.2.2 _ hψ,Q.left _ (hE hv)];exact hv⟩
  rw [hImage]
  exact (hEc.image _ (Q.ψd.continuousOn.mono hE)).image _
    ((hL j).1.continuousOn.mono (image_subset_iff.2 (fun _ hv=>Q.ψb.mapsTo (hE hv))))

/-- Actual star intersected with one named adjacent old host is
literally the unique true annular cut sector of that host. -/
theorem actual_AL_star_host_unique_sector {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {L:LittleReturn d c p}{M:LittleReturn d c (p*q)}
    (S:CellSystem hd c H L X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower M i) H)
    (i:Fin p)(x:↥X)(j:Fin (B i).m)(hj:((B i).b j:ℂ)=x.val):
    actualStarDisk S B x∩cell d hd c X H (S.sample i)=(B i).sector j:=by
  apply subset_antisymm
  · rintro z ⟨hz,hi⟩
    obtain ⟨r,hr,hm⟩:=actual_star_point_host_sector S B hz hi
    have he:r=j:=(B i).b.injective (Subtype.ext (hr.trans hj.symm))
    exact he ▸ hm
  · intro z hz
    refine ⟨Or.inr (mem_iUnion₂.2 ⟨i,j,mem_iUnion.2 ⟨hj,hz⟩⟩),?_⟩
    obtain ⟨w,hw,rfl⟩:=hz
    exact ((B i).ann.maps hw.1).1

/-- The START of any completed true inverse-star path with a
named host endpoint lies in the genuine primary inverse host.
The same argument with the reversed path gives the FINISH. -/
theorem actual_AL_inner_fixed_star_endpoint {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(O:ReturnGeom L)(G:ReturnGeom M)
    (S:CellSystem hd c H L X)
    (N:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)
    {J:ℂ→ℂ}{V₀:Set ℂ}{a:ℂ}(T:HybridGeom (a:=a) L J V₀)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower M i) H)
    (i:Fin p)(s:ℕ)(x:↥X)(hx:x.val=(criticalIter d c)^[i.val] S.y)
    (j:Fin (B i).m)(hj:((B i).b j:ℂ)=x.val)
    {z:ℂ}(hz:z∈actualFlower M i)(ψ:C(I,ℂ))
    (h0:((criticalIter d c)^[s*p]) (ψ 0)∈actualFlower M i)
    (hψ:∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn
      (((criticalIter d c)^[s*p])⁻¹'actualStarDisk S B x) x.val):
    ψ 0∈connectedComponentIn (((criticalIter d c)^[s*p])⁻¹'actualFlower M i) z:=by
  let f:=criticalIter d c
  let F:=f^[s*p]
  let U:=cell d hd c X H (S.sample i)
  let C:=connectedComponentIn (F⁻¹'U) z
  let Δ:=actualStarDisk S B x
  let W:=connectedComponentIn (F⁻¹'Δ) x.val
  have hGeo:=actual_state_next_flowers hd hq hc hy hH L M O G S N hSub
  have hBU:actualFlower M i⊆U:=(hGeo i).2.2.2.2.2.2
  have hFixAux : ∀ k : ℕ, (f^[p])^[k] x.val = x.val := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih,(S.oldFullReturn _ x.property).1]
  have hFix:F x.val=x.val:=by
    dsimp [F]
    rw [Nat.mul_comm,iterate_mul]
    exact hFixAux s
  have hxC:x.val∈closure C:=hx.symm ▸ (actual_AL_inner_primary_host_closure hd hq hc hy hH L M O G S N hSub T i s hz).2
  obtain ⟨hD,_⟩:=actual_AL_stage_star_domains hd hq hc hy hH L M O G S N hSub B (s*p)
  have hxΔ:F x.val∈Δ:=hFix.symm ▸ (hD x).2.2.2.1
  have hWo:IsOpen W:=((hD x).1.preimage (return_continuous d c (s*p))).connectedComponentIn
  obtain ⟨u,huW,huC⟩:=mem_closure_iff_nhds.1 hxC _ (hWo.mem_nhds (mem_connectedComponentIn hxΔ))
  let E:=Δ∩U
  have hE:E=(B i).sector j:=actual_AL_star_host_unique_sector S B i x j hj
  have hEc:IsPreconnected E:=by
    rw [hE]
    exact ((B i).sectorSC j).isPathConnected.isConnected.isPreconnected
  have hConn:IsPreconnected (W∩F⁻¹'E):=actual_inverse_star_sector_preconnected hd c (hD x).1 (hD x).2.1
    (hD x).2.2.1 (hD x).2.2.2.2.1 inter_subset_left hEc hxΔ
  have hu: u∈W∩F⁻¹'E:=⟨huW,(connectedComponentIn_subset (F⁻¹'Δ) x.val huW),(connectedComponentIn_subset (F⁻¹'U) z huC)⟩
  have hWU:W∩F⁻¹'E⊆C:=by
    change W∩F⁻¹'E ⊆ connectedComponentIn (F⁻¹'U) z
    rw [connectedComponentIn_eq huC]
    exact hConn.subset_connectedComponentIn hu (fun _ hw=>hw.2.2)
  have hUo:IsOpen U:=(S.jordan i).isOpen
  have hQ:Continuous (F∘ψ):=(return_continuous d c (s*p)).comp ψ.continuous
  let A: Set I:=(F∘ψ)⁻¹'U
  have hAo:IsOpen A:=hUo.preimage hQ
  have hA0:(0:I)∈A:=hBU h0
  have hDense:(0:I)∈closure (Ioo (0:I) 1):=by
    rw [closure_Ioo (by norm_num:(0:I)≠1)]
    exact ⟨le_rfl,by norm_num⟩
  have hCl:(0:I)∈closure (A∩Ioo 0 1):=by
    apply _root_.mem_closure_iff.2
    intro O hO h0'
    obtain ⟨r,hr,hrI⟩:=_root_.mem_closure_iff.1 hDense (O∩A) (hO.inter hAo) ⟨h0',hA0⟩
    exact ⟨r,hr.1,hr.2,hrI⟩
  have hSubC:MapsTo ψ (A∩Ioo 0 1) C:=by
    intro r hr
    have hW':ψ r∈W:=hψ r hr.2
    exact hWU ⟨hW',(connectedComponentIn_subset (F⁻¹'Δ) x.val hW'),hr.1⟩
  have hEnd:ψ 0∈C:=actual_open_component_closure_inside (hUo.preimage (return_continuous d c (s*p)))
    (hSubC.closure ψ.continuous hCl) (hBU h0)
  have hFz:F z∈actualFlower M i:=by
    dsimp [F]
    rw [Nat.mul_comm,iterate_mul]
    exact ((hGeo i).2.2.2.2.2.1.iterate s) hz
  obtain ⟨w,hw,_,_,hOne⟩:=actual_AL_model_region_one_island hd hq hc hy hH L M O G S N hSub i (s*p) z (hBU hFz)
  have hzC:z∈C:=mem_connectedComponentIn (hBU hFz)
  have hzP:z∈C∩F⁻¹'actualFlower M i:=⟨hzC,hFz⟩
  rw [hOne] at hzP
  rw [←connectedComponentIn_eq hzP,←hOne]
  exact ⟨hEnd,h0⟩

end GeneralMultibrot.ActualALInnerFixedStarHost
