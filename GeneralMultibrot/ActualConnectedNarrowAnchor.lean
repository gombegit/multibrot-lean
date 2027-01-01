/-
Exact connected-parameter fixed-anchor continuation for actual marked
narrow returns. The anchor can become neutral at the attachment of
its own younger component. Only the OLD divider remains repelling.
Continuous anchor, actual old capped-ray geometry and the true narrow
source open/closed graph imply a global clopen criterion; no tuning
homeomorphism or root-removed connectedness needed.
-/
module
public import GeneralMultibrot.ActualNarrowSourceOpenPersistence
public import GeneralMultibrot.ActualNarrowChildAnchor
public import GeneralMultibrot.ActualFullWakeSeparatedReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowSourceClosedGraph GeneralMultibrot.ActualNarrowSourceOpenPersistence
open GeneralMultibrot.ActualNarrowChildAnchor GeneralMultibrot.ActualFullWakeSeparatedReturn
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualConnectedNarrowAnchor
set_option maxHeartbeats 1800000

theorem actual_narrow_fixed_anchor_closure_interior {d n:ℕ}(hd:2≤d){c y x:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hX:orbitPoint d c x n=x)(hxK:x∈filledJuliaSet d c)(hxy:x≠y)
    (hx:x∈closure (narrowPuzzle hd c n A B)):
    x∈narrowPuzzle hd c n A B:=by
  let F:=(criticalIter d c)^[n]
  let D:=sectorBelow hd c A B 1 y
  let W:=narrowPuzzle hd c n A B
  have hW:W=connectedComponentIn (F⁻¹' D) (narrowSample hd c n A B):=
    actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP
  have hDo:IsOpen D:=(actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1
    (by simp only [physicalStrip_eq_angle_ray];exact hA) (by simp only [physicalStrip_eq_angle_ray];exact hB)).isOpen
  have hPre:IsOpen (F⁻¹' D):=hDo.preimage (return_continuous d c n)
  have hWsub:W⊆F⁻¹' D:=hW.symm ▸ connectedComponentIn_subset _ _
  have hxD:F x∈closure D:=closure_mono (by rintro _ ⟨z,hz,rfl⟩;exact hWsub hz)
    (image_closure_subset_closure_image (return_continuous d c n) ⟨x,hx,rfl⟩)
  change F x=x at hX
  rw [hX] at hxD
  have hxD':x∈D:=by
    by_contra hn
    have hh:x∈frontier D∩filledJuliaSet d c:=
      ⟨⟨hxD,by simpa only [hDo.interior_eq] using hn⟩,hxK⟩
    exact hxy (mem_singleton_iff.1 (actual_cap_frontier_meets_filled_only_at_mark hd hc one_pos hAB hB1 hA hB hh))
  have hcl:closure W⊆W∪(F⁻¹' D)ᶜ:=by
    rw [hW]
    simpa only [compl_compl] using CutTopology.closure_comp hPre.isClosed_compl (narrowSample hd c n A B)
  exact (hcl hx).resolve_right (by
    intro h
    exact h (show F x∈D from by rwa [hX]))

theorem actual_connected_fixed_anchor_narrow {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d)(hTc:IsPreconnected T)
    {Y X:T→ℂ}{A B:ℝ}
    (hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (hSide:∀c:T,(c:ℂ)∈gapSector hd c (Y c) A B)
    (hEx:∀c:T,∀ j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c (Y c) j),α∉Ioo A B)
    (hAvoid:∀c:T,∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c (Y c) j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c (Y c) j)) (gapSector hd c (Y c) A B))
    (hXc:Continuous X)(hX:∀c:T,orbitPoint d c (X c) n=X c)
    (hXK:∀c:T,X c∈filledJuliaSet d c)(hXY:∀c:T,X c≠Y c)
    (hSeed:∃ c₀:T,X c₀∈narrowPuzzle hd c₀ n A B):
    ∀c:T,X c∈narrowPuzzle hd c n A B:=by
  let Good:Set T:={c:T|X c∈narrowPuzzle hd c n A B}
  have hGo:IsOpen Good:=by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    exact actual_narrow_source_open_persistence hd hn hT hAB hB1 hAP hBP hY hA hB c hc
      (le_rfl : 𝓝 c≤𝓝 c) hXc.continuousAt.tendsto
  have hGc:IsClosed Good:=by
    apply isClosed_of_closure_subset
    intro c hc
    let l:=𝓝[Good] c
    haveI:NeBot l:=mem_closure_iff_nhdsWithin_neBot.1 hc
    have hl:l≤𝓝 c:=nhdsWithin_le_nhds
    have hNear:∀ᶠ a:T in l,X a∈closure (narrowPuzzle hd a n A B):=
      (show ∀ᶠ a:T in l,a∈Good from self_mem_nhdsWithin).mono (fun a ha=>subset_closure ha)
    have hz:=actual_narrow_source_closed_graph hd hn hT hAB hB1 hAP hBP hAM hY hA hB c
      (hSide c) (hEx c) (hAvoid c) hl (hXc.continuousAt.tendsto.mono_left hl) hNear
    exact actual_narrow_fixed_anchor_closure_interior hd (hT c.2) hAB hB1 (hA c) (hB c) hAP
      (hX c) (hXK c) (hXY c) hz
  letI:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.1 hTc
  have hG:IsClopen Good:=⟨hGc,hGo⟩
  exact fun c=> by
    have hEq:Good=univ:=hG.eq_univ hSeed
    change c∈Good
    rw [hEq];exact mem_univ c

end GeneralMultibrot.ActualConnectedNarrowAnchor
