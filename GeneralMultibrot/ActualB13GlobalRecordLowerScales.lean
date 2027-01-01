/-  Exact all-phase lower scale for the actual global complete
physical marked flower system. Across the critical wrap use the
FULL inverse island A_none, its genuine contact with the old
flower union, and the enlarged-hole peripheral comparison. The
smaller periodic bush is never equated with the full inverse. -/
module
public import GeneralMultibrot.ActualB13CriticalFinePeripheralHeight
public import GeneralMultibrot.ActualB13CoherentShiftedMarkedSystems
public import GeneralMultibrot.ActualALStageFineSetup
public import GeneralMultibrot.ActualGRAllPhasePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualALPhaseAFinePhysicalHoles GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000

theorem actual_global_record_all_widths_ge_central_div_d {d p q:ℕ}(hd:2≤d)(hp:3≤p)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom L)
    (S:CellSystem hd c 1 Lold X)(N:CellSystem hd c 1 L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (hSub:littleFill L⊆littleFill Lold)
    (M:MarkedSystem {z:ℂ|greenPotential d c z<1} (actualFlower L)):
    ∀i:Fin p,(M.h (some ⟨p-1,by omega⟩))⁻¹/(d:ℝ)≤(M.h (some i))⁻¹:=by
  classical
  let im:Fin p:=⟨p-1,by omega⟩
  let i₀:Fin p:=⟨0,by omega⟩
  let K:=actualFlower L
  let V:={z:ℂ|greenPotential d c z<1}
  let Y:=physicalDomain V K
  obtain ⟨St⟩:=actual_AL_stage_fine_setup hd hq hp hc hy one_pos Lold L O G S N hSub
  let A:=fun i:Fin (1+d*(p-1))=>fineHole (c:=c) K (finRotate p) im (St.enum i)
  let j₀:=St.enum.symm none
  let KPlus:=A j₀
  let YPlus:=physicalDomain {z:ℂ|greenPotential d c z<1/(d:ℝ)} A
  obtain ⟨MPlus⟩:=actual_AL_physical_marked_end_system St.fineHoles St.fineBound St.fineSimply
    St.fineConn St.fineFull St.fineNontrivial
  have hE:St.enum j₀=(none:FineIndex d (Fin p) im):=St.enum.apply_symm_apply _
  have hRot:finRotate p im=i₀:=by
    apply Fin.ext
    cases p with
    | zero=>omega
    | succ p=>
      have he:im=Fin.last p:=Fin.ext (by simp[im])
      rw[he,finRotate_last];rfl
  have hKplus:(criticalIter d c)⁻¹'K i₀=KPlus:=by
    change (criticalIter d c)⁻¹'K i₀=fineHole (c:=c) K (finRotate p) im (St.enum j₀)
    rw[hE,fineHole,hRot]
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy Lold L S N
  have hFine:=actual_AL_PhaseA_fine_physical_holes hd hq hc hPer Lold L O G hSub hY N.gap.1 N.phaseFixed N.phaseMinimal
    (fun i j hne=>St.oldHoles.disj i j hne)
  have hContact:KPlus∩(⋃i,K i)=K im:=by
    change fineHole (c:=c) K (finRotate p) im (St.enum j₀)∩(⋃i,K i)=K im
    rw[hE]
    exact hFine.2.2.2.2.1
  have hSubK:K im⊆KPlus:=fun z hz=>(show z∈KPlus∩⋃i,K i from hContact.symm ▸ hz).1
  have hYeq:Y=flowerComplement L 1:=by
    unfold Y physicalDomain flowerComplement V
    ext z;simp[outer,not_le,K]
  have hYavoid:c∉Y:=by
    have hcB:c∈K i₀:=(actual_flower_reservoir_backward hd (by omega:0<p) (by omega:0<q) L G.zero).2
    exact fun he=>he.2 (mem_iUnion.2 ⟨i₀,hcB⟩)
  have hPreEq:(criticalIter d c)⁻¹'Y=YPlus:=St.exactPreimage.symm
  have hFineToOld:YPlus⊆Y:=St.nested
  have hYPlus:YPlus⊆KPlusᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨j₀,he⟩)
  have hYlarge:Y⊆(K im)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨im,he⟩)
  have hKc:IsCompact KPlus:=St.fineCompact j₀
  have hKn:IsPreconnected KPlus:=St.fineConn j₀
  have hKf:IsPreconnected KPlusᶜ:=St.fineFull j₀
  have hKt:KPlus.Nontrivial:=St.fineNontrivial j₀
  -- A common simply connected physical host of the full critical
  -- inverse island avoids all other OLD whole flowers.
  let J:=fun i:Fin p=>if i=im then (∅:Set ℂ) else K i
  let V₀:=V\⋃i,J i
  have hV₀:IsOpen V₀:=St.oldHoles.openU.sdiff (isClosed_iUnion_of_finite fun i=>by
    by_cases h:i=im
    · simp[J,h]
    · simpa[J,h] using (St.oldCompact i).isClosed)
  have hKPlusV:KPlus⊆V₀:=by
    intro z hz
    refine ⟨?_,?_⟩
    · change greenPotential d c z<1
      rw[greenPotential_zero_of_mem_filled hd (St.fineGlobal j₀ hz)];exact one_pos
    · rintro hZ
      obtain ⟨i,hi⟩:=mem_iUnion.1 hZ
      by_cases he:i=im
      · simpa[J,he] using hi
      · have hi':z∈K i:=by simpa[J,he] using hi
        have hZ':z∈K im:=hContact ▸ ⟨hz,mem_iUnion.2 ⟨i,hi'⟩⟩
        exact disjoint_left.1 (St.oldHoles.disj i im he) hi' hZ'
  obtain ⟨W,hWo,hWc,hWb,hWf,hKPlusW,hWV⟩:=actual_connected_full_neighborhood hKc hKn hKf hKt hV₀ hKPlusV
  obtain ⟨x,hx⟩:=hKt.nonempty
  have hWs:IsSimplyConnected W:=by
    have h:=simply_connected_component_full_complement hWo hWb hWf (hKPlusW hx)
    rwa[hWc.connectedComponentIn (hKPlusW hx)] at h
  have hHost:W\K im⊆Y:=by
    intro z hz
    have hv:=hWV hz.1
    refine ⟨hv.1,?_⟩
    rintro he
    obtain ⟨i,hi⟩:=mem_iUnion.1 he
    by_cases h:i=im
    · exact hz.2 (h ▸ hi)
    · exact hv.2 (mem_iUnion.2 ⟨i,by simpa[J,h] using hi⟩)
  have hFineHeight:(M.h (some i₀))/(d:ℝ)≤MPlus.h (some j₀):=
    actual_full_critical_preimage_peripheral_height hd c hKplus hPreEq hYavoid
      (MPlus.Uend j₀) (M.Uend i₀)
  have hEnlarged:MPlus.h (some j₀)≤M.h (some im):=
    actual_enlarged_compact_peripheral_height_le hKPlusW hSubK hWo hWs hWb
      (St.oldCompact im) (St.oldConn im) (St.oldFull im) (St.oldNontrivial im)
      hYPlus hYlarge hFineToOld hHost (MPlus.ext j₀) (M.ext im) (MPlus.Uend j₀) (M.Uend im)
  let h:=fun i:Fin p=>M.h (some i)
  have UE(i:Fin p):UniversalEnd (flowerComplement L 1) (𝓝ˢ (K i)) (M.θ i) (M.P (some i)) (h i):=
    hYeq ▸ M.Uend i
  have hPre: (criticalIter d c)⁻¹'(flowerComplement L 1)⊆flowerComplement L 1:=
    (actual_flower_reservoir_backward hd (by omega:0<p) (by omega:0<q) L G.zero).1
  have hc₀:c∈K i₀:=(actual_flower_reservoir_backward hd (by omega:0<p) (by omega:0<q) L G.zero).2
  have hStep(i j:Fin p)(hj:j.val=i.val+1):h j≤h i:=by
    have hNe:i₀≠j:=by intro he;have e:=congrArg Fin.val he;change 0=j.val at e;omega
    have hAvoid:c∉K j:=fun he=>disjoint_left.1 (St.oldHoles.disj i₀ j hNe) hc₀ he
    exact actual_noncritical_peripheral_height_ge hd c
      ⟨(St.oldNontrivial i).nonempty,St.oldConn i⟩ (St.oldCompact j)
      ⟨(St.oldNontrivial j).nonempty,St.oldConn j⟩ (St.oldFull j) (St.oldNontrivial j)
      (actual_next_flower_image L hj) hAvoid (by rw[←hYeq];exact hYavoid) hPre (UE i) (UE j)
  have hChain(n:ℕ)(i:Fin p)(hi:i.val=n):h i≤h i₀:=by
    induction n generalizing i with
    | zero=>have he:i=i₀:=Fin.ext hi;rw[he]
    | succ n ih=>
      let j:Fin p:=⟨n,by have:=i.isLt;omega⟩
      exact (hStep j i (by simpa[j] using hi)).trans (ih j rfl)
  intro i
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hB:h i≤(d:ℝ)*h im:=by
    have hIni:(M.h (some i₀))/(d:ℝ)≤M.h (some im):=hFineHeight.trans hEnlarged
    have hP:h i₀≤(d:ℝ)*h im:=by simpa only[mul_comm] using (div_le_iff₀ hdR).1 hIni
    exact (hChain i.val i rfl).trans hP
  have hPos:0<h i:=(M.Uend i).af.h_pos
  have hLastPos:0<h im:=(M.Uend im).af.h_pos
  have he:((d:ℝ)*h im)⁻¹≤(h i)⁻¹:=(inv_le_inv₀ (mul_pos hdR hLastPos) hPos).2 hB
  change (h im)⁻¹/(d:ℝ)≤(h i)⁻¹
  rw[show (h im)⁻¹/(d:ℝ)=((d:ℝ)*h im)⁻¹ by field_simp [hdR.ne',hLastPos.ne'] <;> ring]
  exact he

end GeneralMultibrot.ActualNormalizedFilledEnd
