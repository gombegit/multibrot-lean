/- Exact local phase-safe admissible neighborhoods of the genuine
retained primitive fill. This is strictly a pointwise statement:
the normalized radius is not claimed uniform across all periods. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalSeedRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveOriginalSeedRoom
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePhaseSafeOriginalShrink
set_option maxHeartbeats 2200000

theorem actual_phase_safe_original_shrink {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (R:MarkedReturnData d p c)
    (hSep:∀i:ℕ,0 < i → i<p→Disjoint (littleFill R.L) ((criticalIter d c)^[i] ''littleFill R.L))
    {O:Set ℂ}(hO:IsOpen O)(hKO:littleFill R.L⊆O):
    ∃R':MarkedReturnData d p c,
      littleFill R'.L=littleFill R.L∧closure R'.L.V⊆O∧
      ∀i:ℕ,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V:=by
  classical
  let K:=littleFill R.L
  let f:=criticalIter d c
  let B:Set ℂ:=⋃i:Fin p,if i.val=0 then ∅ else f^[i.val] '' K
  have hK:IsCompact K:=littleFill_isCompact R.L
  have hB:IsCompact B:=by
    change IsCompact (⋃i:Fin p,if i.val=0 then ∅ else f^[i.val] '' K)
    apply isCompact_iUnion
    intro i
    by_cases he:i.val=0
    · simp [he]
    · rw [if_neg he]
      exact hK.image (return_continuous d c i.val)
  have hDis:Disjoint K B:=by
    apply disjoint_left.2
    intro z hz hBz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hBz
    by_cases he:i.val=0
    · simpa [he] using hi
    · rw [if_neg he] at hi
      exact disjoint_left.1 (hSep i.val (Nat.pos_of_ne_zero he) i.isLt) hz hi
  obtain ⟨V,W,hVo,hWo,hKV,hBW,hVW⟩:=SeparatedNhds.of_isCompact_isCompact hK hB hDis
  let J:Fin p→Set ℂ:=fun i=>if i.val=0 then univ else (f^[i.val])⁻¹'W
  have hJo:∀i,IsOpen (J i):=by
    intro i
    by_cases he:i.val=0
    · simp[J,he]
    · simpa[J,he] using hWo.preimage (return_continuous d c i.val)
  have hKJ:∀i,K⊆J i:=by
    intro i z hz
    by_cases he:i.val=0
    · simp[J,he]
    · change z∈(if i.val=0 then univ else (f^[i.val])⁻¹'W)
      rw [if_neg he]
      apply hBW
      exact mem_iUnion.2 ⟨i,by rw[if_neg he];exact mem_image_of_mem _ hz⟩
  let U:=O∩V∩⋂i,J i
  have hUo:IsOpen U:=(hO.inter hVo).inter (isOpen_iInter_of_finite hJo)
  have hKU:K⊆U:=fun z hz=>⟨⟨hKO hz,hKV hz⟩,mem_iInter.2 (fun i=>hKJ i hz)⟩
  obtain ⟨R',hFill,_,hInc⟩:=actual_little_return_shrink_into_open hd hp R hUo hKU
  have hV':R'.L.V⊆U:=subset_closure.trans hInc
  refine ⟨R',hFill,hInc.trans (fun z hz=>hz.1.1),?_⟩
  intro i hi hip
  apply disjoint_left.2
  rintro z ⟨w,hw,rfl⟩ hz
  have hwU:=hV' (R'.L.closureIn (subset_closure hw))
  have hW':f^[i] w∈W:=by
    have hj:=mem_iInter.1 hwU.2 (⟨i,hip⟩:Fin p)
    simpa [J,hi.ne'] using hj
  exact disjoint_left.1 hVW (hV' hz).1.2 hW'

end GeneralMultibrot.ActualPrimitivePhaseSafeOriginalShrink
