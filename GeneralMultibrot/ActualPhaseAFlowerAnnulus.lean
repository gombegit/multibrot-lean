/-
Private general-degree Multibrot. Every genuine old-phase flower is
a nontrivial FULL compact continuum inside the true Jordan old host.
Thus its actual physical complement in that host has the genuine
annular strip chart, not an abstract annular model.
-/
module
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.ActualJordanAnnularOuterLift

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanAnnularOuterLift
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseAFlowerAnnulus
set_option maxHeartbeats 2100000

/-- The actual full flower is a finite union of compact full child
phases; their only mutual contact is the one true dividing cusp,
by the complete distinct actual gap assignment. -/
theorem actual_state_next_flower_full {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold) (i:Fin p) :
    IsPreconnected (actualFlower Lnew i)ᶜ∧(actualFlower Lnew i).Nontrivial := by
  classical
  let f:=criticalIter d c
  have hp:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨hP,hY⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  let b:ℂ:=f^[i.val] N.y
  let C:=fun j:ℕ=>f^[j*p+i.val+1] '' littleFill Lnew
  have hGeo:=actual_relative_marked_children_geometry hd hq i.isLt hc hP Lold Lnew
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hY N.gap.1 N.phaseFixed N.phaseMinimal
  obtain ⟨A,B,hGap,hInj,hCov,hSide⟩:=hGeo.2.1
  have hUfull:IsPreconnected Lnew.Uᶜ:=by
    rw [G.Ueq];exact actual_return_source_full hd Lnew.Vopen G.Vbounded G.Vfull
  have hKFull:=littleFill_full_of_source_full hd Lnew hUfull
  have hKc:=actual_littleFill_connected hd hpq Lnew G.Ueq G.Vbounded G.Vfull G.skip G.zero
  have hCcompact:∀j<q,IsCompact (C j):=fun j hj=> (hGeo.1 ⟨j,hj⟩).2.2.1
  have hCfull:∀j<q,IsPreconnected (C j)ᶜ:=by
    intro j hj
    have hlt:j*p+i.val+1≤p*q:=by
      calc j*p+i.val+1≤(j+1)*p:=by rw [Nat.add_mul,one_mul];have hi:=i.isLt;omega
        _≤q*p:=Nat.mul_le_mul_right _ (by omega)
        _=p*q:=Nat.mul_comm _ _
    have hbC:b∈C j:=(hGeo.1 ⟨j,hj⟩).2.1
    have hEq:=little_phase_component hd Lnew hKc.isPreconnected hlt hbC
    change C j=connectedComponentIn ((f^[p*q-(j*p+i.val+1)]) ⁻¹' littleFill Lnew) b at hEq
    rw [hEq]
    refine compact_preimage_component_full (return_continuous d c _) (iterate_isOpenMap hd c _)
      (littleFill_isCompact Lnew) hKFull ?_
    rw [←hEq];exact (hCcompact j hj).isBounded
  have hTouch:∀j k,j<k→k<q→∀z∈C j∩C k,z=b:=by
    intro j k hjk hk z hz
    let j':Fin q:=⟨j,hjk.trans hk⟩
    let k':Fin q:=⟨k,hk⟩
    by_contra hNe
    have hzJ:=hSide j' ⟨hz.1,by simpa [b] using hNe⟩
    have hzK:=hSide k' ⟨hz.2,by simpa [b] using hNe⟩
    have h:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j').1 (hGap j').2 (hGap k').1 (hGap k').2 ⟨z,hzJ,hzK⟩
    exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hInj h.1))
  have hFull: IsPreconnected (⋃ j∈Finset.range q,C j)ᶜ:=(finite_marked_union_full C (fun _=>b) q hCcompact hCfull hTouch).2
  have he:actualFlower Lnew i=⋃j∈Finset.range q,C j:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨j.val,Finset.mem_range.2 j.isLt,hj⟩
    · intro hz
      obtain ⟨j,hj,hz'⟩:=mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨j,Finset.mem_range.1 hj⟩,hz'⟩
  refine ⟨he.symm ▸ hFull,?_⟩
  let j:Fin q:=⟨0,by omega⟩
  obtain ⟨z,hz⟩:=(hGeo.1 j).2.2.2.2
  exact ⟨b,mem_iUnion.2 ⟨j,(hGeo.1 j).2.1⟩,z,mem_iUnion.2 ⟨j,hz.1⟩,fun he=>hz.2 (mem_singleton_iff.2 he.symm)⟩

/-- Actual flower annulus with the genuine marked Jordan upper lift.
The geometry is instantiated directly from the verified finite
pure-satellite inductive states, not provided as a separate axiom. -/
theorem actual_state_flower_annular_chart {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold) (i:Fin p) :
    let U:=cell d hd c X H (S.sample i)
    let K:=actualFlower Lnew i
    ∃R h,AnnularStripCover h (U\K) R∧
      (∀y∈U\K,∃z∈verticalStrip h,R z=y)∧
      (∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)∧
      (∀a∈K,∀z∈verticalStrip h,∃L,WindingWitness (fun t:ℝ=>R (z+(t:ℂ)*I)) a 1 L)∧
      (∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)∧
      (∀t>0,∃O∈𝓝ˢ K,O∩(U\K)⊆R '' verticalStrip (min t h))∧
      Nonempty (JordanOuterLift U K R h) := by
  let U:=cell d hd c X H (S.sample i)
  let K:=actualFlower Lnew i
  obtain ⟨hKc,hKconn,hb,hBK,hNo,hRet,hKU⟩:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i
  obtain ⟨hKfull,hKnt⟩:=actual_state_next_flower_full hd hq hc hy Lold Lnew O G S N hSub i
  obtain ⟨R,h,A,hRs,hRf,hRw,hLow,hOnto⟩:=actual_annular_chart (S.jordan i).isOpen
    (S.jordan i).isSimplyConnected (S.jordan i).isBounded hKc hKconn hKfull hKnt hKU
  exact ⟨R,h,A,hRs,hRf,hRw,hLow,hOnto,actual_jordan_outer_lift (S.jordan i) hKc hKnt.nonempty hKU A hRs hRf hRw hLow⟩

end GeneralMultibrot.ActualPhaseAFlowerAnnulus
