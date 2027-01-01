/-
Private general-degree Multibrot. Finite Phase A attachment marking
packaged directly on the true complete marked raw strips. Base and
successor preserve the actual cell proof data; the local-degree count
is a theorem, not an assumed combinatorial valence.
-/
module
public import GeneralMultibrot.ActualAttachmentInductionStep
public import GeneralMultibrot.ActualRawStripRelativeFiber

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualAttachmentInductionStep
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualMarkedStripCellRefinement
set_option maxHeartbeats 1800000

/-- Actual neighboring old vertices, marked by true distinct
excluded-side attachment prevertices of a complete raw strip. -/
structure CellMark {d:ℕ} {hd:2≤d} {c q:ℂ} {m:ℕ} {A B H:ℝ} {K W:Set ℂ}
    (M:MarkedStrip hd c m q A B H K W) (X Ω:Set ℂ) where
  label:↥(X∩frontier Ω)→Fin d
  inj:Injective label
  located:∀u:↥(X∩frontier Ω),u.1=M.x (label u)∨u.1∈outside hd c (M.x (label u)) (M.L (label u)) (M.R (label u))

/-- Every such actual marked cell has at most d distinct adjacent
old dividing centers. This is the invariant used by the gate bound. -/
theorem cell_mark_adjacent_card_le_degree {d:ℕ} {hd:2≤d} {c q:ℂ} {m:ℕ} {A B H:ℝ} {K W X Ω:Set ℂ}
    {M:MarkedStrip hd c m q A B H K W} (C:CellMark M X Ω) :Nat.card ↥(X∩frontier Ω)≤d := by
  simpa using Nat.card_le_card_of_injective C.label C.inj

/-- The initial actual one-star cell has its sole marked contact at
the designated raw strip divider. Its attachment marking is exact. -/
theorem actual_single_star_cell_mark {d:ℕ} {hd:2≤d} {c q b:ℂ} {m:ℕ} {A B H:ℝ} {K W Ω:Set ℂ}
    (M:MarkedStrip hd c m q A B H K W) {j:Fin d} (hb:M.x j=b) :
    Nonempty (CellMark M {b} Ω) := by
  refine ⟨⟨fun _=>j,?_,?_⟩⟩
  · intro u v _
    have hu:u.1=b:=u.2.1
    have hv:v.1=b:=v.2.1
    exact Subtype.ext (hu.trans hv.symm)
  · intro u;left
    exact (show u.1=b from u.2.1).trans hb.symm

/-- The actual marked-cell induction, directly in complete raw-strip
coordinates. The old boundary fiber is the full return's beta fiber
(by `marked_strip_full_relative_fiber`); the child genuinely avoids
all these old attachment vertices. The two exact inverse-sector
alternatives give the marked next cell without any new count axiom. -/
theorem actual_refine_marked_strip_cell {d n m m':ℕ} (hd:2≤d) {c q q' β b:ℂ}
    (hc:c∈multibrotSet d) {A B H A' B' H':ℝ} {K Wold C W X Y Ω P:Set ℂ}
    (M:MarkedStrip hd c m q A B H K Wold)
    (M':MarkedStrip hd c m' q' A' B' H' C W)
    (hFull:range M.x={w|w∈K∧(criticalIter d c)^[n] w=β})
    (old:CellMark M X Ω)
    (hX:X.Finite) (hAllK:X⊆filledJuliaSet d c) (hbX:b∉X)
    (hAdj:Y∩frontier P=insert b (X∩frontier P))
    (hOldAdj:X∩frontier P⊆X∩frontier Ω)
    (hCK:C⊆K) (hAvoid:∀r,M.x r∉C)
    (hH:0<H') (hYW:Y∩closure W={b}) (hXY:X⊆Y)
    {j:Fin d} (hb:M'.x j=b)
    (hP:P⊆inside hd c b (M'.L j) (M'.R j))
    (hRe: (∀r,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (M'.x r) (M'.L r) (M'.R r)))∨
      ∃ L R:ℝ,NextGap (landingAngles d hd c b) L R∧R<L+1∧
        phaseAngle L≠phaseAngle (M'.L j)∧
        InjOn ((criticalIter d c)^[n]) (K∩outside hd c b L R)) :
    Nonempty (CellMark M' Y P) := by
  have hOld(r:Fin d):M.L r<M.R r∧M.R r<M.L r+1∧
      M.L r∈landingAngles d hd c (M.x r)∧M.R r∈landingAngles d hd c (M.x r):=
    ⟨(M.pair_gap r).1.2.2.1,(M.pair_gap r).2,(M.pair_gap r).1.1,(M.pair_gap r).1.2.1⟩
  have hNew(r:Fin d):M'.L r<M'.R r∧M'.R r<M'.L r+1∧
      M'.L r∈landingAngles d hd c (M'.x r)∧M'.R r∈landingAngles d hd c (M'.x r):=
    ⟨(M'.pair_gap r).1.2.2.1,(M'.pair_gap r).2,(M'.pair_gap r).1.1,(M'.pair_gap r).1.2.1⟩
  have hy(r:Fin d):M.x r∈K∧(criticalIter d c)^[n] (M.x r)=β:=by
    have e:M.x r∈range M.x:=mem_range_self _
    rw [hFull] at e;exact e
  have hz(r:Fin d):M'.x r∈C:=by
    have e:M'.x r∈range M'.x:=mem_range_self _
    rw [M'.filled_fiber] at e;exact e.1
  have hzW(r:Fin d):M'.x r∈closure W:=M'.filled_capture (hz r)
  have hInside(r s:Fin d):M'.x s∈inside hd c (M.x r) (M.L r) (M.R r):=
    M.puncture_inward r ⟨hCK (hz s),fun e=>hAvoid r (e ▸ hz s)⟩
  have hRe':(∀r,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (M'.x r) (M'.L r) (M'.R r)))∨
      ∃ L R:ℝ,NextGap (landingAngles d hd c b) L R∧R<L+1∧
        NextGap (landingAngles d hd c b) (M'.L j) (M'.R j)∧phaseAngle L≠phaseAngle (M'.L j)∧
        InjOn ((criticalIter d c)^[n]) (K∩outside hd c b L R):=by
    rcases hRe with hCrit|⟨L,R,hLR,hR1,hNe,hI⟩
    · exact Or.inl hCrit
    · exact Or.inr ⟨L,R,hLR,hR1,hb ▸ (M'.pair_gap j).1,hNe,hI⟩
  obtain ⟨σ,hσ,hLoc,hReserved⟩:=actual_advance_neighbor_labels hd hc hX hAllK hbX hAdj hOldAdj M.injective_x hOld
    (fun r=>(hy r).1) (fun r=>(hy r).2) old.inj old.located hNew hInside
    (show 0<H'/(d:ℝ)^m' by positivity) hYW hzW M'.exact_source M'.disjoint_excluded hXY hb hP hRe'
  exact ⟨⟨σ,hσ,hLoc⟩⟩

end GeneralMultibrot.ActualMarkedStripCellRefinement
