/-
Private general-degree Multibrot. One simultaneous finite Phase A
step with only the actual critical child's normalized inverse
family in each parent. The noncritical alternative and the precise
raw distinguished sector agreement are derived by actual full gap
assignment, not asked as independent hypotheses for each child.
-/
module
public import GeneralMultibrot.ActualPhaseAOneRefinement
public import GeneralMultibrot.ActualSharedChildGapMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseAOneRefinement GeneralMultibrot.ActualSharedChildGapMark
noncomputable section
namespace GeneralMultibrot.ActualPhaseARefinementFromCritical
set_option maxHeartbeats 2000000

theorem actual_complete_finite_cell_refinement_from_critical_inverse {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c:ℂ} (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {ι:Type*} [Finite ι] {a b β:ι→ℂ}
    {K Wold:ι→Set ℂ} {m:ι→ℕ} {u:ι→ℂ} {A B Hold:ι→ℝ}
    (M:∀i,MarkedStrip hd c (m i) (u i) (A i) (B i) (Hold i) (K i) (Wold i))
    (old:∀i,CellMark (M i) X (cell d hd c X H (a i)))
    (hOldFull:∀i,range (M i).x={z|z∈K i∧(criticalIter d c)^[n] z=β i})
    (hKglob:∀i,K i⊆filledJuliaSet d c)
    (hKcl:∀i,K i⊆closure (cell d hd c X H (a i)))
    (hContact:∀i,X∩K i={β i})
    (hOldDis:Pairwise (fun i j=>Disjoint (cell d hd c X H (a i)) (cell d hd c X H (a j))))
    (hOldCov:(⋃i,cell d hd c X H (a i))=(truncatedCuts d hd c X H)ᶜ)
    (hOldJ:∀i,TauCeti.IsJordanDomain (cell d hd c X H (a i)))
    (ha:∀i,a i∉truncatedCuts d hd c X H)
    (hP:∀i,ExactPeriodicPoint d c (b i) n) (hμ:∀i,1<‖cycleMultiplier d c (b i) n‖)
    {L R:ι→Fin q→ℝ}
    (hGap:∀i j,NextGap (landingAngles d hd c (b i)) (L i j) (R i j)∧R i j<L i j+1)
    (hInj:∀i,Injective (fun j=>phaseAngle (L i j)))
    (hCov:∀i,∀θ∈landingAngles d hd c (b i),∃j,phaseAngle θ=phaseAngle (L i j))
    (hPer:∀i,(phaseAngle (L i ⟨0,by omega⟩))^(d^(n*q))=phaseAngle (L i ⟨0,by omega⟩))
    {C W:ι→Fin q→Set ℂ} {m':ι→Fin q→ℕ} {u':ι→Fin q→ℂ} {A' B' H':ι→Fin q→ℝ}
    (M':∀i j,MarkedStrip hd c (m' i j) (u' i j) (A' i j) (B' i j) (H' i j) (C i j) (W i j))
    (hH':∀i j,0<H' i j)
    (hCK:∀i j,C i j⊆K i) (hbC:∀i j,b i∈C i j)
    (hOldOut:∀i j,β i∉C i j) (hAllOldOut:∀i j r,(M i).x r∉C i j)
    (hCcon:∀i j,IsPreconnected (C i j)) (hCne:∀i j,(C i j\{b i}).Nonempty)
    (hCside:∀i j,C i j\{b i}⊆inside hd c (b i) (L i j) (R i j))
    (hOther:∀i j,i≠j→b j∉K i)
    (r:ι→Fin q→Fin d) (hReserved:∀i j,(M' i j).x (r i j)=b i)
    (hNewContactW:∀i j,(X∪range b)∩closure (W i j)={b i})
    (critical:ι→Fin q)
    (hInvCritical:∀i s,InjOn ((criticalIter d c)^[n])
      (K i∩outside hd c ((M' i (critical i)).x s) ((M' i (critical i)).L s) ((M' i (critical i)).R s))) :
    ∃ y:ι→Fin q→ℂ,
    let Y:=X∪range b
    let E:=fun i j=>cell d hd c Y H (y i j)
    (∀i j,E i j=cell d hd c X H (a i)∩sectorBelow hd c (L i j) (R i j) H (b i))∧
    Pairwise (fun (ij kl:ι×Fin q)=>Disjoint (E ij.1 ij.2) (E kl.1 kl.2))∧
    (⋃i,⋃j,E i j)=(truncatedCuts d hd c Y H)ᶜ∧
    ∀i j,TauCeti.IsJordanDomain (E i j)∧C i j⊆closure (E i j)∧Y∩C i j={b i}∧
      Nonempty (CellMark (M' i j) Y (E i j))∧Nat.card ↥(Y∩frontier (E i j))≤d := by
  have hRawSide(i:ι)(j:Fin q):inside hd c (b i) (L i j) (R i j)=
      inside hd c (b i) ((M' i j).L (r i j)) ((M' i j).R (r i j)):=
    (actual_reserved_strip_sector_eq_assigned hd hc (M' i j) (hReserved i j) (hCne i j)
      (hGap i j).1 (hGap i j).2 (hCside i j)).symm
  have hLeft(i:ι)(j:Fin q):phaseAngle ((M' i j).L (r i j))=phaseAngle (L i j):=
    (actual_reserved_strip_gap_is_assigned_child hd hc (M' i j) (hReserved i j) (hCne i j)
      (hGap i j).1 (hGap i j).2 (hCside i j)).1
  have hRe(i:ι)(j:Fin q):
      (∀s,InjOn ((criticalIter d c)^[n]) (K i∩outside hd c ((M' i j).x s) ((M' i j).L s) ((M' i j).R s)))∨
      ∃ P Q:ℝ,NextGap (landingAngles d hd c (b i)) P Q∧Q<P+1∧
        phaseAngle P≠phaseAngle ((M' i j).L (r i j))∧
        InjOn ((criticalIter d c)^[n]) (K i∩outside hd c (b i) P Q):=by
    by_cases e:j=critical i
    · subst j;exact Or.inl (hInvCritical i)
    · let P:ℝ:=(M' i (critical i)).L (r i (critical i))
      let Q:ℝ:=(M' i (critical i)).R (r i (critical i))
      have hG:NextGap (landingAngles d hd c (b i)) P Q:=
        hReserved i (critical i) ▸ ((M' i (critical i)).pair_gap (r i (critical i))).1
      have hQ:Q<P+1:=((M' i (critical i)).pair_gap (r i (critical i))).2
      have hNe:phaseAngle P≠phaseAngle ((M' i j).L (r i j)):=by
        intro he
        exact e (((hInj i) ((hLeft i (critical i)).symm.trans (he.trans (hLeft i j)))).symm)
      have hI:InjOn ((criticalIter d c)^[n]) (K i∩outside hd c (b i) P Q):=by
        rw [←hReserved i (critical i)]
        exact hInvCritical i (r i (critical i))
      exact Or.inr ⟨P,Q,hG,hQ,hNe,hI⟩
  exact actual_complete_finite_cell_refinement hd hn hq hc hH hX hOld M old hOldFull hKglob hKcl hContact hOldDis hOldCov hOldJ ha hP hμ
    hGap hInj hCov hPer M' hH' hCK hbC hOldOut hAllOldOut hCcon hCne hCside hOther r hReserved hRawSide hNewContactW hRe

end GeneralMultibrot.ActualPhaseARefinementFromCritical
