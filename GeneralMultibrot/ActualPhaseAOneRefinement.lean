/-
Private general-degree Multibrot. Simultaneous Phase A finite step
on the genuine marked little-phase/strip data: all next cells are
actual global complement cells, pairwise disjoint and exhaustive;
each is Jordan, marked by exactly its true child contact, and has
injective old-neighbor attachments and at most d neighbors/gates.
This composes actual proven geometry rather than postulating a
schematic cell partition or degree count.
-/
module
public import GeneralMultibrot.ActualMarkedStripCellRefinement
public import GeneralMultibrot.ActualSimultaneousStarRefinement
public import GeneralMultibrot.ActualStarCrosscutJordan
public import GeneralMultibrot.ActualChildCellMaterial
public import GeneralMultibrot.ActualGlobalGateCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualChildCellMaterial GeneralMultibrot.ActualNewCellAdjacency
open GeneralMultibrot.ActualSimultaneousStarRefinement GeneralMultibrot.ActualStarCrosscutJordan
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
noncomputable section
namespace GeneralMultibrot.ActualPhaseAOneRefinement
set_option maxHeartbeats 2600000

/-- One actual simultaneous pure-satellite finite refinement, with
actual complete raw-strip marks and the actual normalized inverse
sector alternatives at each parent. All output cells are the true
global marked complement components. Their mark cardinality and
contact are derived from actual attachments, never stipulated. -/
theorem actual_complete_finite_cell_refinement {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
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
    (hRawSide:∀i j,inside hd c (b i) (L i j) (R i j)=
      inside hd c (b i) ((M' i j).L (r i j)) ((M' i j).R (r i j)))
    (hNewContactW:∀i j,(X∪range b)∩closure (W i j)={b i})
    (hRe:∀i j,
      (∀s,InjOn ((criticalIter d c)^[n]) (K i∩outside hd c ((M' i j).x s) ((M' i j).L s) ((M' i j).R s)))∨
      ∃ P Q:ℝ,NextGap (landingAngles d hd c (b i)) P Q∧Q<P+1∧
        phaseAngle P≠phaseAngle ((M' i j).L (r i j))∧
        InjOn ((criticalIter d c)^[n]) (K i∩outside hd c (b i) P Q)) :
    ∃ y:ι→Fin q→ℂ,
    let Y:=X∪range b
    let E:=fun i j=>cell d hd c Y H (y i j)
    (∀i j,E i j=cell d hd c X H (a i)∩sectorBelow hd c (L i j) (R i j) H (b i))∧
    Pairwise (fun (ij kl:ι×Fin q)=>Disjoint (E ij.1 ij.2) (E kl.1 kl.2))∧
    (⋃i,⋃j,E i j)=(truncatedCuts d hd c Y H)ᶜ∧
    ∀i j,TauCeti.IsJordanDomain (E i j)∧C i j⊆closure (E i j)∧Y∩C i j={b i}∧
      Nonempty (CellMark (M' i j) Y (E i j))∧Nat.card ↥(Y∩frontier (E i j))≤d := by
  classical
  let Ω:=fun i=>cell d hd c X H (a i)
  let Y:=X∪range b
  let T:=fun i j=>Ω i∩sectorBelow hd c (L i j) (R i j) H (b i)
  have hLocal(i:ι)(j:Fin q):b i∈Ω i∧b i∉X∧C i j\{b i}⊆T i j∧
      b i∈frontier (T i j)∧C i j⊆closure (T i j):=
    actual_child_puncture_refines_cell hd hc hH hX hOld (hKglob i) (hKcl i) (hContact i)
      (hCK i j) (hOldOut i j) (hCcon i j) (hbC i j) (hCne i j) (hGap i j).1 (hGap i j).2 (hCside i j)
  let z0:Fin q:=⟨0,by omega⟩
  have hbΩ(i:ι):b i∈Ω i:=(hLocal i z0).1
  have hbX(i:ι):b i∉X:=(hLocal i z0).2.1
  have hY(i:ι)(j:Fin q):(T i j).Nonempty:=(hCne i j).mono (hLocal i j).2.2.1
  choose y hy using hY
  have hPhaseNe(i:ι):phaseAngle (L i z0)≠phaseAngle (R i z0):=
    phaseAngle_ne_of_strict_turn (hGap i z0).1.2.2.1 (hGap i z0).2
  obtain ⟨hE,hEDis,hECov⟩:=actual_simultaneous_refinement hd (Nat.mul_pos hn (by omega:q>0)) hc hH hX hOld hbX hbΩ hOldDis hOldCov
    hP hμ (fun i=>(hGap i z0).1.1) (fun i=>(hGap i z0).1.2.1) hPhaseNe hPer hGap hInj hCov hy
  let E:=fun i j=>cell d hd c Y H (y i j)
  refine ⟨y,hE,hEDis,hECov,?_⟩
  have hKG:X⊆filledJuliaSet d c:=by
    intro x hx
    obtain ⟨p,hp,hpc⟩:=hOld x hx
    obtain ⟨u,hu⟩:=(full_phases_finite_nonempty hd hc hp hpc).2
    exact (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  intro i j
  have hEi:E i j=T i j:=hE i j
  have hJ:TauCeti.IsJordanDomain (E i j):=by
    rw [hEi]
    exact (actual_old_jordan_host_splits hd hc hH hX hOld (hbX i) (hbΩ i) (hOldJ i)
      (hGap i j).1.2.2.1 (hGap i j).2 (hGap i j).1.1 (hGap i j).1.2.1).1
  have hCl:C i j⊆closure (E i j):=by rw [hEi];exact (hLocal i j).2.2.2.2
  have hCnew:Y∩C i j={b i}:=actual_new_mark_contact hContact hOther (hCK i j) (hOldOut i j) (hbC i j)
  have hES:E i j⊆Ω i:=by rw [hEi];exact inter_subset_left
  have hbF:b i∈frontier (E i j):=by rw [hEi];exact (hLocal i j).2.2.2.1
  obtain ⟨hAdj,hOldAdj⟩:=actual_refined_adjacent_vertices hd hc hH hX hOld hbX hbΩ hOldDis ha hES hbF
  have hSide:E i j⊆inside hd c (b i) ((M' i j).L (r i j)) ((M' i j).R (r i j)):=by
    rw [←hRawSide i j,hEi]
    exact fun z hz=>hz.2.1
  have hMark:=actual_refine_marked_strip_cell hd hc (M i) (M' i j) (hOldFull i) (old i) hX hKG (hbX i)
    hAdj hOldAdj (hCK i j) (hAllOldOut i j) (hH' i j) (hNewContactW i j) subset_union_left (hReserved i j) hSide (hRe i j)
  obtain ⟨mark⟩:=hMark
  exact ⟨hJ,hCl,hCnew,⟨mark⟩,cell_mark_adjacent_card_le_degree mark⟩

end GeneralMultibrot.ActualPhaseAOneRefinement
