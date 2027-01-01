/-
Private general-degree Multibrot.
Simultaneous actual old-star refinement in every parent cell.
Different new dividing stars live in disjoint old hosts; all actual
child-sector intersections are complete global refined cells, and
the finite family covers the entire complement of new cuts.
-/
module
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualSingleCellRefinement

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualSimultaneousStarRefinement
set_option maxHeartbeats 2100000

/-- Every actual child marked gap in every old host gives exactly
one complete GLOBAL refined cell. The entire old complement is
partitioned, each new divider is inserted exactly into its own
host, and no unmarked extra cell is left behind. -/
theorem actual_simultaneous_refinement {d p m q:ℕ} (hd:2≤d) (hm:0<m)
    {c:ℂ} (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃j,ExactPeriodicPoint d c x j∧1<‖cycleMultiplier d c x j‖)
    {ι:Type*} [Finite ι] {a b:ι→ℂ}
    (hbX:∀i,b i∉X)
    (hbHost:∀i,b i∈cell d hd c X H (a i))
    (hOldDis:Pairwise (fun i j=>Disjoint (cell d hd c X H (a i)) (cell d hd c X H (a j))))
    (hOldCov:(⋃ i,cell d hd c X H (a i))=(truncatedCuts d hd c X H)ᶜ)
    (hp:∀i,ExactPeriodicPoint d c (b i) p)
    (hμ:∀i,1<‖cycleMultiplier d c (b i) p‖)
    {a0 b0:ι→ℝ}
    (ha0:∀i,a0 i∈landingAngles d hd c (b i)) (hb0:∀i,b0 i∈landingAngles d hd c (b i))
    (hne:∀i,phaseAngle (a0 i)≠phaseAngle (b0 i))
    (hPer:∀i,(phaseAngle (a0 i))^(d^m)=phaseAngle (a0 i))
    {L R:ι→Fin q→ℝ}
    (hGap:∀i j,NextGap (landingAngles d hd c (b i)) (L i j) (R i j)∧R i j<L i j+1)
    (hInj:∀i,Injective (fun j=>phaseAngle (L i j)))
    (hCov:∀i,∀θ∈landingAngles d hd c (b i),∃j,phaseAngle θ=phaseAngle (L i j))
    {y:ι→Fin q→ℂ}
    (hy:∀i j,y i j∈cell d hd c X H (a i)∩sectorBelow hd c (L i j) (R i j) H (b i)) :
    let Y:=X∪range b
    let P:=fun i j=>cell d hd c Y H (y i j)
    (∀i j,P i j=cell d hd c X H (a i)∩sectorBelow hd c (L i j) (R i j) H (b i))∧
    Pairwise (fun (ij kl:ι×Fin q)=>Disjoint (P ij.1 ij.2) (P kl.1 kl.2))∧
    (⋃ i,⋃ j,P i j)=(truncatedCuts d hd c Y H)ᶜ := by
  dsimp only
  let Y:=X∪range b
  let Ω:=fun i=>cell d hd c X H (a i)
  let P0:=fun i j=>cell d hd c (insert (b i) X) H (y i j)
  let P:=fun i j=>cell d hd c Y H (y i j)
  have hLocal(i:ι): (∀j,P0 i j=Ω i∩sectorBelow hd c (L i j) (R i j) H (b i))∧
      Pairwise (fun j k=>Disjoint (P0 i j) (P0 i k))∧
      (⋃j,P0 i j)=Ω i\star d hd c (b i):=
    actual_refined_host_partition hd hm hc hX hOld (hbX i) (hp i) (hμ i) (ha0 i) (hb0 i)
      (hne i) (hPer i) hH (hGap i) (hInj i) (hCov i) (hy i)
  have hStar(i:ι):star d hd c (b i)∩{z|greenPotential d c z<H}⊆Ω i:=by
    have e:=new_star_in_its_old_cell hd hc (hbX i) (full_phases_finite_nonempty hd hc (hp i) (hμ i)).2 hH
    have he:Ω i=cell d hd c X H (b i):=connectedComponentIn_eq (hbHost i)
    exact Eq.mpr (congrArg (fun S:Set ℂ=>star d hd c (b i)∩{z|greenPotential d c z<H}⊆S) he) e
  have hYcut:truncatedCuts d hd c Y H=truncatedCuts d hd c X H∪⋃i,star d hd c (b i):=by
    ext z
    change z∈oldCuts d hd c Y∨z∈outer d c H ↔
      (z∈oldCuts d hd c X∨z∈outer d c H)∨z∈⋃i,star d hd c (b i)
    simp only [oldCuts,mem_iUnion,Y,mem_union,mem_range]
    constructor
    · rintro (⟨w,(hw|⟨i,rfl⟩),hz⟩|h)
      · exact Or.inl (Or.inl ⟨w,hw,hz⟩)
      · exact Or.inr ⟨i,hz⟩
      · exact Or.inl (Or.inr h)
    · rintro ((⟨w,hw,hz⟩|h)|⟨i,hz⟩)
      · exact Or.inl ⟨w,Or.inl hw,hz⟩
      · exact Or.inr h
      · exact Or.inl ⟨b i,Or.inr ⟨i,rfl⟩,hz⟩
  have hEq(i:ι)(j:Fin q):P i j=P0 i j:=by
    have hSub0:P0 i j⊆Ω i:=by rw [(hLocal i).1 j];exact inter_subset_left
    have hyP0:y i j∈P0 i j:=by rw [(hLocal i).1 j];exact hy i j
    have hPsub:P0 i j⊆(truncatedCuts d hd c Y H)ᶜ:=by
      intro z hz hY
      rw [hYcut] at hY
      rcases hY with hOld|hStars
      · exact connectedComponentIn_subset _ _ (hSub0 hz) hOld
      · obtain ⟨k,hk⟩:=mem_iUnion.1 hStars
        have hzH:greenPotential d c z<H:=by
          by_contra! e
          exact connectedComponentIn_subset _ _ (hSub0 hz) (Or.inr (show z∈outer d c H from e))
        by_cases e:k=i
        · subst k
          exact connectedComponentIn_subset _ _ hz (Or.inl (mem_iUnion₂.2 ⟨b i,mem_insert _ _,hk⟩))
        · exact disjoint_left.1 (hOldDis (Ne.symm e)) (hSub0 hz) (hStar k ⟨hk,hzH⟩)
    have hCutSub:truncatedCuts d hd c (insert (b i) X) H⊆truncatedCuts d hd c Y H:=by
      intro z hz
      rw [hYcut]
      rcases hz with h|h
      · obtain ⟨w,hw,hzw⟩:=mem_iUnion₂.1 h
        rcases mem_insert_iff.1 hw with rfl|hw
        · exact Or.inr (mem_iUnion.2 ⟨i,hzw⟩)
        · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨w,hw,hzw⟩))
      · exact Or.inl (Or.inr h)
    have hFirst:P i j⊆P0 i j:=connectedComponentIn_mono _ (compl_subset_compl.mpr hCutSub)
    exact subset_antisymm hFirst (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyP0 hPsub)
  have hP(i:ι)(j:Fin q):P i j=Ω i∩sectorBelow hd c (L i j) (R i j) H (b i):=(hEq i j).trans ((hLocal i).1 j)
  refine ⟨hP,?_,?_⟩
  · intro ij kl hne
    rcases eq_or_ne ij.1 kl.1 with he|he
    · have hSecond:ij.2≠kl.2:=fun e=>hne (Prod.ext he e)
      have hPair:(P ij.1 ij.2)=(P0 ij.1 ij.2):=hEq _ _
      have hPair':(P kl.1 kl.2)=(P0 ij.1 kl.2):=by rw [hEq,he]
      change Disjoint (P ij.1 ij.2) (P kl.1 kl.2)
      rw [hPair,hPair']
      exact (hLocal ij.1).2.1 hSecond
    · have hPS(i:ι)(j:Fin q):P i j⊆Ω i:=by rw [hP i j];exact inter_subset_left
      exact (hOldDis he).mono (hPS _ _) (hPS _ _)
  · ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      obtain ⟨j,hzP⟩:=mem_iUnion.1 hi
      exact connectedComponentIn_subset _ _ hzP
    · intro hz
      rw [hYcut] at hz
      have hzOld:z∈(truncatedCuts d hd c X H)ᶜ:=fun h=>hz (Or.inl h)
      rw [←hOldCov] at hzOld
      obtain ⟨i,hzi⟩:=mem_iUnion.1 hzOld
      have hzNo:z∉star d hd c (b i):=fun h=>hz (Or.inr (mem_iUnion.2 ⟨i,h⟩))
      have hzU:z∈⋃j,P0 i j:=by rw [(hLocal i).2.2];exact ⟨hzi,hzNo⟩
      obtain ⟨j,hzj⟩:=mem_iUnion.1 hzU
      refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,?_⟩⟩
      change z∈P i j
      rw [hEq];exact hzj

end GeneralMultibrot.ActualSimultaneousStarRefinement
