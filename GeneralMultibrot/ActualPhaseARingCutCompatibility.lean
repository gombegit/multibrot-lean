/-
Private general-degree Multibrot AL6.6. The actual old annular
cell surrounds exactly its own next flower and is contained in the
global physical complement. A point in that annulus meets the
complete finite standard system precisely when it meets one of
that cell's actual radial cuts. Entire other-cell cuts are excluded
by actual old-cell disjointness, not a combinatorial drawing.
-/
module
public import GeneralMultibrot.ActualPhaseAStandardCutLines

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseARingCutCompatibility
set_option maxHeartbeats 1500000

/-- Exact compatibility of actual physical annuli with the
genuine global standard-cut system. -/
theorem actual_state_ring_cut_compatibility {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H):
    let Y:=flowerComplement Lnew H
    let J:=Σi:Fin p,Fin (B i).m
    let C:=fun a:J=>(B a.1).R '' cutStrip (B a.1).h ((B a.1).r a.2)
    ∀i:Fin p,(cell d hd c X H (S.sample i)\actualFlower Lnew i)⊆Y∧
      ∀z∈cell d hd c X H (S.sample i)\actualFlower Lnew i,
      z∈⋃a:J,C a↔z∈⋃j:Fin (B i).m,C ⟨i,j⟩:=by
  dsimp only
  let Ω:=fun i:Fin p=>cell d hd c X H (S.sample i)
  let K:=fun i:Fin p=>actualFlower Lnew i
  let Y:=flowerComplement Lnew H
  let J:=Σi:Fin p,Fin (B i).m
  let C:=fun a:J=>(B a.1).R '' cutStrip (B a.1).h ((B a.1).r a.2)
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hKO(i:Fin p):K i⊆Ω i:=(hGeo i).2.2.2.2.2.2
  have hΩfree(i:Fin p):Ω i⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  have hCSub(a:J):C a⊆Ω a.1\K a.1:=by
    rintro _ ⟨z,hz,rfl⟩;exact (B a.1).ann.maps hz.1
  intro i
  refine ⟨?_,?_⟩
  · intro z hz
    refine ⟨fun hzO=>hΩfree i hz.1 (Or.inr hzO),?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    by_cases he:j=i
    · exact hz.2 (he ▸ hj)
    · exact disjoint_left.1 (S.disjoint he) (hKO j hj) hz.1
  · intro z hz
    constructor
    · intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      cases j with
      | mk k l=>
        have he:k=i:=by
          by_contra hn
          exact disjoint_left.1 (S.disjoint hn) ((hCSub ⟨k,l⟩ hj).1) hz.1
        subst k
        exact mem_iUnion.2 ⟨l,hj⟩
    · intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      exact mem_iUnion.2 ⟨⟨i,j⟩,hj⟩

end GeneralMultibrot.ActualPhaseARingCutCompatibility
