/- A whole finite true model portrait can drop exactly one landing
star (all rays of that star), when the selected central closure
avoids the deleted rays.  Any excluded point avoiding the remaining
marks is separated from the whole remaining central component by a
single true pair of the same retained star. -/
module
public import GeneralMultibrot.ActualPrimitivePuzzleDeleteUnseenRays
public import GeneralMultibrot.ActualPrimitiveIntrinsicPairSeparator
public import GeneralMultibrot.ActualRelativeFirstKingdom
public import GeneralMultibrot.ActualOuterCellSeparators

public import GeneralMultibrot.ActualCriticalPairPuzzleItinerary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPrimitivePuzzleDeleteUnseenRays
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary (criticalOrbit_in_filled_of_connected)
namespace GeneralMultibrot.ActualPrimitiveFilteredModelPairExtract
set_option maxHeartbeats 2200000

theorem actual_pair_separates_after_deleting_one_star {d:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈multibrotSet d)(hb:b∈filledJuliaSet d c)
    {ι:Type*}[Fintype ι](u z:ι→ℂ)(hU:∀i,‖u i‖=1)(hInj:Injective u)
    (hL:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i))
      (𝓝[>]0) (𝓝 (z i)))
    (hTwo:∀i,∃j,j≠i∧z j=z i) {H:ℝ}(hH:0<H)
    (h0:(0:ℂ)∈puzzleRegion hd c (range u) H)
    (hDelete:∀i,z i=b→b∉closure (connectedComponentIn (puzzleRegion hd c (range u) H) 0))
    (hOut:b∉connectedComponentIn (puzzleRegion hd c (range u) H) 0):
    ∃i j, i≠j∧z i=z j∧z i≠b∧
      b∉connectedComponentIn (pairCompact hd c (u i) (u j) (z i))ᶜ 0∧
      ∀w∈filledJuliaSet d c,w∈connectedComponentIn (puzzleRegion hd c (range u) H) 0→
        w∈connectedComponentIn (pairCompact hd c (u i) (u j) (z i))ᶜ 0:=by
  classical
  let I : Type _ := {i:ι // z i≠b}
  let v:I→ℂ:=fun i=>u i
  let t:I→ℂ:=fun i=>z i
  have hRv:range v⊆range u:=by rintro _ ⟨i,rfl⟩;exact ⟨i.1,rfl⟩
  have hN:∀w∈range u,‖w‖=1:=by rintro _ ⟨i,rfl⟩;exact hU i
  have hRay:∀w∈range u,∃p:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>]0) (𝓝 p):=by
    rintro _ ⟨i,rfl⟩;exact ⟨_,hL i⟩
  have h0G:0∈filledJuliaSet d c:=by simpa only [criticalOrbit_zero] using criticalOrbit_in_filled_of_connected hd hc 0
  have hEq:=actual_remove_unseen_landed_rays hd hc h0G hRv (finite_range u) hN hRay
    hH h0 (by
      rintro _ ⟨⟨i,rfl⟩,hi⟩
      have he:z i=b:=by by_contra hh;exact hi ⟨⟨i,hh⟩,rfl⟩
      exact ⟨z i,hL i,he.symm ▸ hDelete i he⟩)
  have hN':∀w∈range v,‖w‖=1:=fun w hw=>hN w (hRv hw)
  have hL':∀w∈range v,∃p:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>]0) (𝓝 p):=
    fun w hw=>hRay w (hRv hw)
  have hHeight(w:ℂ)(hw:w∈filledJuliaSet d c):
      w∈connectedComponentIn (puzzleRegion hd c (range v) H) 0↔
      w∈connectedComponentIn (puzzleRegion hd c (range v) 1) 0:=
    actual_puzzle_phase_family_any_height hd hc (finite_range _) hN' hL' h0G hw hH zero_lt_one
  have hNot:b∉connectedComponentIn (puzzleRegion hd c (range v) 1) 0:=
    fun h=>hOut (hEq.symm ▸ (hHeight b hb).2 h)
  have h0N:∀i:I,0≠t i:=fun i he=>h0.2
    ⟨u i,⟨i.1,rfl⟩,Or.inr (he.symm ▸ hL i.1)⟩
  have hGraph:=actual_compact_graph_component_eq_slit hd hc v t (fun i=>hU i)
    (fun i=>hL i) h0G h0N
  have hI:Nonempty I:=by
    by_contra hn
    have hG:IsConnected (filledJuliaSet d c):=(connected_filledJulia_and_boundary hd hc).1
    have hEmpty:range v=∅:=by
      ext w
      constructor
      · rintro ⟨i,rfl⟩;exact False.elim (hn ⟨i⟩)
      · simp
    have hRegion:puzzleRegion hd c (range v) 1={z:ℂ|greenPotential d c z<1}:=by
      rw [hEmpty];ext w;simp [puzzleRegion,completeRaySet]
    have hSub:filledJuliaSet d c⊆{z:ℂ|greenPotential d c z<1}:=by
      intro w hw
      change greenPotential d c w<1
      rw [greenPotential_zero_of_mem_filled hd hw];norm_num
    apply hNot
    rw [hRegion]
    exact hG.isPreconnected.subset_connectedComponentIn h0G hSub hb
  let pick(p:ℂ):I:=if h:∃i:I,t i=p then Classical.choose h else Classical.choice hI
  let base(i:I):I:=pick (t i)
  have hBase(i:I):t (base i)=t i:=by
    have he:∃j:I,t j=t i:=⟨i,rfl⟩
    simp only [base,pick,dif_pos he]
    exact Classical.choose_spec he
  have hSame(i j:I)(h:t i=t j):base i=base j:=congrArg pick h
  let s:Finset I:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:I):i∈s∨∃j∈s,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=hTwo i.1
      let j':I:=⟨j,hj.trans_ne i.2⟩
      have hj':j'≠i:=fun h=>hji (congrArg Subtype.val h)
      have hB:base j'=i:=(hSame j' i hj).trans he.symm
      have hjs:j'∈s:=by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hj'
      exact Or.inr ⟨j',hjs,hB⟩
    · exact Or.inl (by simp [s,he])
  have hs:s.Nonempty:=by
    obtain ⟨i⟩:=hI
    rcases hCover i with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨_,hj⟩
  have hCrit:=actual_compact_graph_same_component_iff hd hc v t (fun i=>hU i)
    (fun i j he=>Subtype.ext (hInj he)) (fun i=>hL i)
    base hBase hSame s hs hCover (a:=0) (b:=b)
  rw [hGraph] at hCrit
  have hFail:¬∀i∈s,b∈connectedComponentIn
    (pairCompact hd c (v i) (v (base i)) (t i))ᶜ 0:=fun h=>hNot (hCrit.2 h)
  push_neg at hFail
  obtain ⟨i,hi,hBad⟩:=hFail
  have hiNe:i≠base i:=(Finset.mem_filter.1 hi).2
  refine ⟨i.1,(base i).1,fun he=>hiNe (Subtype.ext he),(hBase i).symm,i.2,hBad,?_⟩
  intro w hw hW
  have hW':w∈connectedComponentIn (puzzleRegion hd c (range v) 1) 0:=
    (hHeight w hw).1 (hEq ▸ hW)
  have hC:=actual_compact_graph_same_component_iff hd hc v t (fun i=>hU i)
    (fun i j he=>Subtype.ext (hInj he)) (fun i=>hL i)
    base hBase hSame s hs hCover (a:=0) (b:=w)
  rw [hGraph] at hC
  exact (hC.1 hW') i hi

end GeneralMultibrot.ActualPrimitiveFilteredModelPairExtract
