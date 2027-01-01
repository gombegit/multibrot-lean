/-
SPDX-License-Identifier: Apache-2.0
Actual lifted canonical-ray/marked collar label relations: same outer
component across a true low stem, and outer distinction forced by missing
an inner collar. The no-common-side alternative identifies a genuine
separating proper lifted line for two open connected endpoint regions.
-/
module
public import GeneralMultibrot.PrimitiveMarkedEndLabels
public import GeneralMultibrot.PrimitiveDiskShellCoverage
public import GeneralMultibrot.PrimitiveCanonicalWedge

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveMarkedEndLabels GeneralMultibrot.PrimitiveFiniteCollars
open GeneralMultibrot.PrimitiveNestedCollars GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.PrimitiveCanonicalLiftedCuts GeneralMultibrot.PrimitiveLiftedLines
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveFiniteCutSystem

namespace GeneralMultibrot.PrimitiveCollarLineLabels
noncomputable section
set_option maxHeartbeats 5000000

/-- An actual path in a region gives actual membership of the endpoint in
the initial connected component, by its continuous connected image. -/
theorem joined_mem_component {O : Set ℂ} {x y : ℂ} (h : JoinedIn O x y) : y∈connectedComponentIn O x := by
  obtain ⟨p,hp⟩ := h
  exact (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0,p.source⟩
    (by rintro _ ⟨t,rfl⟩;exact hp t) ⟨1,p.target⟩

variable {ι : Type*} [Finite ι] (C : ι→Set ℂ) (g : ι→(ℂ≃ₜℂ)) (R r : ι→ℝ)
    (hR : ∀ i,1<R i) (hr : ∀ i,1<r i∧r i≤R i)
    (hE : ∀ i,C i=g i '' closedBall 0 1)
    (hOuter : ∀ i j,i≠j→Disjoint (g i '' closedBall 0 (R i)) (g j '' closedBall 0 (R j)))
    (P : ℂ→↥((⋃ i,C i)ᶜ)) (hP : IsCoveringMap P)

def LiftShell (ρ : ι→ℝ) (i : ι) : Set ℂ := (fun z=>(P z:ℂ)) ⁻¹' shell (g i) (ρ i)

def GlobalOuter : Set ℂ := (fun z=>(P z:ℂ)) ⁻¹' (⋃ i,outerOpen g R i)

include hR hE hOuter

theorem globalOuter_eq : GlobalOuter C g R P=⋃ i,LiftShell C g P R i := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (show (P z:ℂ)∈⋃ i,outerOpen g R i from hz)
    apply mem_iUnion.2
    refine ⟨i,?_⟩
    change (P z:ℂ)∈shell (g i) (R i)
    rw [←outerOpen_diff_eq_shell C g R hR hE hOuter]
    exact ⟨hi,(P z).property⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    change (P z:ℂ)∈shell (g i) (R i) at hi
    rw [←outerOpen_diff_eq_shell C g R hR hE hOuter] at hi
    exact mem_iUnion.2 ⟨i,hi.1⟩

theorem liftShell_disjoint (i j : ι) (h : i≠j) : Disjoint (LiftShell C g P R i) (LiftShell C g P R j) := by
  refine disjoint_left.2 fun z hz hw=>?_ 
  change (P z:ℂ)∈shell (g i) (R i) at hz
  change (P z:ℂ)∈shell (g j) (R j) at hw
  rw [←outerOpen_diff_eq_shell C g R hR hE hOuter] at hz hw
  exact disjoint_left.1 (outerOpen_disjoint C g R hR hE hOuter i j h) hz.1 hw.1

include hP

theorem liftShell_open (ρ : ι→ℝ) (i : ι) : IsOpen (LiftShell C g P ρ i) :=
  (shell_open (g i) (ρ i)).preimage (continuous_subtype_val.comp hP.continuous)

theorem globalOuter_open : IsOpen (GlobalOuter C g R P) := by
  rw [globalOuter_eq C g R hR hE hOuter P]
  exact isOpen_iUnion (liftShell_open C g R hR hE hOuter P hP R)

theorem outer_component_eq {i : ι} {z : ℂ} (hz : z∈LiftShell C g P R i) :
    connectedComponentIn (GlobalOuter C g R P) z=connectedComponentIn (LiftShell C g P R i) z := by
  rw [globalOuter_eq C g R hR hE hOuter P]
  exact component_disjoint_open_union (LiftShell C g P R) (liftShell_open C g R hR hE hOuter P hP R)
    (liftShell_disjoint C g R hR hE hOuter P) hz

include hr

theorem inner_component_subset_outer {i : ι} {z : ℂ} (hz : z∈LiftShell C g P r i) :
    connectedComponentIn (LiftShell C g P r i) z⊆connectedComponentIn (GlobalOuter C g R P) z := by
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz)
  refine (connectedComponentIn_subset _ _).trans ?_
  rw [globalOuter_eq C g R hR hE hOuter P]
  refine (preimage_mono (shell_mono (g i) (hr i).2)).trans (subset_iUnion (LiftShell C g P R) i)

/-- If an actual low point z misses the inner endpoint component based at
x, their outer labels are distinct. Nested collar identity rules out a
spurious crossing through another lift of the same annular end. -/
theorem actual_outer_label_distinct {i j : ι} {x z : ℂ}
    (hx : x∈LiftShell C g P r i) (hz : z∈LiftShell C g P r j)
    (hMiss : z∉connectedComponentIn (LiftShell C g P r i) x) :
    Disjoint (connectedComponentIn (GlobalOuter C g R P) z) (connectedComponentIn (GlobalOuter C g R P) x) := by
  have hxR : x∈LiftShell C g P R i := preimage_mono (shell_mono (g i) (hr i).2) hx
  have hzR : z∈LiftShell C g P R j := preimage_mono (shell_mono (g j) (hr j).2) hz
  refine disjoint_left.2 ?_
  intro w hwz hwx
  have hzX : z∈connectedComponentIn (GlobalOuter C g R P) x := by
    rw [connectedComponentIn_eq hwx,←connectedComponentIn_eq hwz]
    apply mem_connectedComponentIn
    rw [globalOuter_eq C g R hR hE hOuter P]
    exact mem_iUnion.2 ⟨j,hzR⟩
  rw [outer_component_eq C g R hR hE hOuter P hP hxR] at hzX
  have hi : i=j := by
    by_contra hne
    exact disjoint_left.1 (liftShell_disjoint C g R hR hE hOuter P i j hne) (connectedComponentIn_subset _ _ hzX) hzR
  subst j
  have hj : JoinedIn (LiftShell C g P R i) x z := joined_in_open_component (liftShell_open C g R hR hE hOuter P hP R i)
    (mem_connectedComponentIn hxR) hzX
  have hj' := actual_nested_collar_joined hP (g i) (hr i).2 (shell_avoids_disks C g R hR hE hOuter i) hx hz hj
  exact hMiss (joined_mem_component hj')

omit hR hr hE hOuter hP

/-- A low true stem remains in its lifted outer-collar component between
any two positive heights not exceeding the captured threshold. -/
theorem actual_low_stem_joined {T D : Set ℂ} (X : ActualHullExterior T) (hDT : D⊆T)
    (P : ℂ→↥(Dᶜ)) (a : canonicalAngles X.Ψ D) (k : ℂ≃ₜℂ)
    (hK : ∀ t : ℝ,P (k (t:ℂ))=baseCut X hDT a t)
    {O : Set ℂ} {δ : ℝ} (hLow : ∀ x∈Ioc (0:ℝ) δ,X.Ψ (x,a.val)∈O)
    {s t : ℝ} (hs : Real.exp s≤δ) (ht : Real.exp t≤δ) :
    JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' O) (k (s:ℂ)) (k (t:ℂ)) := by
  let f : ℝ→ℂ := fun x=>k (x:ℂ)
  have hf : Continuous f := k.continuous.comp continuous_ofReal
  have hj := ((convex_uIcc s t).isPathConnected ⟨s,left_mem_uIcc⟩).joinedIn s left_mem_uIcc t right_mem_uIcc
  refine (hj.map hf.continuousOn).mono ?_
  rintro z ⟨u,hu,rfl⟩
  have he : Real.exp u≤δ := by
    rcases le_total s t with h|h
    · rw [uIcc_of_le h] at hu;exact (Real.exp_le_exp.2 hu.2).trans ht
    · rw [uIcc_of_ge h] at hu;exact (Real.exp_le_exp.2 hu.2).trans hs
  change (P (k (u:ℂ)):ℂ)∈O
  rw [hK]
  exact hLow _ ⟨Real.exp_pos u,he⟩

/-- Failure of individual-side possibility gives a definite separator:
both true endpoint regions miss the line entirely and lie on opposite
physical sides, since an open neighborhood of any line point meets both. -/
theorem no_common_side {κ : Type*} (e : κ→(ℂ≃ₜℂ)) (i : κ) {A B : Set ℂ}
    (hA : IsOpen A) (hAc : IsPreconnected A) (hAn : A.Nonempty)
    (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hNo : ¬(((A∩positive e i).Nonempty∧(B∩positive e i).Nonempty)∨
      ((A∩negative e i).Nonempty∧(B∩negative e i).Nonempty))) :
    Disjoint A (line e i)∧Disjoint B (line e i)∧
      ((A⊆negative e i∧B⊆positive e i)∨(A⊆positive e i∧B⊆negative e i)) := by
  have oneSide {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) :
      (U∩positive e i).Nonempty∨(U∩negative e i).Nonempty := by
    obtain ⟨u,hu⟩ := hUn
    by_cases h : u∈line e i
    · exact Or.inl (neighborhood_both_sides e hU hu h).1
    · have hu' : u∈positive e i∪negative e i := (side_cover e i).symm ▸ h
      exact hu'.elim (fun hp=>Or.inl ⟨u,hu,hp⟩) (fun hn=>Or.inr ⟨u,hu,hn⟩)
  have hAd : Disjoint A (line e i) := by
    refine disjoint_left.2 fun u hu hlu=>?_ 
    obtain ⟨hp,hn⟩ := neighborhood_both_sides e hA hu hlu
    rcases oneSide hB hBn with h|h
    · exact hNo (Or.inl ⟨hp,h⟩)
    · exact hNo (Or.inr ⟨hn,h⟩)
  have hBd : Disjoint B (line e i) := by
    refine disjoint_left.2 fun u hu hlu=>?_ 
    obtain ⟨hp,hn⟩ := neighborhood_both_sides e hB hu hlu
    rcases oneSide hA hAn with h|h
    · exact hNo (Or.inl ⟨h,hp⟩)
    · exact hNo (Or.inr ⟨h,hn⟩)
  have hAS : A⊆positive e i∪negative e i := by rw [side_cover];exact fun z hz hl=>disjoint_left.1 hAd hz hl
  have hBS : B⊆positive e i∪negative e i := by rw [side_cover];exact fun z hz hl=>disjoint_left.1 hBd hz hl
  have hAP (h : (A∩positive e i).Nonempty) := hAc.subset_left_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hAS h
  have hAN (h : (A∩negative e i).Nonempty) := hAc.subset_right_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hAS h
  have hBP (h : (B∩positive e i).Nonempty) := hBc.subset_left_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hBS h
  have hBN (h : (B∩negative e i).Nonempty) := hBc.subset_right_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hBS h
  refine ⟨hAd,hBd,?_⟩
  rcases oneSide hA hAn with ha|ha <;> rcases oneSide hB hBn with hb|hb
  · exact False.elim (hNo (Or.inl ⟨ha,hb⟩))
  · exact Or.inr ⟨hAP ha,hBN hb⟩
  · exact Or.inl ⟨hAN ha,hBP hb⟩
  · exact False.elim (hNo (Or.inr ⟨ha,hb⟩))

end
end GeneralMultibrot.PrimitiveCollarLineLabels
