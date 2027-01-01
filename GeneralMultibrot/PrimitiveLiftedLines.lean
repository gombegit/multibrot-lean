/-
SPDX-License-Identifier: Apache-2.0
Lift all actual finitely many proper embedded cuts to a genuine universal
plane cover. Every lift is a standardizable proper line, distinct lifts
are disjoint, and the entire lifted family is locally finite. No special
shape or transverse intersections of the base cuts are assumed.
-/
module
public import GeneralMultibrot.PrimitiveLineSimultaneous
public import GeneralMultibrot.RouteSfH
public import GeneralMultibrot.PlaneUniversalCover

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.RouteSf

namespace GeneralMultibrot.PrimitiveLiftedLines
noncomputable section
set_option maxHeartbeats 5000000

variable {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (P : ℂ→X) (ℓ : ι→ℝ→X)

def LiftIndex := Σ i : ι,{z : ℂ//P z=ℓ i 0}

/-- Full actual proper-line system in the universal plane cover. Each
index is an initial lift at parameter zero of one marked base cut. -/
theorem actual_lifted_line_system (hP : IsCoveringMap P)
    (hℓ : ∀ i,IsClosedEmbedding (ℓ i))
    (hDisj : ∀ i j,i≠j→Disjoint (range (ℓ i)) (range (ℓ j))) :
    ∃ e : LiftIndex P ℓ→(ℂ≃ₜℂ),
      (∀ (a : LiftIndex P ℓ) (t : ℝ),P (e a (t:ℂ))=ℓ a.1 t) ∧
      (∀ a,e a 0=a.2.val) ∧
      (∀ a b,a≠b→Disjoint (line e a) (line e b)) ∧
      LocallyFinite (line e) ∧
      (⋃ a,line e a)=P ⁻¹' (⋃ i,range (ℓ i)) := by
  let F : ι→C(ℝ,X) := fun i=>⟨ℓ i,(hℓ i).continuous⟩
  have hExist (a : LiftIndex P ℓ) : ∃ L : C(ℝ,ℂ),L 0=a.2.val ∧ P ∘ L=F a.1 :=
    (hP.existsUnique_continuousMap_lifts (F a.1) 0 a.2.val a.2.property).exists
  choose L hL0 hLP using hExist
  have hLift (a : LiftIndex P ℓ) (t : ℝ) : P (L a t)=ℓ a.1 t := congrFun (hLP a) t
  have hLC (a : LiftIndex P ℓ) : IsClosedEmbedding (L a) := by
    have hPr : IsProperMap (L a) := isProperMap_of_comp_of_t2 (L a).continuous hP.continuous
      (by rw [hLP];exact (hℓ a.1).isProperMap)
    exact .of_continuous_injective_isClosedMap (L a).continuous
      (Injective.of_comp (f:=P) (by rw [hLP];exact (hℓ a.1).injective)) hPr.isClosedMap
  have hStand (a : LiftIndex P ℓ) : ∃ e : ℂ≃ₜℂ,∀ t : ℝ,e (t:ℂ)=L a t := by
    obtain ⟨k,hk⟩ := line_std (hLC a)
    exact ⟨k.symm,fun t=>by rw [←hk t,k.symm_apply_apply]⟩
  choose e he using hStand
  have hLine (a : LiftIndex P ℓ) : line e a=range (L a) := by
    rw [line_eq_range]
    ext z
    exact ⟨fun ⟨t,ht⟩=>⟨t,(he a t).symm ▸ ht⟩,fun ⟨t,ht⟩=>⟨t,(he a t).trans ht⟩⟩
  have hUniq {a b : LiftIndex P ℓ} {s t : ℝ} (h : L a s=L b t) : a=b := by
    have hep : ℓ a.1 s=ℓ b.1 t := by rw [←hLift,←hLift,h]
    have hi : a.1=b.1 := by
      by_contra hn
      exact disjoint_left.1 (hDisj _ _ hn) (mem_range_self s) ⟨t,hep.symm⟩
    have ht : s=t := (hℓ a.1).injective (hi.symm ▸ hep)
    subst t
    obtain ⟨M,hM,hMunique⟩ := hP.existsUnique_continuousMap_lifts (F a.1) s (L a s) (hLift a s)
    have hA : L a=M := hMunique _ ⟨rfl,hLP a⟩
    have hB : L b=M := hMunique _ ⟨h.symm,by rw [hLP,hi]⟩
    have he0 : a.2.val=b.2.val := by rw [←hL0,←hL0,hA,hB]
    cases a with
    | mk i x=>
      cases b with
      | mk j y=>
        change i=j at hi
        subst j
        have hexy : x=y := Subtype.ext he0
        subst y
        rfl
  have hEd (a b : LiftIndex P ℓ) (hne : a≠b) : Disjoint (line e a) (line e b) := by
    rw [hLine,hLine]
    exact disjoint_left.2 fun z ⟨s,hs⟩ ⟨t,ht⟩=>hne (hUniq (hs.trans ht.symm))
  have hUnion : (⋃ a,line e a)=P ⁻¹' (⋃ i,range (ℓ i)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha⟩ := mem_iUnion.1 hz
      rw [hLine] at ha
      obtain ⟨t,rfl⟩ := ha
      exact mem_iUnion.2 ⟨a.1,t,(hLift a t).symm⟩
    · intro hz
      obtain ⟨i,t,ht⟩ := mem_iUnion.1 hz
      obtain ⟨M,hM,hMu⟩ := hP.existsUnique_continuousMap_lifts (F i) t z ht.symm
      let a : LiftIndex P ℓ := ⟨i,M 0,congrFun hM.2 0⟩
      obtain ⟨N,hN,hNu⟩ := hP.existsUnique_continuousMap_lifts (F i) 0 (M 0) (congrFun hM.2 0)
      have heq : M=L a := (hNu _ ⟨rfl,hM.2⟩).trans (hNu _ ⟨hL0 a,hLP a⟩).symm
      apply mem_iUnion.2
      refine ⟨a,?_⟩
      rw [hLine]
      exact ⟨t,by rw [←heq,hM.1]⟩
  have hLF : LocallyFinite (line e) := by
    intro z
    by_cases hz : P z∈⋃ i,range (ℓ i)
    · obtain ⟨a,ha⟩ := mem_iUnion.1 (show z∈⋃ a,line e a from hUnion.symm ▸ hz)
      rw [hLine] at ha
      obtain ⟨s,hs⟩ := ha
      obtain ⟨U,hU,hzU,hUi⟩ := hP.isLocalHomeomorph.isLocallyInjective z
      have hsU : L a s∈U := hs.symm ▸ hzU
      let I := (L a) ⁻¹' U
      have hIo : IsOpen I := hU.preimage (L a).continuous
      obtain ⟨O,hO,hOI⟩ := (hℓ a.1).isEmbedding.isInducing.isOpen_iff.1 hIo
      let V := (⋃ j : {j : ι//j≠a.1},range (ℓ j))ᶜ
      have hVo : IsOpen V := (isClosed_iUnion_of_finite fun j : {j : ι//j≠a.1}=>(hℓ j.val).isClosed_range).isOpen_compl
      have hzO : P z∈O := by
        rw [←hs,hLift]
        change s∈(ℓ a.1) ⁻¹' O
        rw [hOI]
        exact hsU
      have hzV : P z∈V := by
        intro hh
        obtain ⟨j,t,ht⟩ := mem_iUnion.1 hh
        have hPa : P z=ℓ a.1 s := by rw [←hs,hLift]
        exact disjoint_left.1 (hDisj _ _ j.property) ⟨t,ht⟩ ⟨s,hPa.symm⟩
      let W := U∩P ⁻¹' (O∩V)
      have hWo : IsOpen W := hU.inter ((hO.inter hVo).preimage hP.continuous)
      refine ⟨W,hWo.mem_nhds ⟨hzU,hzO,hzV⟩,(finite_singleton a).subset ?_⟩
      rintro b ⟨x,hx,hxW⟩
      rw [hLine] at hx
      obtain ⟨t,rfl⟩ := hx
      have hi : b.1=a.1 := by
        by_contra hn
        exact hxW.2.2 (mem_iUnion.2 ⟨⟨b.1,hn⟩,t,(hLift b t).symm⟩)
      have htO : ℓ a.1 t∈O := by rw [←hi,←hLift];exact hxW.2.1
      have htU : L a t∈U := by
        change t∈I
        rw [←hOI]
        exact htO
      have heq : L b t=L a t := hUi hxW.1 htU (by rw [hLift,hLift,hi])
      exact hUniq heq
    · let W := P ⁻¹' (⋃ i,range (ℓ i))ᶜ
      have hWo : IsOpen W := (isClosed_iUnion_of_finite fun i=>(hℓ i).isClosed_range).isOpen_compl.preimage hP.continuous
      refine ⟨W,hWo.mem_nhds hz,finite_empty.subset ?_⟩
      rintro b ⟨x,hx,hxW⟩
      have hxBoth : x∈⋃ a,line e a := mem_iUnion.2 ⟨b,hx⟩
      rw [hUnion] at hxBoth
      exact False.elim (hxW hxBoth)
  exact ⟨e,fun a t=>by rw [he,hLift],fun a=>by simpa using (he a 0).trans (hL0 a),hEd,hLF,hUnion⟩

end
end GeneralMultibrot.PrimitiveLiftedLines
