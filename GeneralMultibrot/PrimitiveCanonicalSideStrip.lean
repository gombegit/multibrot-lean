/-
SPDX-License-Identifier: Apache-2.0
Actual narrow exterior slab about a canonical ray lift. Its two open
angular sides are genuinely the two different plane sides of that proper
line and avoid every other lifted cut; the entire slab is in the actual
component of the complement of all other cuts containing the stem.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalStripLift

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveCanonicalStripLift GeneralMultibrot.PrimitiveCanonicalLiftedCuts
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.PrimitiveFreeSideAccess GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveFiniteCutSystem

namespace GeneralMultibrot.PrimitiveCanonicalSideStrip
noncomputable section
set_option maxHeartbeats 5000000

def extendLift (χ : C(Strip,ℂ)) (q : ℝ×ℝ) : ℂ := if h:q∈Strip then χ ⟨q,h⟩ else 0

theorem extendLift_eq (χ : C(Strip,ℂ)) {q : ℝ×ℝ} (hq : q∈Strip) : extendLift χ q=χ ⟨q,hq⟩ := dif_pos hq

theorem extendLift_cont (χ : C(Strip,ℂ)) : ContinuousOn (extendLift χ) Strip := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact χ.continuous.congr fun q=>(extendLift_eq χ q.property).symm

theorem extendLift_open_image (χ : C(Strip,ℂ)) (hχ : IsOpenMap χ) {B : Set (ℝ×ℝ)}
    (hB : IsOpen B) (hBS : B⊆Strip) : IsOpen (extendLift χ '' B) := by
  have hEq : extendLift χ '' B=χ '' (Subtype.val ⁻¹' B) := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hBS hq⟩,hq,(extendLift_eq χ (hBS hq)).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.val,hq,extendLift_eq χ q.property⟩
  rw [hEq]
  exact hχ _ (hB.preimage continuous_subtype_val)

def around (θ η : ℝ) : Set (ℝ×ℝ) := Ioi 0 ×ˢ Ioo (θ-η) (θ+η)
def leftAngles (θ η : ℝ) : Set (ℝ×ℝ) := Ioi 0 ×ˢ Ioo (θ-η) θ
def rightAngles (θ η : ℝ) : Set (ℝ×ℝ) := Ioi 0 ×ˢ Ioo θ (θ+η)

theorem around_strip (θ η : ℝ) : around θ η⊆Strip := fun q hq=>hq.1

theorem left_strip (θ η : ℝ) : leftAngles θ η⊆Strip := fun q hq=>hq.1

theorem right_strip (θ η : ℝ) : rightAngles θ η⊆Strip := fun q hq=>hq.1

theorem left_around {θ η : ℝ} (hη : 0<η) : leftAngles θ η⊆around θ η :=
  fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans (by linarith)⟩

theorem right_around {θ η : ℝ} (hη : 0<η) : rightAngles θ η⊆around θ η :=
  fun q hq=>⟨hq.1,(show θ-η<θ by linarith).trans hq.2.1,hq.2.2⟩

variable {T D : Set ℂ} (X : ActualHullExterior T) (hDT : D⊆T)
    (P : ℂ→↥(Dᶜ)) (e : LiftIndex P (baseCut X hDT)→(ℂ≃ₜℂ))

def rayAngle (a : LiftIndex P (baseCut X hDT)) : ℝ := a.1.val

/-- Complete narrow strip side classification, with exact physical lifted
line family. The two open angular half-slabs land in opposite actual
physical sides of the proper line. -/
theorem actual_strip_side_classification (hFin : (canonicalAngles X.Ψ D).Finite)
    (hDisj : ∀ a b,a≠b→Disjoint (line e a) (line e b))
    (hUnion : (⋃ a,line e a)=(fun z=>(P z:ℂ)) ⁻¹' (⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val))
    (a : LiftIndex P (baseCut X hDT)) (χ : C(Strip,ℂ)) (hχOpen : IsOpenMap χ)
    (hχP : ∀ q,P (χ q)=projStrip X hDT q)
    (hStem : ∀ t : ℝ,χ (stem a.1.val t)=e a (t:ℂ)) :
    ∃ η>0,η<1∧
      (extendLift χ '' around a.1.val η⊆connectedComponentIn (Clear e {a}) (e a 0))∧
      (extendLift χ '' leftAngles a.1.val η⊆Free e)∧(extendLift χ '' rightAngles a.1.val η⊆Free e)∧
      (((extendLift χ '' leftAngles a.1.val η⊆positive e a)∧(extendLift χ '' rightAngles a.1.val η⊆negative e a))∨
       ((extendLift χ '' leftAngles a.1.val η⊆negative e a)∧(extendLift χ '' rightAngles a.1.val η⊆positive e a))) := by
  obtain ⟨η,hη,hη1,hGap⟩ := actual_canonical_angle_gap X hFin a.1
  let θ := a.1.val
  let B := around θ η
  let L := extendLift χ '' leftAngles θ η
  let R := extendLift χ '' rightAngles θ η
  let Q := extendLift χ '' B
  have hLQ : L⊆Q := image_mono (left_around hη)
  have hRQ : R⊆Q := image_mono (right_around hη)
  have hLconv : Convex ℝ (leftAngles θ η) := (convex_Ioi _).prod (convex_Ioo _ _)
  have hRconv : Convex ℝ (rightAngles θ η) := (convex_Ioi _).prod (convex_Ioo _ _)
  have hBconv : Convex ℝ B := (convex_Ioi _).prod (convex_Ioo _ _)
  have hLc : IsPreconnected L := hLconv.isPreconnected.image _ ((extendLift_cont χ).mono (left_strip _ _))
  have hRc : IsPreconnected R := hRconv.isPreconnected.image _ ((extendLift_cont χ).mono (right_strip _ _))
  have hQc : IsPreconnected Q := hBconv.isPreconnected.image _ ((extendLift_cont χ).mono (around_strip _ _))
  have hQo : IsOpen Q := extendLift_open_image χ hχOpen (isOpen_Ioi.prod isOpen_Ioo) (around_strip _ _)
  have hActual (q : ℝ×ℝ) (hq : q∈Strip) : (P (extendLift χ q):ℂ)=X.Ψ q := by
    rw [extendLift_eq χ hq]
    exact congrArg Subtype.val (hχP ⟨q,hq⟩)
  have hCenter (q : ℝ×ℝ) (hq : q∈Strip) (hy : q.2=θ) : extendLift χ q∈line e a := by
    have hqeq : (⟨q,hq⟩:Strip)=stem θ (Real.log q.1) := by
      apply Subtype.ext
      exact Prod.ext (Real.exp_log hq).symm hy
    rw [extendLift_eq χ hq,hqeq,hStem]
    simp [line]
  have hOther (q : ℝ×ℝ) (hq : q∈B) (hn : q.2≠θ) : extendLift χ q∈Free e := by
    have hqS := around_strip θ η hq
    have hAngle : |q.2-θ|<η := abs_lt.2 ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
    intro h
    change extendLift χ q∈⋃ a,line e a at h
    rw [hUnion] at h
    have h' : X.Ψ q∈⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val := by
      change (P (extendLift χ q):ℂ)∈⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val at h
      rwa [hActual q hqS] at h
    exact strip_gap_avoids_cut X hGap (q:=⟨q,hqS⟩) hAngle hn h'
  have hLF : L⊆Free e := by
    rintro z ⟨q,hq,rfl⟩
    exact hOther q (left_around hη hq) (ne_of_lt hq.2.2)
  have hRF : R⊆Free e := by
    rintro z ⟨q,hq,rfl⟩
    exact hOther q (right_around hη hq) (ne_of_gt hq.2.1)
  have hQClear : Q⊆Clear e {a} := by
    rintro z ⟨q,hq,rfl⟩
    by_cases h : q.2=θ
    · have hz : extendLift χ q∈line e a := hCenter q (around_strip θ η hq) h
      apply (mem_clear e).2
      intro i hi
      by_cases he : i=a
      · simp [he]
      · exact False.elim (disjoint_left.1 (hDisj i a he) hi hz)
    · have hf := hOther q hq h
      apply (mem_clear e).2
      intro i hi
      exact False.elim (hf (mem_iUnion.2 ⟨i,hi⟩))
  have hq0 : (1,θ)∈B := ⟨one_pos,by constructor <;> linarith⟩
  have he0 : e a 0∈Q := by
    refine ⟨(1,θ),hq0,?_⟩
    have heq : (⟨(1,θ),around_strip θ η hq0⟩:Strip)=stem θ 0 := by apply Subtype.ext;norm_num [stem]
    rw [extendLift_eq χ (around_strip θ η hq0),heq,hStem]
    norm_num
  have hQsub := hQc.subset_connectedComponentIn he0 hQClear
  have hEline : e a 0∈line e a := by simp [line]
  obtain ⟨⟨p,hp,hpp⟩,⟨n,hn,hnn⟩⟩ := neighborhood_both_sides e hQo he0 hEline
  have classify {z : ℂ} (hz : z∈Q) (hSide : z∉line e a) : z∈L∨z∈R := by
    obtain ⟨q,hq,rfl⟩ := hz
    rcases lt_trichotomy q.2 θ with h|h|h
    · exact Or.inl ⟨q,⟨hq.1,hq.2.1,h⟩,rfl⟩
    · exact False.elim (hSide (hCenter q (around_strip θ η hq) h))
    · exact Or.inr ⟨q,⟨hq.1,h,hq.2.2⟩,rfl⟩
  have hpLR := classify hp (ne_of_gt hpp)
  have hnLR := classify hn (ne_of_lt hnn)
  have sideSubset {S : Set ℂ} (hSc : IsPreconnected S) (hSF : S⊆Free e) :
      ((S∩positive e a).Nonempty→S⊆positive e a)∧((S∩negative e a).Nonempty→S⊆negative e a) := by
    have hSub : S⊆positive e a∪negative e a := fun z hz=>by
      rw [side_cover];exact fun h=>hSF hz (mem_iUnion.2 ⟨a,h⟩)
    exact ⟨fun h=>hSc.subset_left_of_subset_union (positive_open e a) (negative_open e a) (side_disjoint e a) hSub h,
      fun h=>hSc.subset_right_of_subset_union (positive_open e a) (negative_open e a) (side_disjoint e a) hSub h⟩
  obtain ⟨hLP,hLN⟩ := sideSubset hLc hLF
  obtain ⟨hRP,hRN⟩ := sideSubset hRc hRF
  refine ⟨η,hη,hη1,hQsub,hLF,hRF,?_⟩
  rcases hpLR with hpL|hpR
  · have hLPos := hLP ⟨p,hpL,hpp⟩
    have hnR : n∈R := hnLR.resolve_left (fun h=>disjoint_left.1 (side_disjoint e a) (hLPos h) hnn)
    exact Or.inl ⟨hLPos,hRN ⟨n,hnR,hnn⟩⟩
  · have hRPos := hRP ⟨p,hpR,hpp⟩
    have hnL : n∈L := hnLR.resolve_right (fun h=>disjoint_left.1 (side_disjoint e a) (hRPos h) hnn)
    exact Or.inr ⟨hLN ⟨n,hnL,hnn⟩,hRPos⟩

end
end GeneralMultibrot.PrimitiveCanonicalSideStrip
