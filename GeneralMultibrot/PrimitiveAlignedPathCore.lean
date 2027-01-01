/-
SPDX-License-Identifier: Apache-2.0
Physical proper horizontal path homotopy and complete-block
identification, for actual finite regulated hulls.
-/
module
public import GeneralMultibrot.PrimitiveConnectorHomotopy
public import GeneralMultibrot.PrimitiveHorizontalGluing
public import GeneralMultibrot.PrimitiveFiniteBlocks

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveConnectorHomotopy GeneralMultibrot.PrimitiveRegulatedInterpolation
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveHorizontalGluing GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PrimitiveAlignedPathCore
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- Actual collapse of a proper horizontal arc into the disk set, with
all earlier slices proper. Both endpoints are allowed to slide. -/
def HorizontalTrivial (D : Set ℂ) (b : C(unitInterval,ℂ)) : Prop :=
  ∃ H : C(unitInterval×unitInterval,ℂ),(∀ t,H (0,t)=b t)∧
    (∀ s,s≠1→HorizontalProper D (fun t=>H (s,t)))∧∀ t,H (1,t)∈D

/-- A path's endpoints in a common physical set are in the same
connected component when the whole path remains in that set. -/
theorem path_component_eq {D : Set ℂ} (b : C(unitInterval,ℂ)) (h : ∀ t,b t∈D) :
    connectedComponentIn D (b 0)=connectedComponentIn D (b 1) := by
  exact connectedComponentIn_eq ((isPreconnected_range b.continuous).subset_connectedComponentIn
    (mem_range_self 0) (range_subset_iff.2 h) (mem_range_self 1))

theorem horizontal_hom_ends {D E : Set ℂ} (hDE : D⊆E)
    {b b' : C(unitInterval,ℂ)} (h : HorizontalHomotopic D b b') :
    connectedComponentIn E (b 0)=connectedComponentIn E (b' 0) ∧
    connectedComponentIn E (b 1)=connectedComponentIn E (b' 1) := by
  obtain ⟨H,h0,h1,hH⟩ := h
  have hTrack (t : unitInterval) (ht : t=0∨t=1) :
      ∀ s : unitInterval,H (s,t)∈D := by
    intro s;rcases ht with rfl|rfl
    · exact (hH s).1
    · exact (hH s).2.1
  have hEq (t : unitInterval) (ht : t=0∨t=1) :
      connectedComponentIn E (b t)=connectedComponentIn E (b' t) := by
    let g : C(unitInterval,ℂ) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hh := path_component_eq g (fun s=>hDE (hTrack t ht s))
    change connectedComponentIn E (H (0,t))=connectedComponentIn E (H (1,t)) at hh
    rwa [h0,h1] at hh
  exact ⟨hEq 0 (Or.inl rfl),hEq 1 (Or.inr rfl)⟩

theorem horizontal_trivial_ends {D : Set ℂ} {b : C(unitInterval,ℂ)}
    (h : HorizontalTrivial D b) : connectedComponentIn D (b 0)=connectedComponentIn D (b 1) := by
  obtain ⟨H,h0,hP,h1⟩ := h
  have hTrack (t : unitInterval) (ht : t=0∨t=1) :
      ∀ s : unitInterval,H (s,t)∈D := by
    intro s
    by_cases hs : s=1
    · rw [hs];exact h1 t
    · rcases ht with rfl|rfl
      · exact (hP s hs).1
      · exact (hP s hs).2.1
  have hEq (t : unitInterval) (ht : t=0∨t=1) :
      connectedComponentIn D (b t)=connectedComponentIn D (H (1,t)) := by
    let g : C(unitInterval,ℂ) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hh := path_component_eq g (hTrack t ht)
    change connectedComponentIn D (H (0,t))=connectedComponentIn D (H (1,t)) at hh
    rwa [h0] at hh
  let g : C(unitInterval,ℂ) := ⟨fun t=>H (1,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact (hEq 0 (Or.inl rfl)).trans ((path_component_eq g h1).trans (hEq 1 (Or.inr rfl)).symm)

theorem horizontal_trivial_congr {D : Set ℂ} {b b' : C(unitInterval,ℂ)}
    (h : HorizontalHomotopic D b b') (h' : HorizontalTrivial D b') : HorizontalTrivial D b := by
  obtain ⟨L,hL0,hL1,hL⟩ := h
  obtain ⟨R,hR0,hR,hR1⟩ := h'
  have hJoin (t : unitInterval) : L (1,t)=R (0,t) := (hL1 t).trans (hR0 t).symm
  let G := glueParam L R hJoin
  refine ⟨G,fun t=>(glueParam_zero L R hJoin t).trans (hL0 t),?_,fun t=>?_⟩
  · intro s hs
    rcases le_total (s:ℝ) (1/2) with hc|hc
    · have he : (fun t : unitInterval=>G (s,t))=(fun t=>L (firstHalf s,t)) := funext fun t=>glueParam_left L R hJoin hc
      rw [he];exact hL _
    · have he : (fun t : unitInterval=>G (s,t))=(fun t=>R (secondHalf s,t)) := funext fun t=>glueParam_right L R hJoin hc
      rw [he];exact hR _ (second_notone hs)
  · rw [glueParam_one];exact hR1 t

/-- The actual level-aligned arc: a proper nontrivial physical arc
with a representative lying in the physical inverse hull. -/
def PhysicalAligned (D Q : Set ℂ) (b : C(unitInterval,ℂ)) : Prop :=
  HorizontalProper D b ∧ ¬HorizontalTrivial D b ∧
    ∃ g : C(unitInterval,ℂ),HorizontalHomotopic D b g ∧ ∀ t,g t∈D∪Q

variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ}
variable (B : Dk K φ o Y E)
local notation "Q" => hull K φ o Y
local notation "⟦" x ", " y "⟧" => seg K φ x y
include B

/-- Every actual aligned nontrivial arc has a representative in one
physical connected component off the marked disk set, with distinct
physical endpoints. -/
theorem aligned_rep {b : C(unitInterval,ℂ)} (hb : PhysicalAligned E Q b) :
    ∃ g : C(unitInterval,ℂ),HorizontalHomotopic E b g ∧
      ∃ X : Set ℂ,IsX K φ o Y E X ∧ g 0∈closure X∩E ∧ g 1∈closure X∩E ∧
        (∀ t : unitInterval,t≠0→t≠1→ g t∈X)∧g 0≠g 1 := by
  obtain ⟨g,hg,hgQ⟩ := hb.2.2
  have hP : HorizontalProper E g := by
    obtain ⟨H,h0,h1,hH⟩ := hg
    exact (show (fun t=>H (1,t))=g from funext h1) ▸ hH 1
  obtain ⟨X,hX,hOff,hCl⟩ := horizontal_single_component B g hP hgQ
  refine ⟨g,hg,X,hX,⟨hCl 0,hP.1⟩,⟨hCl 1,hP.2.1⟩,
    fun t ht0 ht1=>hOff t ⟨lt_of_le_of_ne t.property.1 ht0.symm,lt_of_le_of_ne t.property.2 ht1⟩,?_⟩
  intro he
  obtain ⟨H,h0,hEnds,hProper,_,hEnd⟩ := actual_horizontal_connector B g hP hgQ
  rcases hEnd with ⟨he',hk⟩|⟨hEd,_,_⟩
  · exact hb.2.1 (horizontal_trivial_congr hg ⟨H,h0,hProper,fun t=>by rw [hk t];exact hP.1⟩)
  · exact hEd.ne he

theorem aligned_ends_ne {b : C(unitInterval,ℂ)} (hb : PhysicalAligned E Q b) :
    connectedComponentIn E (b 0)≠connectedComponentIn E (b 1) := by
  obtain ⟨g,hg,X,hX,h0,h1,hOff,hne⟩ := aligned_rep B hb
  obtain ⟨e0,e1⟩ := horizontal_hom_ends subset_rfl hg
  rw [e0,e1]
  exact B.ends' (B.ed hX h0.1 h1.1 h0.2 h1.2 hne)

/-- Direct actual representative of any physical Ed, via the real
regulated interpolation. -/
theorem ed_aligned_arc {x y : ℂ} (h : Ed K φ o Y E x y) :
    ∃ b : C(unitInterval,ℂ),b 0=x ∧ b 1=y ∧ PhysicalAligned E Q b := by
  obtain ⟨I,hSeg,h0,h1,hStrict⟩ := actual_segment_interpolation B.A
  let xQ : Q := ⟨x,h.xQ⟩
  let yQ : Q := ⟨y,h.yQ⟩
  let b : C(unitInterval,ℂ) := ⟨fun t=>(I (t,(xQ,yQ)):ℂ),
    continuous_subtype_val.comp (I.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have e0 : b 0=x := congrArg Subtype.val (h0 xQ yQ)
  have e1 : b 1=y := congrArg Subtype.val (h1 xQ yQ)
  have hxy : xQ≠yQ := fun e=>h.ne (congrArg Subtype.val e)
  have hP : HorizontalProper E b := by
    refine ⟨e0.symm ▸ h.xE,e1.symm ▸ h.yE,fun t ht0 ht1=>?_⟩
    have hs := hStrict t xQ yQ (lt_of_le_of_ne t.property.1 (fun e=>ht0 (Subtype.ext e.symm)))
      (lt_of_le_of_ne t.property.2 (fun e=>ht1 (Subtype.ext e))) hxy
    exact h.int _ (hSeg t xQ yQ) (fun e=>hs.1 (Subtype.ext e)) (fun e=>hs.2 (Subtype.ext e))
  refine ⟨b,e0,e1,hP,fun hTriv=>B.ends' h ?_,b,horizontal_refl hP,fun t=>Or.inr ((I (t,(xQ,yQ))).property)⟩
  have hEq := horizontal_trivial_ends hTriv
  rwa [e0,e1] at hEq

/-- Real Ed graph matches precisely the endpoints of genuine nontrivial
aligned proper arcs on the physical disk set. -/
theorem aligned_edge_iff (u v : Set ℂ) :
    (∃ b : C(unitInterval,ℂ),PhysicalAligned E Q b ∧
      u=connectedComponentIn E (b 0)∧v=connectedComponentIn E (b 1))↔
    (∃ x y,Ed K φ o Y E x y∧u=connectedComponentIn E x∧v=connectedComponentIn E y) := by
  constructor
  · rintro ⟨b,hb,hu,hv⟩
    obtain ⟨g,hg,X,hX,h0,h1,hOff,hne⟩ := aligned_rep B hb
    obtain ⟨e0,e1⟩ := horizontal_hom_ends subset_rfl hg
    exact ⟨g 0,g 1,B.ed hX h0.1 h1.1 h0.2 h1.2 hne,hu.trans e0,hv.trans e1⟩
  · rintro ⟨x,y,h,hu,hv⟩
    obtain ⟨b,e0,e1,hb⟩ := ed_aligned_arc B h
    exact ⟨b,hb,by rwa [e0],by rwa [e1]⟩

end
end GeneralMultibrot.PrimitiveAlignedPathCore
