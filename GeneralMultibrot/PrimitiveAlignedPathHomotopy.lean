/-
SPDX-License-Identifier: Apache-2.0
Actual through-component path homotopy and representative replacement.
-/
module
public import GeneralMultibrot.PrimitiveAlignedPathCore

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveConnectorHomotopy GeneralMultibrot.PrimitiveRegulatedInterpolation
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveHorizontalGluing GeneralMultibrot.PrimitiveAlignedPathCore
open scoped Classical

namespace GeneralMultibrot.PrimitiveAlignedPathHomotopy
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

theorem horizontal_hom_map {D E : Set ℂ} (f : C(ℂ,ℂ)) (h : D=f ⁻¹' E)
    {b b' : C(unitInterval,ℂ)} (hHom : HorizontalHomotopic D b b') :
    HorizontalHomotopic E (f.comp b) (f.comp b') := by
  obtain ⟨H,h0,h1,hP⟩ := hHom
  refine ⟨f.comp H,fun t=>congrArg f (h0 t),fun t=>congrArg f (h1 t),?_⟩
  intro s
  refine ⟨?_,?_,?_⟩
  · change H (s,0)∈f ⁻¹' E;rw [←h];exact (hP s).1
  · change H (s,1)∈f ⁻¹' E;rw [←h];exact (hP s).2.1
  · intro t ht0 ht1 he
    change H (s,t)∈f ⁻¹' E at he
    rw [←h] at he
    exact (hP s).2.2 t ht0 ht1 he

variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ}
variable (B : Dk K φ o Y E)
local notation "Q" => hull K φ o Y
include B

/-- Interpolate within the true off-disk component, preserving both
actual endpoints and all proper path slices. -/
theorem hom_same_component {X : Set ℂ} (hX : IsX K φ o Y E X)
    (g g' : C(unitInterval,ℂ)) (hg0 : g 0∈closure X∩E) (hg1 : g 1∈closure X∩E)
    (e0 : g 0=g' 0) (e1 : g 1=g' 1)
    (hg : ∀ t : unitInterval,t≠0→t≠1→ g t∈X) (hg' : ∀ t : unitInterval,t≠0→t≠1→ g' t∈X) :
    HorizontalHomotopic E g g' := by
  obtain ⟨I,hSeg,h0,h1,_⟩ := actual_segment_interpolation B.A
  have hQ (b : C(unitInterval,ℂ)) (hb0 : b 0∈closure X) (hb1 : b 1∈closure X)
      (hb : ∀ t : unitInterval,t≠0→t≠1→ b t∈X) (t : unitInterval) : b t∈Q := by
    apply B.cl_X hX
    by_cases ht0 : t=0
    · rw [ht0];exact hb0
    by_cases ht1 : t=1
    · rw [ht1];exact hb1
    exact subset_closure (hb t ht0 ht1)
  let gQ : C(unitInterval,Q) := ⟨fun t=>⟨g t,hQ g hg0.1 hg1.1 hg t⟩,g.continuous.subtype_mk _⟩
  let gQ' : C(unitInterval,Q) := ⟨fun t=>⟨g' t,hQ g' (e0 ▸ hg0.1) (e1 ▸ hg1.1) hg' t⟩,g'.continuous.subtype_mk _⟩
  let H : C(unitInterval×unitInterval,ℂ) := ⟨fun z=>(I (z.1,(gQ z.2,gQ' z.2)):ℂ),
    continuous_subtype_val.comp (I.continuous.comp
      (continuous_fst.prodMk ((gQ.continuous.comp continuous_snd).prodMk (gQ'.continuous.comp continuous_snd))))⟩
  have hSelf (s t : unitInterval) (he : g t=g' t) : H (s,t)=g t := by
    have hEq : gQ t=gQ' t := Subtype.ext he
    have h := hSeg s (gQ t) (gQ' t)
    rw [←hEq,B.A.self (B.A.sub (gQ t).property)] at h
    change (I (s,(gQ t,gQ' t)):ℂ)=g t
    rw [←hEq]
    exact mem_singleton_iff.1 h
  refine ⟨H,fun t=>congrArg Subtype.val (h0 (gQ t) (gQ' t)),
    fun t=>congrArg Subtype.val (h1 (gQ t) (gQ' t)),?_⟩
  intro s
  refine ⟨?_,?_,?_⟩
  · change H (s,0)∈E;rw [hSelf s 0 e0];exact hg0.2
  · change H (s,1)∈E;rw [hSelf s 1 e1];exact hg1.2
  · intro t ht0 ht1 hh
    have hi := B.A.conv hX.pre (hX.sub.trans sdiff_subset) (hg t ht0 ht1)
      (hg' t ht0 ht1) (hSeg s (gQ t) (gQ' t))
    exact (hX.sub hi).2 hh

def blockContains (E X : Set ℂ) (u : Set ℂ) : Prop :=
  ∃ q∈closure X∩E,u=connectedComponentIn E q

/-- If the two genuine endpoint disk labels lie in a specified physical
block, an aligned proper representative can be taken in that exact
off-disk component. The argument uses uniqueness of the true Ed
connector, not an assumed block partition. -/
theorem aligned_rep_in_block {X : Set ℂ} (hX : IsX K φ o Y E X)
    {b : C(unitInterval,ℂ)} (hb : PhysicalAligned E Q b)
    (hb0 : blockContains E X (connectedComponentIn E (b 0)))
    (hb1 : blockContains E X (connectedComponentIn E (b 1))) :
    ∃ g : C(unitInterval,ℂ),HorizontalHomotopic E b g ∧ g 0∈closure X∩E ∧
      g 1∈closure X∩E ∧ (∀ t : unitInterval,t≠0→t≠1→ g t∈X) ∧
      connectedComponentIn E (b 0)=connectedComponentIn E (g 0) := by
  obtain ⟨g,hg,W,hW,hg0,hg1,hOff,hne⟩ := aligned_rep B hb
  obtain ⟨q,hq,hq0⟩ := hb0
  obtain ⟨r,hr,hq1⟩ := hb1
  obtain ⟨e0,e1⟩ := horizontal_hom_ends subset_rfl hg
  have hne' : q≠r := fun h=>aligned_ends_ne B hb (by rw [hq0,hq1,h])
  have hEd := B.ed hX hq.1 hr.1 hq.2 hr.2 hne'
  have hEg := B.ed hW hg0.1 hg1.1 hg0.2 hg1.2 hne
  have h0 : q=g 0 := B.bridge hEd hEg (by rw [←hq0,e0];exact mem_connectedComponentIn hg0.2)
    (by rw [←hq1,e1];exact mem_connectedComponentIn hg1.2)
  have h1 : r=g 1 := B.bridge (B.ed_symm hEd) (B.ed_symm hEg)
    (by rw [←hq1,e1];exact mem_connectedComponentIn hg1.2) (by rw [←hq0,e0];exact mem_connectedComponentIn hg0.2)
  have hWX : X=W := by
    obtain ⟨v,hv,hvq,hvr⟩ := B.mid (B.EK hq.2) (B.EK hr.2) hne'
    have hvX := B.thru hX hq.1 hr.1 hv hvq hvr
    have hvW := B.thru hW hg0.1 hg1.1 (by simpa only [h0,h1] using hv)
      (by simpa only [h0] using hvq) (by simpa only [h1] using hvr)
    exact hX.eq_of hW hvX hvW
  exact ⟨g,hg,hWX.symm ▸ hg0,hWX.symm ▸ hg1,fun t ht0 ht1=>hWX.symm ▸ hOff t ht0 ht1,e0⟩

end
end GeneralMultibrot.PrimitiveAlignedPathHomotopy
