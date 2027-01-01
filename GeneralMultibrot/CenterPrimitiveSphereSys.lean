/-
SPDX-License-Identifier: Apache-2.0
Actual all-degree specialization of the five KahnTree fields from
Kurik's pinned source MLC/AlignModel.lean. All geometric data of
this record are real polynomial sphere paths and true Fatou disks.
-/
module
public import GeneralMultibrot.CenterPrimitiveKahnSphereGraph

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitiveLevelExterior GeneralMultibrot.CenterPrimitivePreimageDisjoint
open GeneralMultibrot.CenterPrimitiveSphereIter GeneralMultibrot.CenterPrimitiveKahnSphereBase
open GeneralMultibrot.CenterPrimitiveKahnSphereGraph GeneralMultibrot.PrimitiveSphereHorizontal
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveSphereSys
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D(" m ")" => preDiskUnion d p c m
local notation "SComp(" m "," x ")" => connectedComponentIn (diskImage (preDiskUnion d p c m)) x
include hd hc M hDisj

/-- Components at older levels remain exact, unchanged actual closed
Fatou disks; the newly appearing union is compact. Source Sys.iso. -/
theorem actual_new_disks_compact (m n : ℕ) : IsCompact (D(m+n)\D(m)) := by
  let W := prePhases d p c (m+n)\prePhases d p c m
  have hW : W.Finite := (prePhases_finite hd hc M (m+n)).subset sdiff_subset
  have hEq : D(m+n)\D(m)=⋃ V∈W,closure V := by
    ext x;constructor
    · rintro ⟨h,h'⟩
      obtain ⟨V,hV,hx⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨V,⟨hV,fun hVo=>h' (mem_iUnion₂.2 ⟨V,hVo,hx⟩)⟩,hx⟩
    · intro h
      obtain ⟨V,hV,hx⟩ := mem_iUnion₂.1 h
      refine ⟨mem_iUnion₂.2 ⟨V,hV.1,hx⟩,fun hOld=>?_⟩
      obtain ⟨U,hU,hxU⟩ := mem_iUnion₂.1 hOld
      have hne : V≠U := fun he=>hV.2 (he.symm ▸ hU)
      exact Set.disjoint_left.mp (prephase_closures_pairwise hd hc M hDisj (m+n) hV.1
        (prephases_mono hd hc M m n hU) hne) hx hxU
  rw [hEq]
  exact hW.isCompact_biUnion fun V hV=>M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV.1.1)

theorem actual_sphere_disk_pullback (m n : ℕ) :
    (sphereIterate d hd c n) ⁻¹' diskImage D(m)=diskImage D(m+n) := by
  ext x
  induction x using OnePoint.rec with
  | infty=>
    have h : sphereIterate d hd c n OnePoint.infty=OnePoint.infty := by
      induction n with
      | zero=>rfl
      | succ n ih=>
        change (spherePolynomial d hd c)^[n+1] OnePoint.infty=OnePoint.infty
        rw [iterate_succ_apply,spherePolynomial_infty]
        exact ih
    rw [mem_preimage,h]
    exact iff_of_false diskImage_not_infty diskImage_not_infty
  | coe z=>
    rw [mem_preimage,sphereIterate_coe,coe_mem_diskImage,coe_mem_diskImage]
    exact (iterate_disks_mem hd hc M m n).symm

theorem actual_sphere_new_disks_closed (m n : ℕ) :
    IsClosed (((sphereIterate d hd c n) ⁻¹' diskImage D(m))\diskImage D(m)) := by
  rw [actual_sphere_disk_pullback hd hc M hDisj]
  have he : diskImage (D(m+n)\D(m))=diskImage D(m+n)\diskImage D(m) := by
    ext z
    induction z using OnePoint.rec with
    | infty=>exact iff_of_false diskImage_not_infty fun h=>diskImage_not_infty h.1
    | coe w=>simp only [Set.mem_sdiff,coe_mem_diskImage]
  rw [←he]
  exact ((actual_new_disks_compact hd hc M hDisj m n).image inc.continuous).isClosed

/-- The complete specialized five-field KahnTree certificate, not a
postulated width lemma. All parameter indices and all actual sphere
path spaces are explicit. -/
structure ActualKahnTree : Prop where
  vert : ∀ a g : C(I,Sph),SphereVArc D(0) D(0) a→SphereVArc D(0) D(0) g→
    (∀ t : I,t≠0→t≠1→ g t∉diskImage T)→
    SphereIter (spherePolynomial d hd c) D(0) D(1) a g
  last : ∀ a : C(I,Sph),SphereHArc D(0) a→
    (∀ g : C(I,Sph),SphereVArc D(0) D(0) g→
      (∀ t : I,t≠0→t≠1→ g t∉diskImage T)→SphereDj D(0) a g)→
    SphereAligned hd M 0 a
  ends_ne : ∀ m (a : C(I,Sph)),SphereHArc D(m) a→SphereAligned hd M m a→
    SComp(m,a 0)≠SComp(m,a 1)
  blocks : ∃ B : ∀ m,Blocks.{0,0} (sphereGraph hd hc M hDisj m),∀ m (X : (B m).B) (a a' : C(I,Sph)),
    SphereHArc D(m) a→SphereAligned hd M m a→SphereHArc D(m) a'→SphereAligned hd M m a'→
    SComp(m,a 0)=SComp(m,a' 0)→SComp(m,a 0)∈(B m).verts X→
    SComp(m,a 1)∈(B m).verts X→SComp(m,a' 1)∈(B m).verts X→
    Hom D(0) ((sphereIterate d hd c m).comp a) ((sphereIterate d hd c m).comp a')→Hom D(m) a a'
  dist : ∀ l,1≤l→∀ a : C(I,Sph),SphereHArc D(0) a→SphereAligned hd M 0 a→
    2^l≤(sphereGraph hd hc M hDisj (p*l)).dist (SComp(p*l,a 0)) (SComp(p*l,a 1))

/-- Actual all-degree KahnTree in the physical primitive sphere model:
all five fields discharged. This is a geometric input to the width
theorem, not itself parameter-copy shrinkage or MLC. -/
theorem actual_kahn_tree (hp : 2≤p) : ActualKahnTree hd hc M hDisj := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a g ha hg hoff
    rw [disks_level_zero hd hc M] at ha hg ⊢
    exact actual_kahn_vert hd hc M hDisj hp a g ha hg hoff
  · intro a ha hAvoid
    rw [disks_level_zero hd hc M] at ha hAvoid
    obtain ⟨r,hr,hR⟩ := actual_kahn_last hd hc M hDisj hp a ha hAvoid
    refine ⟨r,?_,?_⟩
    · rwa [disks_level_zero hd hc M]
    · intro t ht0 ht1
      exact hR t ht0 ht1
  · exact fun m a ha hAl=>actual_sphere_ends_ne hd hc M hDisj m ha hAl
  · exact ⟨sphereBlocks hd hc M hDisj,fun m X a a' ha hAl ha' hAl' h0 hX0 hX1 hX1' hIm=>
      actual_sphere_flag hd hc M hDisj m X ha hAl ha' hAl' h0 hX0 hX1 hX1' hIm⟩
  · exact fun l _ a ha hAl=>actual_sphere_distance hd hc M hDisj l ha hAl

end
end GeneralMultibrot.CenterPrimitiveSphereSys
