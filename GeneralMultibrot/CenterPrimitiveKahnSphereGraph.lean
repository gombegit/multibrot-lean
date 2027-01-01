/-
SPDX-License-Identifier: Apache-2.0
Complete actual arbitrary-degree sphere graph fields of KahnTree:
aligned paths, endpoint separation, complete blocks, injective flags,
and exponential graph distance, in the source's physical sphere.
-/
module
public import GeneralMultibrot.CenterPrimitiveKahnSphereBase

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitiveLevelExterior GeneralMultibrot.CenterPrimitiveAlignedGraph
open GeneralMultibrot.CenterPrimitiveDiskCount GeneralMultibrot.CenterPrimitiveSphereIter
open GeneralMultibrot.CenterPrimitiveKahnSphereBase
open GeneralMultibrot.PrimitiveSphereHorizontal GeneralMultibrot.PrimitiveSpherePathTransfer
open GeneralMultibrot.PrimitiveAlignedPathCore GeneralMultibrot.PrimitiveAlignedPathHomotopy
open GeneralMultibrot.PrimitiveEmbeddedAlignedPath GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveKahnSphereGraph
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "Fₛ" => spherePolynomial d hd c
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Q(" m ")" => hull K M.φ 0 (preVertices d p c m)
local notation "Ed(" m ")" => Ed K M.φ 0 (preVertices d p c m) (preDiskUnion d p c m)

def sphereIterate (d : ℕ) (hd : 2≤d) (c : ℂ) (m : ℕ) : C(Sph,Sph) :=
  ⟨(spherePolynomial d hd c)^[m],(spherePolynomial d hd c).continuous.iterate m⟩
@[simp] theorem sphereIterate_coe (d : ℕ) (hd : 2≤d) (c : ℂ) (m : ℕ) (w : ℂ) :
    sphereIterate d hd c m (w:Sph)=((criticalIter d c)^[m] w:ℂ) := by
  induction m generalizing w with
  | zero=>rfl
  | succ m ih=>
    change (spherePolynomial d hd c)^[m+1] (w:Sph)=((criticalIter d c)^[m+1] w:ℂ)
    rw [iterate_succ_apply,iterate_succ_apply,spherePolynomial_coe]
    exact ih ((criticalIter d c) w)

theorem sphereIterate_plane (d : ℕ) (hd : 2≤d) (c : ℂ) (m : ℕ) (b : C(I,ℂ)) :
    (sphereIterate d hd c m).comp (inc.comp b)=inc.comp ((iterMap d c m).comp b) :=
  ContinuousMap.ext fun t=>sphereIterate_coe d hd c m (b t)

/-- Exact source alignment in the sphere: some proper representative's
genuine polynomial image lies on the real base hull. -/
def SphereAligned (m : ℕ) (a : C(I,Sph)) : Prop :=
  ∃ g : C(I,Sph),Hom D(m) a g∧
    ∀ t : I,t≠0→t≠1→sphereIterate d hd c m (g t)∈diskImage T

include hd hc M hDisj

theorem sphere_aligned_iff_plane (m : ℕ) (b : C(I,ℂ)) :
    (SphereHArc D(m) (inc.comp b) ∧ SphereAligned hd M m (inc.comp b))↔
    PhysicalAligned D(m) Q(m) b := by
  have hDC := level_disks_compact hd hc M m
  constructor
  · rintro ⟨hb,hAl⟩
    have hP : HorizontalProper D(m) b := (proper_coe_iff b).1 hb.1
    have hN : ¬HorizontalTrivial D(m) b := fun h=>hb.2.2.2.1 ((sphere_horizontal_trivial_iff hDC b).2 h)
    obtain ⟨g,hg,hI⟩ := hAl
    obtain ⟨r,hr,hHom⟩ := sphere_horizontal_hom_transfer hDC hP hg
    apply (actual_level_aligned_iff hd hc M hDisj m b).2
    refine ⟨hP,hN,r,hHom,fun t ht0 ht1=>?_⟩
    have h := hI t ht0 ht1
    rw [←hr] at h
    change sphereIterate d hd c m (r t:Sph)∈diskImage T at h
    rw [sphereIterate_coe] at h
    exact coe_mem_diskImage.1 h
  · intro h
    have B := actual_primitive_level_connector_data hd hc M hDisj m
    obtain ⟨g,hg,hInj,_,_⟩ := actual_aligned_embedded B h
    have hHArc : SphereHArc D(m) (inc.comp b) := by
      refine ⟨(proper_coe_iff b).2 h.1,coe_mem_diskImage.2 h.1.1,coe_mem_diskImage.2 h.1.2.1,
        fun hT=>h.2.1 ((sphere_horizontal_trivial_iff hDC b).1 hT),inc.comp g,
        (sphere_horizontal_hom_iff hDC b g).2 hg,OnePoint.coe_injective.comp hInj⟩
    obtain ⟨_,_,r,hr,hR⟩ := (actual_level_aligned_iff hd hc M hDisj m b).1 h
    refine ⟨hHArc,inc.comp r,(sphere_horizontal_hom_iff hDC b r).2 hr,fun t ht0 ht1=>?_⟩
    change sphereIterate d hd c m (r t:Sph)∈diskImage T
    rw [sphereIterate_coe]
    exact coe_mem_diskImage.2 (hR t ht0 ht1)

theorem sphere_actual_aligned_rep (m : ℕ) {a : C(I,Sph)}
    (ha : SphereHArc D(m) a) (hAl : SphereAligned hd M m a) :
    ∃ b : C(I,ℂ),inc.comp b=a∧PhysicalAligned D(m) Q(m) b := by
  obtain ⟨b,he,hP⟩ := proper_sphere_to_plane ha.1 ha.2.1 ha.2.2.1
  exact ⟨b,he,(sphere_aligned_iff_plane hd hc M hDisj m b).1 ⟨he.symm ▸ ha,he.symm ▸ hAl⟩⟩

/-- Actual source graph on sphere disk labels, with isolated vertices
for all other sets. -/
def sphereGraph (m : ℕ) : SimpleGraph (Set Sph) where
  Adj u v := ∃ x y,Ed(m) x y∧u=diskImage (connectedComponentIn D(m) x)∧v=diskImage (connectedComponentIn D(m) y)
  symm := ⟨by rintro u v ⟨x,y,h,rfl,rfl⟩;exact ⟨y,x,(actual_primitive_level_connector_data hd hc M hDisj m).ed_symm h,rfl,rfl⟩⟩
  loopless := ⟨by rintro u ⟨x,y,h,hu,hv⟩;exact (actual_primitive_level_connector_data hd hc M hDisj m).ends' h (disk_image_injective (hu.symm.trans hv))⟩

/-- Graph edges coincide with the genuine HArc/Aligned source classes. -/
theorem sphereGraph_adj_iff (m : ℕ) (u v : Set Sph) :
    (sphereGraph hd hc M hDisj m).Adj u v↔
    ∃ a : C(I,Sph),SphereHArc D(m) a∧SphereAligned hd M m a∧
      u=connectedComponentIn (diskImage D(m)) (a 0)∧
      v=connectedComponentIn (diskImage D(m)) (a 1) := by
  have B := actual_primitive_level_connector_data hd hc M hDisj m
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    obtain ⟨b,h0,h1,hb⟩ := ed_aligned_arc B h
    obtain ⟨hA,hAl⟩ := (sphere_aligned_iff_plane hd hc M hDisj m b).2 hb
    refine ⟨inc.comp b,hA,hAl,?_,?_⟩
    · change _=connectedComponentIn (diskImage D(m)) (b 0:Sph)
      rw [h0,component_diskImage h.xE]
    · change _=connectedComponentIn (diskImage D(m)) (b 1:Sph)
      rw [h1,component_diskImage h.yE]
  · rintro ⟨a,hA,hAl,rfl,rfl⟩
    obtain ⟨b,he,hb⟩ := sphere_actual_aligned_rep hd hc M hDisj m hA hAl
    obtain ⟨x,y,h,hx,hy⟩ := (aligned_edge_iff B (connectedComponentIn D(m) (b 0)) (connectedComponentIn D(m) (b 1))).1 ⟨b,hb,rfl,rfl⟩
    refine ⟨x,y,h,?_,?_⟩
    · rw [←he]
      change connectedComponentIn (diskImage D(m)) (b 0:Sph)=_
      rw [component_diskImage hb.1.1,hx]
    · rw [←he]
      change connectedComponentIn (diskImage D(m)) (b 1:Sph)=_
      rw [component_diskImage hb.1.2.1,hy]

/-- Sphere KahnTree.ends_ne for actual aligned arcs at all levels. -/
theorem actual_sphere_ends_ne (m : ℕ) {a : C(I,Sph)} (ha : SphereHArc D(m) a)
    (hAl : SphereAligned hd M m a) :
    connectedComponentIn (diskImage D(m)) (a 0)≠
    connectedComponentIn (diskImage D(m)) (a 1) := by
  obtain ⟨b,he,hb⟩ := sphere_actual_aligned_rep hd hc M hDisj m ha hAl
  rw [←he]
  change connectedComponentIn (diskImage D(m)) (b 0:Sph)≠connectedComponentIn (diskImage D(m)) (b 1:Sph)
  rw [component_diskImage hb.1.1,component_diskImage hb.1.2.1]
  exact fun h=>actual_level_ends_ne hd hc M hDisj m hb (disk_image_injective h)

def sphereBlocks (m : ℕ) : Blocks (sphereGraph hd hc M hDisj m) :=
  (actual_primitive_level_connector_data hd hc M hDisj m).blocks disk_image_injective (fun _ _=>Iff.rfl)

/-- Sphere KahnTree.blocks flag conclusion on the exact physical
block decomposition defined above. -/
theorem actual_sphere_flag (m : ℕ) (X : (sphereBlocks hd hc M hDisj m).B)
    {a a' : C(I,Sph)} (ha : SphereHArc D(m) a) (hal : SphereAligned hd M m a)
    (ha' : SphereHArc D(m) a') (hal' : SphereAligned hd M m a')
    (h0 : connectedComponentIn (diskImage D(m)) (a 0)=connectedComponentIn (diskImage D(m)) (a' 0))
    (hX0 : connectedComponentIn (diskImage D(m)) (a 0)∈(sphereBlocks hd hc M hDisj m).verts X)
    (hX1 : connectedComponentIn (diskImage D(m)) (a 1)∈(sphereBlocks hd hc M hDisj m).verts X)
    (hX1' : connectedComponentIn (diskImage D(m)) (a' 1)∈(sphereBlocks hd hc M hDisj m).verts X)
    (hIm : Hom D(0) ((sphereIterate d hd c m).comp a) ((sphereIterate d hd c m).comp a')) :
    Hom D(m) a a' := by
  obtain ⟨b,he,hb⟩ := sphere_actual_aligned_rep hd hc M hDisj m ha hal
  obtain ⟨b',he',hb'⟩ := sphere_actual_aligned_rep hd hc M hDisj m ha' hal'
  rw [←he,←he'] at h0 hIm ⊢
  change connectedComponentIn (diskImage D(m)) (b 0:Sph)=connectedComponentIn (diskImage D(m)) (b' 0:Sph) at h0
  rw [component_diskImage hb.1.1,component_diskImage hb'.1.1] at h0
  have hX : IsX K M.φ 0 (preVertices d p c m) D(m) X.val := X.property
  have hf (r : C(I,ℂ)) (t : I) (ht : r t∈D(m))
      (hMem : connectedComponentIn (diskImage D(m)) (r t:Sph)∈(sphereBlocks hd hc M hDisj m).verts X) :
      blockContains D(m) X.val (connectedComponentIn D(m) (r t)) := by
    obtain ⟨q,hq,hQ⟩ := hMem
    rw [component_diskImage ht] at hQ
    exact ⟨q,hq,disk_image_injective hQ⟩
  have hb0 := hf b 0 hb.1.1 (by change connectedComponentIn (diskImage D(m)) ((inc.comp b) 0)∈_;rw [he];exact hX0)
  have hb1 := hf b 1 hb.1.2.1 (by change connectedComponentIn (diskImage D(m)) ((inc.comp b) 1)∈_;rw [he];exact hX1)
  have hb1' := hf b' 1 hb'.1.2.1 (by change connectedComponentIn (diskImage D(m)) ((inc.comp b') 1)∈_;rw [he'];exact hX1')
  rw [sphereIterate_plane,sphereIterate_plane] at hIm
  exact (sphere_horizontal_hom_iff (level_disks_compact hd hc M m) b b').2
    (actual_level_flag_injective hd hc M hDisj m hX hb hb' (disk_image_injective h0)
      hb0 hb1 hb1' ((sphere_horizontal_hom_iff (level_disks_compact hd hc M 0) _ _).1 hIm))

/-- Sphere KahnTree.dist at all generations, for arbitrary actual
nontrivial aligned base sphere paths. -/
theorem actual_sphere_distance (l : ℕ) {a : C(I,Sph)} (ha : SphereHArc D(0) a)
    (hal : SphereAligned hd M 0 a) :
    2^l≤(sphereGraph hd hc M hDisj (p*l)).dist
      (connectedComponentIn (diskImage D(p*l)) (a 0))
      (connectedComponentIn (diskImage D(p*l)) (a 1)) := by
  obtain ⟨b,he,hb⟩ := sphere_actual_aligned_rep hd hc M hDisj 0 ha hal
  have B := actual_primitive_level_connector_data hd hc M hDisj 0
  obtain ⟨g,hg,X,hX,h0,h1,hOff,hne⟩ := aligned_rep B hb
  have hSub : D(0)⊆D(p*l) := by simpa using disks_mono hd hc M 0 (p*l)
  obtain ⟨e0,e1⟩ := horizontal_hom_ends hSub hg
  rw [←he]
  change 2^l≤(sphereGraph hd hc M hDisj (p*l)).dist
    (connectedComponentIn (diskImage D(p*l)) (b 0:Sph))
    (connectedComponentIn (diskImage D(p*l)) (b 1:Sph))
  rw [component_diskImage (hSub hb.1.1),component_diskImage (hSub hb.1.2.1),e0,e1]
  exact actual_primitive_graph_distance hd hc M hDisj l (B.ed hX h0.1 h1.1 h0.2 h1.2 hne)
    (j:=diskImage) disk_image_injective (fun _ _=>Iff.rfl)

end
end GeneralMultibrot.CenterPrimitiveKahnSphereGraph
