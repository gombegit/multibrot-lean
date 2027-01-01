/-
SPDX-License-Identifier: Apache-2.0
Actual specialization of the pinned source's full Kahn/Sys model in
every degree. All sphere holes, iterates, blocks and graph paths are
the true marked center model. The source's alignment theorem now
follows from these actual fields, without postulating arc alignment.
-/
module
public import GeneralMultibrot.CenterPrimitiveSphereSys
public import GeneralMultibrot.CenterPrimitiveSphereLift
public import GeneralMultibrot.PrimitiveSphereOuter
public import GeneralMultibrot.PrimitiveKahnSourceAlign

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelDynamics
open GeneralMultibrot.CenterPrimitiveSphereIter GeneralMultibrot.CenterPrimitiveKahnSphereBase
open GeneralMultibrot.CenterPrimitiveKahnSphereGraph GeneralMultibrot.CenterPrimitiveSphereSys
open GeneralMultibrot.PrimitiveFiniteRegulatedHull GeneralMultibrot.CenterPrimitiveSphereLift
open GeneralMultibrot.PrimitiveSphereOuter GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.CenterPrimitiveLevelConnectors GeneralMultibrot.PrimitiveSpherePathTransfer
open GeneralMultibrot.CenterPrimitiveLevelExterior
open scoped Classical
namespace GeneralMultibrot.CenterPrimitiveKahnSource
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval
local notation "Sph" => GeneralMultibrot.PrimitiveSphereHorizontal.Sph
local notation "Disk" => GeneralMultibrot.PrimitiveSphereHorizontal.diskImage
local notation "PHom" => GeneralMultibrot.PrimitiveSphereHorizontal.Hom
local notation "PProper" => GeneralMultibrot.PrimitiveSphereHorizontal.Proper
local notation "PTriv" => GeneralMultibrot.PrimitiveSphereHorizontal.Trivial
local notation "Hole" => GeneralMultibrot.PrimitiveSphereHorizontal.holes
open GeneralMultibrot.PrimitiveSphereHorizontal (inc coe_mem_diskImage diskImage_not_infty)

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d c i)) (closure (U d c j)))
variable [NeZero p] (hp : 2≤p)
local notation "F" => criticalIter d c
local notation "FS" => spherePolynomial d hd c
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Tr₀" => Tr d c M.φ

theorem sphere_hom_iff {D : Set ℂ} {a b : C(I,Sph)} : Hom (Hole D) a b↔PHom D a b := hom_iff
theorem sphere_proper_iff {D : Set ℂ} {a : C(I,Sph)} : Proper (Hole D) a↔PProper D a := Iff.rfl
theorem sphere_trivial_iff {D : Set ℂ} {a : C(I,Sph)} : Trivial (Hole D) a↔PTriv D a := Iff.rfl

include hd hc M hDisj hp in
theorem union_center_disks :
    (⋃ j : ZMod p, Disk (closure (U d c j.val)))=Disk D(0) := by
  rw [disks_level_zero hd hc M]
  ext x
  constructor
  · rintro hx
    obtain ⟨j,⟨w,hw,rfl⟩⟩ := mem_iUnion.1 hx
    exact coe_mem_diskImage.2 (mem_iUnion.2 ⟨⟨j.val,ZMod.val_lt j⟩,hw⟩)
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.1 hw
    refine mem_iUnion.2 ⟨(j.val:ZMod p),coe_mem_diskImage.2 ?_⟩
    rwa [ZMod.val_natCast_of_lt j.isLt]

/-- The actual model with the source's cyclic ZMod p marking. -/
abbrev centerSys : Sys p where
  S := Sph
  f := FS
  D j := Disk (closure (U d c j.val))
  Out := {OnePoint.infty}
  T := Disk Tr₀
  D_closed j := ((Vcompact hd hc M j.val).image inc.continuous).isClosed
  D_disj i j hij := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.1 (hDisj i.val (ZMod.val_lt i) j.val (ZMod.val_lt j)
      (fun h=>hij (ZMod.val_injective p h))) hx ((OnePoint.coe_injective he) ▸ hy)
  Out_closed := isClosed_singleton
  D_Out i := Set.disjoint_left.2 fun x hx he=>diskImage_not_infty (he ▸ hx)
  f_D j := by
    haveI : Fact (1<p) := ⟨by omega⟩
    rintro _ ⟨z,hz,rfl⟩
    change FS (z:Sph)∈Disk (closure (U d c (j+1).val))
    rw [spherePolynomial_coe,coe_mem_diskImage,ZMod.val_add,ZMod.val_one]
    exact Vmod hc (j.val+1) ▸ Vstep hd hc M hz
  f_Out := by
    ext x
    induction x using OnePoint.rec with
    | infty=>simp
    | coe z=>simp
  iso := by
    rw [union_center_disks hd hc M hDisj hp]
    have h := actual_sphere_new_disks_closed hd hc M hDisj 0 1
    simpa [sphereIterate] using h

include hd hc M hDisj hp
local notation "S" => centerSys hd hc M hDisj hp

theorem actual_Dl (m : ℕ) : (S).Dl m=Disk D(m) := by
  change FS^[m] ⁻¹' (⋃ j : ZMod p,Disk (closure (U d c j.val)))=_
  rw [union_center_disks hd hc M hDisj hp]
  simpa [sphereIterate] using actual_sphere_disk_pullback hd hc M hDisj 0 m

theorem actual_Fl (m : ℕ) : (S).Fl m=Hole D(m) := by rw [Sys.Fl,actual_Dl];rfl

theorem actual_it (m : ℕ) : (S).it m=sphereIterate d hd c m := rfl

theorem actual_HArc (m : ℕ) (a : C(I,Sph)) : (S).HArc m a↔SphereHArc D(m) a := by
  unfold Sys.HArc
  rw [actual_Dl,actual_Fl]
  unfold SphereHArc
  simp [sphere_hom_iff,sphere_proper_iff,sphere_trivial_iff]

theorem actual_VArc (m : ℕ) (a : C(I,Sph)) : (S).VArc m a↔SphereVArc D(0) D(m) a := by
  unfold Sys.VArc
  rw [actual_Dl,actual_Fl]
  unfold SphereVArc
  simp [sphere_hom_iff,sphere_proper_iff,centerSys]

theorem actual_Aligned (m : ℕ) (a : C(I,Sph)) : (S).Aligned m a↔SphereAligned hd M m a := by
  unfold Sys.Aligned
  rw [actual_Fl,actual_it]
  unfold SphereAligned
  simp [sphere_hom_iff,centerSys]

theorem actual_comp (m : ℕ) (z : Sph) : (S).comp m z=connectedComponentIn (Disk D(m)) z := by unfold Sys.comp;rw [actual_Dl]

theorem actual_Iter (a b : C(I,Sph)) :
    SphereIter FS D(0) D(1) a b→(S).Iter a b := by
  intro h
  induction h with
  | base x h =>
    have h' : Hom ((S).Fl 0) x a := by
      rw [actual_Fl hd hc M hDisj hp 0]
      exact sphere_hom_iff.2 h
    exact @Sys.Iter.base p _ (S) a x h'
  | step x y _ hv hh ih =>
    have hh' : Hom ((S).Fl 0) ((S).f.comp y) x := by
      rw [actual_Fl hd hc M hDisj hp 0]
      change Hom (Hole D(0)) ((FS).comp y) x
      exact sphere_hom_iff.2 hh
    exact @Sys.Iter.step p _ (S) a x y ih ((actual_VArc hd hc M hDisj hp 1 y).2 hv) hh'
  | hom x y _ hh ih =>
    have hh' : Hom ((S).Fl 0) y x := by
      rw [actual_Fl hd hc M hDisj hp 0]
      exact sphere_hom_iff.2 hh
    exact @Sys.Iter.hom p _ (S) a x y ih hh'


theorem actual_rev_HArc (m : ℕ) {a : C(I,Sph)} (ha : (S).HArc m a) : (S).HArc m (revp a) := ha.revp

theorem actual_rev_aligned (m : ℕ) {a : C(I,Sph)} (ha : (S).Aligned m a) : (S).Aligned m (revp a) := ha.revp

theorem actual_H (m : ℕ) : (S).H m=sphereGraph hd hc M hDisj m := by
  ext u v
  rw [sphereGraph_adj_iff]
  constructor
  · rintro ⟨hne,a,ha,hal,he⟩
    rcases Sym2.eq_iff.1 he with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact ⟨a,(actual_HArc hd hc M hDisj hp m a).1 ha,(actual_Aligned hd hc M hDisj hp m a).1 hal,
        h0.trans (actual_comp hd hc M hDisj hp m _),h1.trans (actual_comp hd hc M hDisj hp m _)⟩
    · refine ⟨revp a,(actual_HArc hd hc M hDisj hp m _).1 (actual_rev_HArc hd hc M hDisj hp m ha),
        (actual_Aligned hd hc M hDisj hp m _).1 (actual_rev_aligned hd hc M hDisj hp m hal),?_,?_⟩
      · simpa using h0.trans (actual_comp hd hc M hDisj hp m (a 1))
      · simpa using h1.trans (actual_comp hd hc M hDisj hp m (a 0))
  · rintro ⟨a,ha,hal,rfl,rfl⟩
    refine ⟨actual_sphere_ends_ne hd hc M hDisj m ha hal,a,(actual_HArc hd hc M hDisj hp m a).2 ha,
      (actual_Aligned hd hc M hDisj hp m a).2 hal,?_⟩
    rw [actual_comp,actual_comp]

theorem center_criticalValue_disk (m : ℕ) : c∈D(m) := by
  have hSub : D(0)⊆D(m) := by simpa using disks_mono hd hc M 0 m
  apply hSub
  rw [disks_level_zero hd hc M]
  have hz := zV hd hc 1
  exact mem_iUnion.2 ⟨⟨1,by omega⟩,by simpa [Z,criticalIter,zero_pow (show d≠0 by omega)] using hz⟩

theorem center_base_has_interior : (interior D(0)).Nonempty := by
  rw [disks_level_zero hd hc M]
  refine ⟨0,mem_interior.2 ⟨U d c 0,?_,?_,?_⟩⟩
  · exact subset_closure.trans (phaseDiskInUnion hd hc M ⟨0,by omega⟩)
  · exact isOpen_interior.connectedComponentIn
  · exact mem_connectedComponentIn (zInt hd hc 0)

/-- Source graph block labels are the same physical closure components,
not an unrelated partition transported by choice. -/
def sourceBlocks (m : ℕ) : Blocks.{0,0} ((S).H m) :=
  (actual_primitive_level_connector_data hd hc M hDisj m).blocks disk_image_injective
    (fun u v=>by rw [actual_H hd hc M hDisj hp m];rfl)

/-- Full source Kahn certificate for all actual globally primitive centers
of any degree. This now instantiates Lemmas 4.3 and 4.4. -/
def actual_source_kahn : Kahn S where
  lift_hom l a b ha hh := by
    rw [actual_Fl] at ha hh ⊢
    have hEq : D(l+1)=F ⁻¹' D(l) := by ext z;exact iterate_disks_mem hd hc M l 1
    have ha' := hEq ▸ (sphere_proper_iff.1 ha)
    obtain ⟨a',hA,hE⟩ := actual_sphere_hom_lift hd c D(l) (center_criticalValue_disk hd hc M hDisj hp l)
      a b ha' (sphere_hom_iff.1 hh)
    exact ⟨a',sphere_hom_iff.2 (hEq.symm ▸ hA),hE⟩
  outer L hL hDis := by
    have hh : ∀ a∈L,EmbeddedHoriz D(0) a := by
      intro a ha
      have h:=hL a ha
      rw [actual_Fl,actual_Dl] at h
      exact ⟨sphere_proper_iff.1 h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    obtain ⟨v,hv,_,hd'⟩ := actual_outer_access D(0) (level_disks_compact hd hc M 0)
      (center_base_has_interior hd hc M hDisj hp) L hh hDis
    exact ⟨v,(actual_VArc hd hc M hDisj hp 0 v).2 hv,hd'⟩
  vert a g ha hg hOff := by
    apply actual_Iter hd hc M hDisj hp a g
    have hh := (actual_kahn_tree hd hc M hDisj hp).vert
    exact hh a g ((actual_VArc hd hc M hDisj hp 0 a).1 ha) ((actual_VArc hd hc M hDisj hp 0 g).1 hg) hOff
  last a ha hAvoid := by
    apply (actual_Aligned hd hc M hDisj hp 0 a).2
    apply (actual_kahn_tree hd hc M hDisj hp).last a ((actual_HArc hd hc M hDisj hp 0 a).1 ha)
    intro g hg hOff
    obtain ⟨a',g',ha',hg',hD⟩ := hAvoid g ((actual_VArc hd hc M hDisj hp 0 g).2 hg) hOff
    rw [actual_Fl] at ha' hg'
    exact ⟨a',g',sphere_hom_iff.1 ha',sphere_hom_iff.1 hg',hD⟩
  ends_ne m a ha hAl := by
    rw [actual_comp,actual_comp]
    exact actual_sphere_ends_ne hd hc M hDisj m ((actual_HArc hd hc M hDisj hp m a).1 ha)
      ((actual_Aligned hd hc M hDisj hp m a).1 hAl)
  blocks m := sourceBlocks hd hc M hDisj hp m
  flag_inj := by
    intro m X a a' ha hal ha' hal' h0 hX0 hX1 hX1' hh
    simp only [actual_comp] at h0 hX0 hX1 hX1'
    rw [actual_Fl,actual_it] at hh
    rw [actual_Fl]
    apply sphere_hom_iff.2
    exact actual_sphere_flag hd hc M hDisj m X ((actual_HArc hd hc M hDisj hp m a).1 ha)
      ((actual_Aligned hd hc M hDisj hp m a).1 hal) ((actual_HArc hd hc M hDisj hp m a').1 ha')
      ((actual_Aligned hd hc M hDisj hp m a').1 hal') h0 hX0 hX1 hX1' (sphere_hom_iff.1 hh)
  dist l hl a ha hAl := by
    rw [actual_H,actual_comp,actual_comp]
    exact actual_sphere_distance hd hc M hDisj l ((actual_HArc hd hc M hDisj hp 0 a).1 ha)
      ((actual_Aligned hd hc M hDisj hp 0 a).1 hAl)

end
end GeneralMultibrot.CenterPrimitiveKahnSource
