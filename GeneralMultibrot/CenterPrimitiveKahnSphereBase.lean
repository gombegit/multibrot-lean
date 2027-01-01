/-
SPDX-License-Identifier: Apache-2.0
Actual sphere versions of KahnTree.vert and KahnTree.last, with the
source's genuine HArc/VArc/Hom/Dj/Trivial conditions.
-/
module
public import GeneralMultibrot.CenterPrimitiveSphereIter
public import GeneralMultibrot.PrimitiveSpherePathTransfer
public import GeneralMultibrot.CenterPrimitiveHorizontalAlternative

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveLevelHull
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveLevelExterior
open GeneralMultibrot.CenterPrimitiveSphereIter GeneralMultibrot.CenterPrimitiveLevelVertical
open GeneralMultibrot.CenterPrimitiveHullExterior GeneralMultibrot.CenterPrimitiveHorizontalAlternative
open GeneralMultibrot.CenterPrimitiveFiniteCuts GeneralMultibrot.PrimitiveSphereHorizontal
open GeneralMultibrot.CenterPrimitiveBranch GeneralMultibrot.PrimitiveFiniteCutSystem
open GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.PrimitiveSphereVertical GeneralMultibrot.PrimitiveSphereVerticalReverse
open GeneralMultibrot.PrimitiveSpherePathTransfer GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveAccessExhaustion GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveAlignedPathCore GeneralMultibrot.PrimitiveHorizontalGluing
open GeneralMultibrot.PrimitiveFiniteRegulatedHull GeneralMultibrot.PrimitiveRegulatedCore
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveKahnSphereBase
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval
local notation "sphereRay" => GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere

def SphereHArc (D : Set ℂ) (a : C(I,Sph)) : Prop :=
  Proper D a∧a 0∈diskImage D∧a 1∈diskImage D∧¬Trivial D a∧
    ∃ a' : C(I,Sph),Hom D a a'∧Function.Injective a'

def SphereDj (D : Set ℂ) (a v : C(I,Sph)) : Prop :=
  ∃ a' v' : C(I,Sph),Hom D a a'∧Hom D v v'∧Disjoint (range a') (range v')

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "T" => Tr d c M.φ
local notation "D₀" => phaseDisks d p c
local notation "D₁" => preDiskUnion d p c 1
include hd hc M hDisj

theorem base_disks_compact : IsCompact D₀ := by
  rw [←disks_level_zero hd hc M]
  exact level_disks_compact hd hc M 0

/-- KahnTree.vert for the genuine sphere model, in the source's
unrestricted VArc0 form. -/
theorem actual_kahn_vert (hp : 2≤p) (a g : C(I,Sph))
    (ha : SphereVArc D₀ D₀ a) (hg : SphereVArc D₀ D₀ g)
    (hOff : ∀ t : I,t≠0→t≠1→ g t∉diskImage T) :
    SphereIter (spherePolynomial d hd c) D₀ D₁ a g := by
  let aH := sphere_to_half a ha.1 ha.2.1 ha.2.2.1
  let gH := sphere_to_half g hg.1 hg.2.1 hg.2.2.1
  have ea : sphereRay aH=a := sphere_to_half_inverse a ha.1 ha.2.1 ha.2.2.1
  have eg : sphereRay gH=g := sphere_to_half_inverse g hg.1 hg.2.1 hg.2.2.1
  obtain ⟨a',hHom,hInj⟩ := ha.2.2.2
  rw [←ea] at hHom
  obtain ⟨aH',he,hHomH⟩ := sphere_vertical_hom_transfer (base_disks_compact hd hc M hDisj) hHom
  have hInjH : Function.Injective aH'.path := by
    intro t u h
    apply Subtype.ext
    have hh : a' (fromHalf t)=a' (fromHalf u) := by
      rw [←he,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,
        GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,h]
    exact congrArg (fun s : I=>(s:ℝ)) (hInj hh)
  have hOffH (t : Half) (ht : 0<(t:ℝ)) : gH.path t∉T := by
    intro h
    have ht0 : fromHalf t≠0 := fun e=>ht.ne' (congrArg Subtype.val e)
    apply hOff (fromHalf t) ht0 (fromHalf_ne_one t)
    rw [←eg,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half]
    exact coe_mem_diskImage.2 h
  rw [←ea,←eg]
  exact actual_sphere_vertical_exhaustion hd hc M hDisj hp aH gH ⟨aH',hHomH,hInjH⟩ hOffH

/-- KahnTree.last at the actual base hull, exactly with disjoint
proper homotopy representatives in the real sphere hole set. The
canonical finite cut system detects the unavoidable access. -/
theorem actual_kahn_last (hp : 2≤p) (a : C(I,Sph)) (ha : SphereHArc D₀ a)
    (hAvoid : ∀ v : C(I,Sph),SphereVArc D₀ D₀ v→
      (∀ t : I,t≠0→t≠1→ v t∉diskImage T)→SphereDj D₀ a v) :
    ∃ a' : C(I,Sph),Hom D₀ a a'∧∀ t : I,t≠0→t≠1→ a' t∈diskImage T := by
  have hDC := base_disks_compact hd hc M hDisj
  obtain ⟨b,heB,hb⟩ := proper_sphere_to_plane ha.1 ha.2.1 ha.2.2.1
  have hNT : ¬HorizontalTrivial D₀ b := fun h=>ha.2.2.2.1
    (heB ▸ (sphere_horizontal_trivial_iff hDC b).2 h)
  obtain ⟨X⟩ := actual_primitive_center_exterior hd hc M hDisj
  have hAvoid' : ∀ θ∈canonicalAngles X.Ψ D₀,∀ v : VerticalArc D₀ (radialAccess X.Ψ θ),
      ∃ b' : C(I,ℂ),∃ v' : HalfRay D₀,HorizontalHomotopic D₀ b b'∧v.toHalf.Homotopic v'∧
        ∀ t : I,t≠0→t≠1→∀ u : Half,0<(u:ℝ)→ b' t≠v'.path u := by
    intro θ hθ v
    have hDT := phase_union_subset_hull hd hc M
    have hθD : X.Ψ (0,θ)∈D₀ := by simpa [radialAccess,radialHeight] using v.start
    have hInj : Function.Injective v.toHalf.path := radial_half_injective X hDT hθD
    have hVP := GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper v.toHalf
    have hV : SphereVArc D₀ D₀ (sphereRay v.toHalf) :=
      ⟨hVP.1,hVP.2.1,hVP.2.2,sphereRay v.toHalf,sphere_proper_refl hVP.1,sphere_hom_injective _ hInj⟩
    have hOff (t : I) (ht0 : t≠0) (ht1 : t≠1) : sphereRay v.toHalf t∉diskImage T := by
      have hlt : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht1 (Subtype.ext h))
      rw [←show fromHalf (toHalf t hlt)=t from Subtype.ext rfl,
        GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,coe_mem_diskImage]
      exact radial_off_hull X.strip θ t.val ⟨lt_of_le_of_ne t.property.1 (fun h=>ht0 (Subtype.ext h.symm)),hlt⟩
    obtain ⟨bb,vv,hbb,hvv,hDis⟩ := hAvoid (sphereRay v.toHalf) hV hOff
    rw [←heB] at hbb
    obtain ⟨b',heb',hb'⟩ := sphere_horizontal_hom_transfer hDC hb hbb
    obtain ⟨v',hev',hv'⟩ := sphere_vertical_hom_transfer hDC hvv
    refine ⟨b',v',hb',hv',fun t _ _ u _ hEq=>?_⟩
    apply Set.disjoint_left.mp hDis (mem_range_self t) ?_
    refine ⟨fromHalf u,?_⟩
    rw [←heb',←hev',GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half]
    exact congrArg (fun z : ℂ=>(z:Sph)) hEq.symm
  obtain ⟨b',hbb',H,hH0,hEnds,hP,hLast⟩ := actual_primitive_connector_alternative hd hc M hDisj hp X b hb hAvoid'
  rcases hLast with hTriv|⟨hEd,hEndP,hRange⟩
  · exact (hNT (horizontal_trivial_congr hbb' ⟨H,hH0,hP,hTriv⟩)).elim
  · let g : C(I,ℂ) := ⟨fun t=>H (1,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hH : HorizontalHomotopic D₀ b' g := ⟨H,hH0,fun _=>rfl,fun s=>by
      by_cases hs : s=1
      · subst s;exact hEndP
      · exact hP s hs⟩
    have hBg := horizontal_trans hbb' hH
    refine ⟨inc.comp g,heB ▸ (sphere_horizontal_hom_iff hDC b g).2 hBg,fun t _ _=>?_⟩
    have B := actual_primitive_connector_data hd hc M hDisj
    have hSeg : g t∈seg (filledJuliaSet d c) M.φ (b' 0) (b' 1) := hRange ▸ mem_range_self t
    have hQ := B.A.seg_sub hEd.xQ hEd.yQ hSeg
    apply coe_mem_diskImage.2
    rw [tr_eq_disk_union_hull hd hc M]
    exact Or.inr hQ

end
end GeneralMultibrot.CenterPrimitiveKahnSphereBase
