/-
SPDX-License-Identifier: Apache-2.0
Actual planar representations of arbitrary sphere path homotopy
representatives and exact physical disk labels.
-/
module
public import GeneralMultibrot.PrimitiveSphereVerticalReverse

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveSphereHorizontal GeneralMultibrot.PrimitiveSphereVertical
open GeneralMultibrot.PrimitiveSphereVerticalReverse GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds

namespace GeneralMultibrot.PrimitiveSpherePathTransfer
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval
local notation "sphereRay" => GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere

theorem disk_image_injective : Function.Injective diskImage := OnePoint.coe_injective.image_injective

theorem component_diskImage {D : Set ℂ} {w : ℂ} (hw : w∈D) :
    connectedComponentIn (diskImage D) (w:Sph)=diskImage (connectedComponentIn D w) := by
  refine Subset.antisymm ?_ ?_
  · have h1 : connectedComponentIn (diskImage D) (w:Sph)⊆range ((↑):ℂ→Sph) :=
      (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have h2 : ((↑):ℂ→Sph) '' (((↑):ℂ→Sph) ⁻¹' connectedComponentIn (diskImage D) (w:Sph))
      =connectedComponentIn (diskImage D) (w:Sph) := image_preimage_eq_of_subset h1
    rw [←h2]
    refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn (coe_mem_diskImage.2 hw)) ?_)
    · rw [←OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image,h2]
      exact isPreconnected_connectedComponentIn
    · intro v hv
      exact coe_mem_diskImage.1 (connectedComponentIn_subset _ _ hv)
  · refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      ⟨w,mem_connectedComponentIn hw,rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    exact coe_mem_diskImage.2 (connectedComponentIn_subset _ _ hv)

/-- First (or second) endpoint of a proper sphere homotopy stays in
the genuine disk set if it began there. -/
theorem sphere_hom_endpoint_disk {D : Set ℂ} (hD : IsCompact D)
    {a b : C(I,Sph)} (hHom : Hom D a b) (t : I) (ht : t=0∨t=1)
    (hStart : a t∈diskImage D) : b t∈diskImage D := by
  obtain ⟨H,h0,h1,hP⟩ := hHom
  let g : C(I,Sph) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hSub : range g⊆holes D := range_subset_iff.2 (fun s=>by
    rcases ht with rfl|rfl
    · exact (hP s).1
    · exact (hP s).2.1)
  have h0' : g 0∈diskImage D := by change H (0,t)∈diskImage D;rw [h0];exact hStart
  have h := connected_stays_disk hD (isPreconnected_range g.continuous) hSub
    ⟨g 0,mem_range_self 0,h0'⟩ (mem_range_self 1)
  change H (1,t)∈diskImage D at h
  rwa [h1] at h

theorem sphere_hom_endpoint_infty {D : Set ℂ} (hD : IsCompact D)
    {a b : C(I,Sph)} (hHom : Hom D a b) (t : I) (ht : t=0∨t=1)
    (hStart : a t=OnePoint.infty) : b t=OnePoint.infty := by
  obtain ⟨H,h0,h1,hP⟩ := hHom
  let g : C(I,Sph) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hSub : range g⊆holes D := range_subset_iff.2 (fun s=>by
    rcases ht with rfl|rfl
    · exact (hP s).1
    · exact (hP s).2.1)
  have h0' : g 0=OnePoint.infty := by change H (0,t)=OnePoint.infty;rw [h0,hStart]
  have h := connected_stays_outer hD (isPreconnected_range g.continuous) hSub
    ⟨0,h0'⟩ (mem_range_self 1)
  change H (1,t)=OnePoint.infty at h
  rwa [h1] at h

theorem sphere_hom_right_proper {D : Set ℂ} {a b : C(I,Sph)} (hHom : Hom D a b) : Proper D b := by
  obtain ⟨H,h0,h1,hP⟩ := hHom
  exact (show (fun t=>H (1,t))=b from funext h1) ▸ hP 1

/-- A spherical horizontal homotopy from a planar path has a planar
representative of its actual final path; not merely a new homotopy. -/
theorem sphere_horizontal_hom_transfer {D : Set ℂ} (hD : IsCompact D)
    {a : C(I,ℂ)} {a' : C(I,Sph)} (ha : HorizontalProper D a)
    (hHom : Hom D (inc.comp a) a') :
    ∃ b : C(I,ℂ),inc.comp b=a'∧HorizontalHomotopic D a b := by
  have hP := sphere_hom_right_proper hHom
  have h0 := sphere_hom_endpoint_disk hD hHom 0 (Or.inl rfl) (coe_mem_diskImage.2 ha.1)
  have h1 := sphere_hom_endpoint_disk hD hHom 1 (Or.inr rfl) (coe_mem_diskImage.2 ha.2.1)
  obtain ⟨b,he,hb⟩ := proper_sphere_to_plane hP h0 h1
  exact ⟨b,he,(sphere_horizontal_hom_iff hD a b).1 (he.symm ▸ hHom)⟩

/-- A spherical proper vertical homotopy from a genuine compactified
ray has a genuine HalfRay for its exact final spherical path. -/
theorem sphere_vertical_hom_transfer {D : Set ℂ} (hD : IsCompact D)
    {a : HalfRay D} {a' : C(I,Sph)} (hHom : Hom D (sphereRay a) a') :
    ∃ b : HalfRay D,sphereRay b=a'∧a.Homotopic b := by
  have hP := sphere_hom_right_proper hHom
  have h0 := sphere_hom_endpoint_disk hD hHom 0 (Or.inl rfl)
    (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper a).2.1
  have h1 := sphere_hom_endpoint_infty hD hHom 1 (Or.inr rfl)
    (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top a)
  let b := sphere_to_half a' hP h0 h1
  have he : sphereRay b=a' := sphere_to_half_inverse a' hP h0 h1
  exact ⟨b,he,(sphere_vertical_hom_iff hD a b).1 (he.symm ▸ hHom)⟩

end
end GeneralMultibrot.PrimitiveSpherePathTransfer
