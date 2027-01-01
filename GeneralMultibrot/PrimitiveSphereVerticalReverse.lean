/-
SPDX-License-Identifier: Apache-2.0
Reverse transfer of proper sphere vertical homotopy: compactness of
the homotopy parameter gives uniform actual escape at infinity.
-/
module
public import GeneralMultibrot.PrimitiveSphereVertical

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveSphereHorizontal GeneralMultibrot.PrimitiveSphereVertical
open GeneralMultibrot.PrimitiveExteriorAccess

namespace GeneralMultibrot.PrimitiveSphereVerticalReverse
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

theorem connected_stays_outer {D : Set ℂ} (hD : IsCompact D)
    {S : Set Sph} (hS : IsPreconnected S) (hSub : S⊆holes D) (hInf : OnePoint.infty∈S) :
    S⊆{OnePoint.infty} := by
  intro z hz
  rcases hSub hz with h|h
  · obtain ⟨w,_,hW,hI⟩ := isPreconnected_closed_iff.1 hS (diskImage D) ({OnePoint.infty}:Set Sph)
      (hD.image inc.continuous).isClosed isClosed_singleton hSub ⟨z,hz,h⟩ ⟨_,hInf,rfl⟩
    exact (diskImage_not_infty (hI ▸ hW)).elim
  · exact h

/-- Sphere proper homotopies of compactified physical vertical rays
are exactly the actual uniformly escaping HalfRay homotopies. -/
theorem sphere_vertical_hom_iff {D : Set ℂ} (hD : IsCompact D) (a b : HalfRay D) :
    Hom D (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere a)
      (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere b) ↔ a.Homotopic b := by
  constructor
  · rintro ⟨H,h0,h1,hP⟩
    have hLower (s : I) : H (s,0)∈diskImage D := by
      let g : C(I,Sph) := ⟨fun s=>H (s,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hSub : range g⊆holes D := range_subset_iff.2 (fun s=>(hP s).1)
      have hStart : g 0∈diskImage D := by
        change H (0,0)∈diskImage D
        rw [h0]
        exact (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper a).2.1
      exact connected_stays_disk hD (isPreconnected_range g.continuous) hSub
        ⟨g 0,mem_range_self 0,hStart⟩ (mem_range_self s)
    have hUpper (s : I) : H (s,1)=OnePoint.infty := by
      let g : C(I,Sph) := ⟨fun s=>H (s,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hSub : range g⊆holes D := range_subset_iff.2 (fun s=>(hP s).2.1)
      have hStart : g 0=OnePoint.infty := by
        change H (0,1)=OnePoint.infty
        rw [h0,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top]
      exact connected_stays_outer hD (isPreconnected_range g.continuous) hSub
        ⟨0,hStart⟩ (mem_range_self s)
    have hFinite (q : I×Half) : H (q.1,fromHalf q.2)≠OnePoint.infty := by
      intro he
      by_cases ht : fromHalf q.2=0
      · exact diskImage_not_infty ((ht ▸ he) ▸ hLower q.1)
      · exact (hP q.1).2.2 _ ht (fromHalf_ne_one _) (Or.inr he)
    let G : C(I×Half,ℂ) := ⟨fun q=>dn (H (q.1,fromHalf q.2)),dn_cont.comp_continuous
      (H.continuous.comp (continuous_fst.prodMk (fromHalf_cont.comp continuous_snd))) hFinite⟩
    have hG (s : I) (t : Half) : (G (s,t):Sph)=H (s,fromHalf t) := coe_dn (hFinite (s,t))
    refine ⟨G,?_,?_,?_,?_,?_⟩
    · intro t
      apply OnePoint.coe_injective
      rw [hG,h0,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half]
    · intro t
      apply OnePoint.coe_injective
      rw [hG,h1,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half]
    · intro s
      apply coe_mem_diskImage.1
      rw [hG,fromHalf_zero]
      exact hLower s
    · intro s t ht he
      exact (hP s).2.2 (fromHalf t) (fun h=>ht.ne' (congrArg Subtype.val h)) (fromHalf_ne_one t)
        (by change H (s,fromHalf t)∈holes D;rw [←hG];exact coe_mem_holes.2 he)
    · intro R
      let S := closedBall (0:ℂ) (max R 0)
      have hsC : IsCompact S := isCompact_closedBall _ _
      have hOpen : IsOpen (diskImage S)ᶜ := (hsC.image inc.continuous).isClosed.isOpen_compl
      have hTub : IsOpen (H ⁻¹' (diskImage S)ᶜ) := hOpen.preimage H.continuous
      have hSub : (univ : Set I)×ˢ{(1:I)}⊆H ⁻¹' (diskImage S)ᶜ := by
        rintro ⟨s,t⟩ ⟨_,ht⟩
        have ht' : t=1 := ht
        change H (s,t)∉diskImage S
        rw [ht',hUpper]
        exact diskImage_not_infty
      obtain ⟨U,W,hU,hW,hUall,hW1,hUW⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hTub hSub
      have hW1' : (1:I)∈W := hW1 rfl
      obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hW1')
      refine ⟨δ,hδ,fun s t ht=>?_⟩
      have hdist : dist (fromHalf t) 1<δ := by
        change dist (t:ℝ) 1<δ
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 t.property.2.le)]
        linarith
      have hhW : fromHalf t∈W := hδW (show fromHalf t∈ball (1:I) δ from mem_ball.2 hdist)
      have hh := hUW (show (s,fromHalf t)∈U×ˢW from ⟨hUall (mem_univ s),hhW⟩)
      change H (s,fromHalf t)∉diskImage S at hh
      rw [←hG,coe_mem_diskImage,mem_closedBall_zero_iff] at hh
      exact (le_max_left _ _).trans_lt (lt_of_not_ge hh)
  · exact half_hom_to_sphere

end
end GeneralMultibrot.PrimitiveSphereVerticalReverse
