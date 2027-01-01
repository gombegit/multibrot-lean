/-
SPDX-License-Identifier: Apache-2.0
Exact vertical half-ray compactification and uniform homotopy
correspondence at the one-point sphere outer puncture.
-/
module
public import GeneralMultibrot.PrimitiveSphereHorizontal

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveSphereHorizontal GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PrimitiveSphereVertical
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval
def fromHalf (t : Half) : I := ⟨(t:ℝ),t.property.1,t.property.2.le⟩
def toHalf (t : I) (ht : (t:ℝ)<1) : Half := ⟨(t:ℝ),t.property.1,ht⟩
theorem fromHalf_cont : Continuous fromHalf := continuous_subtype_val.subtype_mk _
theorem fromHalf_ne_one (t : Half) : fromHalf t≠1 := fun h=>t.property.2.ne (congrArg Subtype.val h)
@[simp] theorem fromHalf_zero : fromHalf halfZero=0 := rfl

/-- Every continuous family of half-open paths escaping uniformly has a
continuous compactification at the actual sphere infinity. -/
def compactifyFamily {X : Type*} [TopologicalSpace X] (G : C(X×Half,ℂ))
    (hTop : ∀ R : ℝ,∃ δ>0,∀ s : X,∀ t : Half,1-(t:ℝ)<δ→R<‖G (s,t)‖) :
    C(X×I,Sph) := by
  let H : X×I→Sph := fun q=>if ht : (q.2:ℝ)<1 then (G (q.1,toHalf q.2 ht):Sph) else OnePoint.infty
  have hC : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : (q.2:ℝ)<1
    · let U : Set (X×I) := {u | (u.2:ℝ)<1}
      have hU : IsOpen U := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
      have hCU : ContinuousOn H U := by
        rw [continuousOn_iff_continuous_restrict]
        have hAux : Continuous (fun u : U=>(u.1.1,toHalf u.1.2 u.2)) := by
          refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
          exact ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _
        exact (OnePoint.continuous_coe.comp (G.continuous.comp hAux)).congr
          (fun u=>by dsimp [H];rw [dif_pos (show (u.1.2:ℝ)<1 from u.2)])
      exact hCU.continuousAt (hU.mem_nhds hq)
    · have ht : (q.2:ℝ)=1 := le_antisymm q.2.property.2 (le_of_not_gt hq)
      have hHq : H q=OnePoint.infty := dif_neg hq
      change Tendsto H (𝓝 q) (𝓝 (H q))
      rw [hHq]
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 ?_
      intro S hS
      obtain ⟨R,hR⟩ := hS.2.isBounded.exists_norm_le
      obtain ⟨δ,hδ,hG⟩ := hTop R
      have hNear : ∀ᶠ u : X×I in 𝓝 q,1-(u.2:ℝ)<δ :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually
          (Iio_mem_nhds (by change 1-(q.2:ℝ)<δ;rw [ht];simpa using hδ)))
      filter_upwards [hNear] with u hu
      by_cases hut : (u.2:ℝ)<1
      · rw [show H u=(G (u.1,toHalf u.2 hut):Sph) from dif_pos hut]
        exact Or.inl ⟨G (u.1,toHalf u.2 hut),fun h=>not_lt_of_ge (hR _ h) (hG u.1 (toHalf u.2 hut) hu),rfl⟩
      · rw [show H u=OnePoint.infty from dif_neg hut]
        exact Or.inr rfl
  exact ⟨H,hC⟩

theorem compactifyFamily_half {X : Type*} [TopologicalSpace X] (G : C(X×Half,ℂ))
    (hTop : ∀ R : ℝ,∃ δ>0,∀ s : X,∀ t : Half,1-(t:ℝ)<δ→R<‖G (s,t)‖)
    (s : X) (t : Half) : compactifyFamily G hTop (s,fromHalf t)=(G (s,t):Sph) := by
  change (if ht : (t:ℝ)<1 then (G (s,toHalf (fromHalf t) ht):Sph) else OnePoint.infty)=_
  rw [dif_pos t.property.2]
  rfl

theorem compactifyFamily_top {X : Type*} [TopologicalSpace X] (G : C(X×Half,ℂ))
    (hTop : ∀ R : ℝ,∃ δ>0,∀ s : X,∀ t : Half,1-(t:ℝ)<δ→R<‖G (s,t)‖)
    (s : X) : compactifyFamily G hTop (s,1)=OnePoint.infty := by
  change (if ht : ((1:I):ℝ)<1 then _ else OnePoint.infty)=_
  rw [dif_neg (by norm_num)]

namespace HalfRay
variable {D : Set ℂ}

def rayFamily (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) : C(I×Half,ℂ) :=
  ⟨fun q=>a.path q.2,a.path.continuous.comp continuous_snd⟩
theorem rayTop (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) :
    ∀ R : ℝ,∃ δ>0,∀ s : I,∀ t : Half,1-(t:ℝ)<δ→R<‖rayFamily a (s,t)‖ := by
  intro R
  obtain ⟨δ,hδ,hA⟩ := a.top R
  exact ⟨δ,hδ,fun _ t ht=>hA t ht⟩
def sphere (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) : C(I,Sph) :=
  (compactifyFamily (rayFamily a) (rayTop a)).comp
    ⟨fun t=>(0,t),continuous_const.prodMk continuous_id⟩
theorem sphere_half (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) (t : Half) :
    sphere a (fromHalf t)=(a.path t:Sph) :=
  compactifyFamily_half (rayFamily a) (rayTop a) 0 t
theorem sphere_top (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) :
    sphere a 1=OnePoint.infty := compactifyFamily_top (rayFamily a) (rayTop a) 0
theorem sphere_proper (a : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D) :
    Proper D (sphere a) ∧ sphere a 0∈diskImage D ∧ sphere a 1=OnePoint.infty := by
  have h0 : sphere a 0∈diskImage D := by
    rw [←fromHalf_zero,sphere_half]
    exact coe_mem_diskImage.2 a.start
  refine ⟨⟨Or.inl h0,Or.inr (sphere_top a),?_⟩,h0,sphere_top a⟩
  intro t ht0 ht1
  have hlt : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht1 (Subtype.ext he))
  let u := toHalf t hlt
  have hu : fromHalf u=t := Subtype.ext rfl
  rw [←hu,sphere_half,coe_mem_holes]
  exact a.avoid u (lt_of_le_of_ne t.property.1 (fun he=>ht0 (Subtype.ext he.symm)))

end HalfRay

/-- A true proper half-ray homotopy compactifies to the source sphere
homotopy, with lower disk endpoints and top infinity fixed. -/
theorem half_hom_to_sphere {D : Set ℂ} {a b : GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D}
    (h : a.Homotopic b) : Hom D (HalfRay.sphere a) (HalfRay.sphere b) := by
  obtain ⟨G,h0,h1,hStart,hAvoid,hTop⟩ := h
  let H := compactifyFamily G hTop
  have hHalf (s : I) (t : Half) : H (s,fromHalf t)=(G (s,t):Sph) := compactifyFamily_half G hTop s t
  have hOne (s : I) : H (s,1)=OnePoint.infty := compactifyFamily_top G hTop s
  refine ⟨H,?_,?_,?_⟩
  · intro t
    by_cases ht : t=1
    · rw [ht,hOne,HalfRay.sphere_top]
    · have hx : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht (Subtype.ext he))
      rw [←show fromHalf (toHalf t hx)=t from Subtype.ext rfl,hHalf,h0,HalfRay.sphere_half]
  · intro t
    by_cases ht : t=1
    · rw [ht,hOne,HalfRay.sphere_top]
    · have hx : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht (Subtype.ext he))
      rw [←show fromHalf (toHalf t hx)=t from Subtype.ext rfl,hHalf,h1,HalfRay.sphere_half]
  · intro s
    refine ⟨?_,Or.inr (hOne s),?_⟩
    · change H (s,0)∈holes D
      rw [←fromHalf_zero,hHalf]
      exact coe_mem_holes.2 (hStart s)
    · intro t ht0 ht1
      have hx : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht1 (Subtype.ext he))
      change H (s,t)∉holes D
      rw [←show fromHalf (toHalf t hx)=t from Subtype.ext rfl,hHalf,coe_mem_holes]
      exact hAvoid s _ (lt_of_le_of_ne t.property.1 (fun he=>ht0 (Subtype.ext he.symm)))

/-- Recover a genuine HalfRay from a proper sphere vertical path,
using actual continuity at infinity (no compact boundary regularity). -/
def sphere_to_half {D : Set ℂ} (a : C(I,Sph)) (hP : Proper D a)
    (h0 : a 0∈diskImage D) (h1 : a 1=OnePoint.infty) :
    GeneralMultibrot.PrimitiveExteriorAccess.HalfRay D := by
  have hFinite (t : Half) : a (fromHalf t)≠OnePoint.infty := by
    intro he
    by_cases ht : fromHalf t=0
    · exact diskImage_not_infty ((ht ▸ he) ▸ h0)
    · exact hP.2.2 _ ht (fromHalf_ne_one t) (Or.inr he)
  let b : C(Half,ℂ) := ⟨fun t=>dn (a (fromHalf t)),dn_cont.comp_continuous
    (a.continuous.comp fromHalf_cont) hFinite⟩
  have hb (t : Half) : (b t:Sph)=a (fromHalf t) := coe_dn (hFinite t)
  refine ⟨b,?_,?_,?_⟩
  · apply coe_mem_diskImage.1;rw [hb,fromHalf_zero];exact h0
  · intro t ht hh
    exact hP.2.2 (fromHalf t) (fun he=>ht.ne' (congrArg Subtype.val he)) (fromHalf_ne_one t)
      (by rw [←hb];exact coe_mem_holes.2 hh)
  · intro R
    let S := closedBall (0:ℂ) (max R 0)
    have hsC : IsCompact S := isCompact_closedBall _ _
    have hOpen : IsOpen (diskImage S)ᶜ := (hsC.image inc.continuous).isClosed.isOpen_compl
    have hA : a 1∈(diskImage S)ᶜ := by rw [h1];exact diskImage_not_infty
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.1
      ((a.continuous.continuousAt : ContinuousAt a 1).eventually (hOpen.mem_nhds hA))
    refine ⟨δ,hδ,fun t ht=>?_⟩
    have hdist : dist (fromHalf t) 1<δ := by
      change dist (t:ℝ) 1<δ
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 t.property.2.le)]
      linarith
    have hOut := hSub hdist
    change a (fromHalf t)∉diskImage S at hOut
    rw [←hb,coe_mem_diskImage,mem_closedBall_zero_iff] at hOut
    exact (le_max_left _ _).trans_lt (lt_of_not_ge hOut)

theorem sphere_to_half_inverse {D : Set ℂ} (a : C(I,Sph)) (hP : Proper D a)
    (h0 : a 0∈diskImage D) (h1 : a 1=OnePoint.infty) :
    HalfRay.sphere (sphere_to_half a hP h0 h1)=a := by
  ext t
  by_cases ht : t=1
  · rw [ht,HalfRay.sphere_top,h1]
  · have hx : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht (Subtype.ext he))
    rw [←show fromHalf (toHalf t hx)=t from Subtype.ext rfl,HalfRay.sphere_half]
    change ((dn (a (fromHalf (toHalf t hx))):ℂ):Sph)=_
    rw [coe_dn]
    intro he
    have he0 : fromHalf (toHalf t hx)≠0 ∨ fromHalf (toHalf t hx)=0 := ne_or_eq _ _
    rcases he0 with hne|he0
    · exact hP.2.2 _ hne (fromHalf_ne_one _) (Or.inr he)
    · exact diskImage_not_infty ((he0 ▸ he) ▸ h0)

end
end GeneralMultibrot.PrimitiveSphereVertical
