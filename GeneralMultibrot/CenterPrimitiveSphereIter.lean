/-
SPDX-License-Identifier: Apache-2.0
Source's genuine inductive Kahn vertical lift relation on the one-point
sphere, including its embedded representative requirement at every
one-step lift. Uses actual T_1 exterior geometry for the final chain.
-/
module
public import GeneralMultibrot.CenterPrimitiveLevelVertical
public import GeneralMultibrot.PrimitiveSphereVerticalReverse
public import GeneralMultibrot.PrimitiveAccessReach

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelDynamics
open GeneralMultibrot.CenterPrimitiveLevelVertical GeneralMultibrot.CenterPrimitiveVerticalRelation
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveAccessExhaustion
open GeneralMultibrot.PrimitiveSphereHorizontal GeneralMultibrot.PrimitiveSphereVertical
open GeneralMultibrot.PrimitiveSphereVerticalReverse GeneralMultibrot.LittleCycleDynamics
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveSphereIter
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval
local notation "sphereRay" => GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere

/-- Exact physical one-point polynomial extension. -/
def spherePolynomial (d : ℕ) (hd : 2≤d) (c : ℂ) : C(Sph,Sph) := by
  have hF : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
  have hp : IsProperMap (criticalIter d c) := isProperMap_iff_isCompact_preimage.2 ⟨hF,fun K hK=>by
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    let B := max (2+‖c‖) R
    refine (isCompact_closedBall (0:ℂ) B).of_isClosed_subset (hK.isClosed.preimage hF) ?_
    intro z hz
    exact mem_closedBall_zero_iff.2 (backward_bound hd (le_max_left _ _) (N:=1)
      ((hR _ hz).trans (le_max_right _ _)))⟩
  exact ⟨OnePoint.map (criticalIter d c),OnePoint.continuous_map hF
    (by rw [coclosedCompact_eq_cocompact];exact (isProperMap_iff_tendsto_cocompact.1 hp).2)⟩

@[simp] theorem spherePolynomial_coe (d : ℕ) (hd : 2≤d) (c z : ℂ) :
    spherePolynomial d hd c (z:Sph)=((criticalIter d c z:ℂ):Sph) := rfl
@[simp] theorem spherePolynomial_infty (d : ℕ) (hd : 2≤d) (c : ℂ) :
    spherePolynomial d hd c OnePoint.infty=OnePoint.infty := rfl

/-- The precise source VArc on sphere with outer point and initial
periodic disk, including existence of an injective representative. -/
def SphereVArc (D0 D : Set ℂ) (a : C(I,Sph)) : Prop :=
  Proper D a∧a 0∈diskImage D0∧a 1=OnePoint.infty∧
    ∃ a' : C(I,Sph),Hom D a a'∧Function.Injective a'

/-- Source's inductive Iter relation, with explicit actual polynomial
and physical D0/D1 on the sphere. -/
inductive SphereIter (F : C(Sph,Sph)) (D0 D1 : Set ℂ) (a₀ : C(I,Sph)) :
    C(I,Sph)→ Prop
  | base (a) (h : Hom D0 a a₀) : SphereIter F D0 D1 a₀ a
  | step (a b) (h : SphereIter F D0 D1 a₀ a) (hV : SphereVArc D0 D1 b)
      (hMap : Hom D0 (F.comp b) a) : SphereIter F D0 D1 a₀ b
  | hom (a b) (h : SphereIter F D0 D1 a₀ a) (hHom : Hom D0 b a) :
    SphereIter F D0 D1 a₀ b

theorem sphere_proper_refl {D : Set ℂ} {a : C(I,Sph)} (h : Proper D a) : Hom D a a :=
  ⟨⟨fun q=>a q.2,a.continuous.comp continuous_snd⟩,fun _=>rfl,fun _=>rfl,fun _=>h⟩

theorem sphere_hom_injective {D : Set ℂ} (a : HalfRay D) (ha : Function.Injective a.path) :
    Function.Injective (sphereRay a) := by
  intro t u he
  by_cases ht : t=1
  · subst t
    by_cases hu : u=1
    · exact hu.symm
    have hlt : (u:ℝ)<1 := lt_of_le_of_ne u.property.2 (fun h=>hu (Subtype.ext h))
    rw [GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top,
      ←show fromHalf (toHalf u hlt)=u from Subtype.ext rfl,
      GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half] at he
    exact (OnePoint.coe_ne_infty _ he.symm).elim
  by_cases hu : u=1
  · subst u
    have hlt : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht (Subtype.ext h))
    rw [GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top,
      ←show fromHalf (toHalf t hlt)=t from Subtype.ext rfl,
      GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half] at he
    exact (OnePoint.coe_ne_infty _ he).elim
  have ht' : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht (Subtype.ext h))
  have hu' : (u:ℝ)<1 := lt_of_le_of_ne u.property.2 (fun h=>hu (Subtype.ext h))
  rw [←show fromHalf (toHalf t ht')=t from Subtype.ext rfl,
    ←show fromHalf (toHalf u hu')=u from Subtype.ext rfl,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half] at he
  apply Subtype.ext
  exact congrArg (fun v : Half=>(v:ℝ)) (ha (OnePoint.coe_injective he))

theorem same_path_sphere {D E : Set ℂ} (a : HalfRay D) (b : HalfRay E)
    (h : a.path=b.path) : sphereRay a=sphereRay b := by
  ext t
  by_cases ht : t=1
  · rw [ht,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top,
      GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top]
  have ht' : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht (Subtype.ext h))
  rw [←show fromHalf (toHalf t ht')=t from Subtype.ext rfl,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,h]

theorem sphere_ray_map {d : ℕ} (hd : 2≤d) (c : ℂ) {D E : Set ℂ}
    (a : HalfRay D) (b : HalfRay E) (h : ∀ t : Half,criticalIter d c (b.path t)=a.path t) :
    (spherePolynomial d hd c).comp (sphereRay b)=sphereRay a := by
  ext t
  by_cases ht : t=1
  · simp [ht,GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_top]
  have ht' : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht (Subtype.ext h))
  change spherePolynomial d hd c (sphereRay b t)=sphereRay a t
  rw [←show fromHalf (toHalf t ht')=t from Subtype.ext rfl,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,
    GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_half,spherePolynomial_coe,h]

theorem half_refl {D : Set ℂ} (a : HalfRay D) : a.Homotopic a :=
  ⟨⟨fun q=>a.path q.2,a.path.continuous.comp continuous_snd⟩,fun _=>rfl,fun _=>rfl,
    fun _=>a.start,fun _=>a.avoid,fun R=>by obtain ⟨δ,hδ,h⟩ := a.top R;exact ⟨δ,hδ,fun _=>h⟩⟩

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D₀" => phaseDisks d p c
local notation "D₁" => preDiskUnion d p c 1
local notation "Fₛ" => spherePolynomial d hd c
include hd hc M hDisj

/-- A genuine iterated lift is realized by the source's one-step
vertical lift relation, with actual embedded representatives at EACH
step. The input is either itself embedded or stays outside the true
base hull. The two alternatives are exactly the two vertical chains. -/
theorem actual_sphere_iterate_reach (hp : 2≤p) (a b : HalfRay D₀) (n : ℕ)
    (h : ∀ t : Half,F^[n] (b.path t)=a.path t)
    (ha : Function.Injective a.path∨∀ t : Half,0<(t:ℝ)→ a.path t∉T) :
    SphereIter Fₛ D₀ D₁ (sphereRay a) (sphereRay b) := by
  have hFD : MapsTo F D₀ D₀ := by
    intro z hz
    simpa only [iterate_one] using phaseDisks_forward_iterate hd hc M 1 hz
  have hFT : MapsTo F T T := fun _ hz=>trImage hd hc M hz
  induction n generalizing b with
  | zero =>
    have he : a.path=b.path := ContinuousMap.ext fun t=>(h t).symm
    rw [←same_path_sphere a b he]
    exact SphereIter.base _ (sphere_proper_refl (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper a).1)
  | succ n ih =>
    let r : C(Half,ℂ) := ⟨fun t=>F (b.path t),(by unfold criticalIter;fun_prop : Continuous F).comp b.path.continuous⟩
    have hLift : ∀ t : Half,F^[n] (r t)=a.path t := fun t=>(iterate_succ_apply F n (b.path t)).symm.trans (h t)
    have hrD : r halfZero∈D₀ := hFD b.start
    have hrOff : ∀ t : Half,0<(t:ℝ)→ r t∉D₀ := fun t ht hn=>a.avoid t ht (hLift t ▸ hFD.iterate n hn)
    have hrTop : ∀ R : ℝ,∃ ε>0,∀ t : Half,1-(t:ℝ)<ε→ R<‖r t‖ := by
      intro R
      let B := max (2+‖c‖) R
      obtain ⟨ε,hε,hTop⟩ := b.top B
      refine ⟨ε,hε,fun t ht=>?_⟩
      by_contra! hn
      have hBound : ‖b.path t‖≤B := backward_bound hd (le_max_left _ _) (N:=1) (hn.trans (le_max_right _ _))
      exact not_lt_of_ge hBound (hTop t ht)
    let β : HalfRay D₀ := ⟨r,hrD,hrOff,hrTop⟩
    have hPrior := ih β hLift
    have heD : D₁=F ⁻¹' D₀ := by rw [preDiskUnion_eq hd hc M];rfl
    let v : HalfRay D₁ := ⟨b.path,by rw [heD];exact hrD,fun t ht he=>hrOff t ht (by rwa [heD] at he),b.top⟩
    have hEmb : ∃ w : HalfRay D₁,v.Homotopic w∧Function.Injective w.path := by
      rcases ha with hInj|hOut
      · refine ⟨v,half_refl v,fun s t he=>hInj ?_⟩
        rw [←h s,←h t]
        exact congrArg (F^[n+1]) he
      · refine actual_level_radial_embedding hd hc M hDisj hp 1 v ?_
        intro t ht hT
        have he : F (b.path t)∈T := hT
        exact hOut t ht (hLift t ▸ hFT.iterate n he)
    obtain ⟨w,hHom,hInj⟩ := hEmb
    have hV : SphereVArc D₀ D₁ (sphereRay b) := by
      have he := same_path_sphere b v rfl
      refine ⟨he.symm ▸ (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper v).1,
        (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper b).2.1,
        (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper b).2.2,
        sphereRay w,he.symm ▸ half_hom_to_sphere hHom,sphere_hom_injective w hInj⟩
    have hMap := sphere_ray_map hd c β b (fun _=>rfl)
    exact SphereIter.step _ _ hPrior hV (hMap.symm ▸ sphere_proper_refl
      (GeneralMultibrot.PrimitiveSphereVertical.HalfRay.sphere_proper β).1)

/-- Transitivity of the genuine source inductive Iter relation. -/
theorem sphere_iter_trans {a b z : C(I,Sph)}
    (h : SphereIter Fₛ D₀ D₁ a b) (h' : SphereIter Fₛ D₀ D₁ b z) :
    SphereIter Fₛ D₀ D₁ a z := by
  induction h' with
  | base x hx=>exact SphereIter.hom _ _ h hx
  | step x y _ hV hMap ih=>exact SphereIter.step _ _ ih hV hMap
  | hom x y _ hHom ih=>exact SphereIter.hom _ _ ih hHom

/-- Full vertical exhaustion in the genuine source Iter relation, with
every step's embedded representative verified in the actual D_1
complement. The starting class may have an embedded representative. -/
theorem actual_sphere_vertical_exhaustion (hp : 2≤p) (a g : HalfRay D₀)
    (ha : ∃ a' : HalfRay D₀,a.Homotopic a'∧Function.Injective a'.path)
    (hOff : ∀ t : Half,0<(t:ℝ)→ g.path t∉T) :
    SphereIter Fₛ D₀ D₁ (sphereRay a) (sphereRay g) := by
  obtain ⟨a',ha',hInj⟩ := ha
  have hOff' : ∀ t∈Ioo (0:ℝ) 1,HalfRay.extendReal g t∉T := by
    intro t ht
    let u : Half := ⟨t,ht.1.le,ht.2⟩
    rw [show HalfRay.extendReal g t=g.path u from HalfRay.extendReal_eq g u]
    exact hOff u ht.1
  obtain ⟨n,_,m,_,b,l,b',hLift,hHom,_,hLoff,hLift',hLast⟩ :=
    actual_primitive_vertical_relation hd hc M hDisj hp
      (HalfRay.extendReal_vertical a') (HalfRay.extendReal_vertical g) hOff' 0
  rw [HalfRay.extendReal_toHalf] at hLift hLast
  have h0 : SphereIter Fₛ D₀ D₁ (sphereRay a) (sphereRay a') :=
    SphereIter.base _ (half_hom_to_sphere ha'.symm)
  have h1 := actual_sphere_iterate_reach hd hc M hDisj hp a' b n hLift (Or.inl hInj)
  have h2 : SphereIter Fₛ D₀ D₁ (sphereRay a') (sphereRay l) :=
    SphereIter.hom _ _ h1 (half_hom_to_sphere hHom.symm)
  have h3 := actual_sphere_iterate_reach hd hc M hDisj hp l b' m hLift' (Or.inr hLoff)
  have h4 := sphere_iter_trans hd hc M hDisj (sphere_iter_trans hd hc M hDisj h0 h2) h3
  exact SphereIter.hom _ _ h4 (half_hom_to_sphere hLast.symm)

end
end GeneralMultibrot.CenterPrimitiveSphereIter
