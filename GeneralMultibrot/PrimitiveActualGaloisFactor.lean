/-
SPDX-License-Identifier: Apache-2.0
Actual factor path lifts in the physical connected regular frame
cover and genuine constant factor degree. The factor transport is
derived by lifting the projected physical path, and the actual
marked fiber is identified with the stabilizer of the zeroth sheet.
-/
module
public import GeneralMultibrot.PrimitiveActualGaloisAction

@[expose] public section
open Set Topology Function Filter
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualGaloisAction
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualGaloisFactor
noncomputable section
set_option maxHeartbeats 3000000

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
variable {P : E→X} (hp : IsCoveringMap P) {x₀ : X} {m : ℕ}
variable (u : Fin (m+1) ≃ ↥(P ⁻¹' {x₀}))

abbrev projection := fun z : Regular u=> frameProjection P m z.val
def factor (z : Regular u) : E := z.val.val 0

theorem factor_cont : Continuous (factor u) :=
  (frame_eval_cont 0).comp continuous_subtype_val

theorem projection_factor (z : Regular u) : P (factor u z)=projection u z := rfl

include hp in
theorem projection_cover : IsCoveringMap (projection u) :=
  regular_frame_component_cover hp (baseFrame u : Frame P m)

include hp in
theorem factor_surj [PathConnectedSpace E] : Surjective (factor u) :=
  regular_component_factor_surjective hp (baseFrame u : Frame P m)

include hp in
/-- For every actual path in the original physical covering surface,
its projection lifts through the genuine regular cover. The zeroth
physical coordinate of that lift is the original path itself. -/
theorem factor_actual_path_lift {a b : E} (γ : Path a b) (z : Regular u)
    (hz : factor u z=a) :
    ∃ Γ : C(unitInterval,↥(Regular u)), Γ 0=z ∧ (∀ t,factor u (Γ t)=γ t) ∧
      Γ 1∈factor u ⁻¹' {b} := by
  let β := γ.map hp.continuous
  have hbase : β 0=projection u z := by
    change P (γ 0)=P (factor u z)
    rw [γ.source,hz]
  obtain ⟨Γ,hΓ,hΓ0⟩ := (projection_cover hp u).exists_path_lifts β.toContinuousMap z hbase
  have he := hp.eq_of_comp_eq ((factor_cont u).comp Γ.continuous) γ.continuous
    (funext fun t=>congrFun hΓ t) 0 (by change factor u (Γ 0)=γ 0;rw [hΓ0,γ.source,hz])
  exact ⟨Γ,hΓ0,congrFun he,by
    change factor u (Γ 1)=b
    exact (congrFun he 1).trans γ.target⟩

/-- Actual frame transport restricted to a fixed original factor
fiber; the zeroth coordinate is the true original endpoint. -/
def factorTransport {a b : E} (γ : Path a b) :
    ↥(factor u ⁻¹' {a}) ≃ ↥(factor u ⁻¹' {b}) := by
  let β := γ.map hp.continuous
  let C := projection_cover hp u
  let tr := fiberTransport C (Path.Homotopic.Quotient.mk β)
  let S : ↥(factor u ⁻¹' {a})→↥(projection u ⁻¹' {P a}) :=
    fun z=>⟨z.val,congrArg P z.2⟩
  let T : ↥(factor u ⁻¹' {b})→↥(projection u ⁻¹' {P b}) :=
    fun z=>⟨z.val,congrArg P z.2⟩
  have forward (z : factor u ⁻¹' {a}) : factor u (tr (S z))=b := by
    let w := S z
    let Γ := C.liftPath β.toContinuousMap w.val (β.source.trans w.2.symm)
    have hΓ0 : Γ 0=z.val := C.liftPath_zero _ _ _
    have hΓ1 : Γ 1=(tr w).val := (C.coe_monodromy_mk β w).symm
    have he := hp.eq_of_comp_eq ((factor_cont u).comp Γ.continuous) γ.continuous
      (funext fun t=>congrFun (C.liftPath_lifts β.toContinuousMap w.val (β.source.trans w.2.symm)) t)
      0 (by change factor u (Γ 0)=γ 0;rw [hΓ0,γ.source];exact z.2)
    rw [←hΓ1]
    exact (congrFun he 1).trans γ.target
  have backward (z : factor u ⁻¹' {b}) : factor u (tr.symm (T z))=a := by
    let w := T z
    let Γ := C.liftPath β.symm.toContinuousMap w.val (β.symm.source.trans w.2.symm)
    have hΓ0 : Γ 0=z.val := C.liftPath_zero _ _ _
    have hΓ1 : Γ 1=(tr.symm w).val := by
      rw [fiberTransport_symm_apply]
      exact (C.coe_monodromy_mk β.symm w).symm
    have he := hp.eq_of_comp_eq ((factor_cont u).comp Γ.continuous) γ.symm.continuous
      (funext fun t=>congrFun (C.liftPath_lifts β.symm.toContinuousMap w.val (β.symm.source.trans w.2.symm)) t)
      0 (by change factor u (Γ 0)=γ.symm 0;rw [hΓ0,γ.symm.source];exact z.2)
    rw [←hΓ1]
    exact (congrFun he 1).trans γ.symm.target
  refine ⟨fun z=>⟨(tr (S z)).val,forward z⟩,fun z=>⟨(tr.symm (T z)).val,backward z⟩,?_,?_⟩
  · intro z
    apply Subtype.ext
    change (tr.symm (tr (S z))).val=z.val
    rw [tr.symm_apply_apply]
  · intro z
    apply Subtype.ext
    change (tr (tr.symm (T z))).val=z.val
    rw [tr.apply_symm_apply]

/-- Base regular covering fiber identified with global monodromy,
and factor coordinate zero with its action on the chosen base sheet. -/
def baseRegEquiv : G hp (x₀:=x₀) ≃ ↥(projection u ⁻¹' {x₀}) :=
  (fiberLabel hp u).trans (regularComponentFiberEquiv (baseFrame u)).symm

theorem baseRegEquiv_factor (g : G hp (x₀:=x₀)) :
    factor u (baseRegEquiv hp u g)=((g.val (u 0)):E) :=
  fiberLabel_coord hp u g 0

/-- The actual marked factor fiber consists precisely of stabilizer
elements, as opposed to a postulated global sheet multiplicity. -/
def markedFactorEquiv :
    MulAction.stabilizer (G hp (x₀:=x₀)) (u 0) ≃ ↥(factor u ⁻¹' {(u 0:E)}) := by
  let e := baseRegEquiv hp u
  refine ⟨fun g=>⟨(e g.val).val,?_⟩,fun z=>⟨e.symm ⟨z.val,congrArg P z.2 |>.trans (u 0).property⟩,?_⟩,?_,?_⟩
  · change factor u (e g.val).val=(u 0:E)
    rw [baseRegEquiv_factor]
    exact congrArg Subtype.val g.property
  · change _ • u 0=u 0
    apply Subtype.ext
    let z' : projection u ⁻¹' {x₀} := ⟨z.val,(congrArg P z.2).trans (u 0).property⟩
    change ((e.symm z').val (u 0):E)=(u 0:E)
    rw [←baseRegEquiv_factor hp u (e.symm z')]
    change factor u (e (e.symm z')).val=(u 0:E)
    rw [e.apply_symm_apply]
    exact z.2
  · intro g
    apply Subtype.ext
    change e.symm (e g.val)=g.val
    rw [e.symm_apply_apply]
  · intro z
    apply Subtype.ext
    change (e (e.symm ⟨z.val,_⟩)).val=z.val
    rw [e.apply_symm_apply]

/-- Exactly the actual factor multiplicity on every original
physical regular sheet. -/
theorem factor_degree [PathConnectedSpace E] (z : E) :
    Nat.card (factor u ⁻¹' {z})=Nat.card (MulAction.stabilizer (G hp (x₀:=x₀)) (u 0)) := by
  let γ := PathConnectedSpace.somePath (u 0:E) z
  exact (Nat.card_congr (factorTransport hp u γ)).symm.trans
    (Nat.card_congr (markedFactorEquiv hp u)).symm

include hp in
/-- Actual factor lifts of the same path with the same initial point
are unique, by uniqueness on the physical regular covering. -/
theorem factor_lift_unique {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    {f g : I→↥(Regular u)} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t,factor u (f t)=factor u (g t)) (t₀ : I) (h₀ : f t₀=g t₀) :
    f=g :=
  (projection_cover hp u).eq_of_comp_eq hf hg (funext fun t=>congrArg P (he t)) t₀ h₀

/-- Exact multiplicative source degree identity, using actual global
monodromy transitivity and the actual marked factor stabilizer. -/
theorem actual_factor_degree_product [PathConnectedSpace E] (z : E) :
    Nat.card (factor u ⁻¹' {z}) * Nat.card (P ⁻¹' {x₀})=Nat.card (G hp (x₀:=x₀)) := by
  have ho : MulAction.orbit (G hp (x₀:=x₀)) (u 0)=univ := by
    apply eq_univ_of_forall
    intro y
    let J := PathConnectedSpace.joined (u 0:E) (y:E)
    have hj : JoinedIn (P ⁻¹' (univ : Set X)) (u 0:E) (y:E) :=
      ⟨J.somePath,fun _=>mem_univ _⟩
    obtain ⟨γ,-,hγ⟩ := (actual_local_loop_iff_joinedIn hp).2 hj
    let h := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    exact MulAction.mem_orbit_iff.2 ⟨⟨hp.monodromyPerm x₀ h,⟨h,rfl⟩⟩,hγ⟩
  have horb : Nat.card (MulAction.orbit (G hp (x₀:=x₀)) (u 0))=Nat.card (P ⁻¹' {x₀}) := by
    rw [ho,Nat.card_univ]
  rw [factor_degree hp u z,←horb,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (G hp (x₀:=x₀)) (u 0)),Nat.mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

end
end GeneralMultibrot.PrimitiveActualGaloisFactor


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
