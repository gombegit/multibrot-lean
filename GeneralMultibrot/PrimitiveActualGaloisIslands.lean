/-
SPDX-License-Identifier: Apache-2.0
Physical regular-cover island labels over a local open region, with
exact source left-coset geometry in the one actual global group.
All monodromy and deck transports are the true covering lifts.
-/
module
public import GeneralMultibrot.PrimitiveActualGaloisFactor
public import GeneralMultibrot.PrimitiveActualLocalMonodromy

@[expose] public section
open Set Function Topology Filter
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualLocalMonodromy GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualGaloisIslands
noncomputable section
set_option maxHeartbeats 3000000

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
variable {P : E→X} (hp : IsCoveringMap P) {x₀ : X} {m : ℕ}
variable (u : Fin (m+1) ≃ ↥(P ⁻¹' {x₀}))
local notation "CP" => projection_cover hp u

/-- Actual coordinate of a physical regular frame in its original
physical sheet fiber. -/
def coordinate {x : X} (a : projection u ⁻¹' {x}) (i : Fin (m+1)) : P ⁻¹' {x} :=
  ⟨a.val.val.val i,(a.val.val.2.2 i).trans a.2⟩

theorem coordinate_inj {x : X} {a b : projection u ⁻¹' {x}}
    (he : ∀ i,coordinate u a i=coordinate u b i) : a=b := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun i=>congrArg Subtype.val (he i)

/-- For every physical path class, regular frame transport is exact
coordinatewise transport on the original covering. -/
theorem coordinate_transport {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : projection u ⁻¹' {x}) (i : Fin (m+1)) :
    coordinate u (fiberTransport CP γ a) i=fiberTransport hp γ (coordinate u a i) := by
  obtain ⟨γ⟩ := γ
  apply Subtype.ext
  let Γ := (CP).liftPath γ.toContinuousMap a.val (γ.source.trans a.2.symm)
  let Γi : C(unitInterval,E) :=
    ⟨fun t=>(Γ t).val.val i,((frame_eval_cont i).comp continuous_subtype_val).comp Γ.continuous⟩
  have hΓi : P ∘ Γi =γ := funext fun t=>
    ((Γ t).val.2.2 i).trans (congrFun ((CP).liftPath_lifts γ.toContinuousMap a.val (γ.source.trans a.2.symm)) t)
  have hΓi0 : Γi 0=(coordinate u a i:E) := by
    change (Γ 0).val.val i=a.val.val.val i
    rw [(CP).liftPath_zero]
  have hE := hp.monodromy_eq_apply_one (γ:=γ) (Γ:=Γi) hΓi hΓi0
  have hF := congrArg (fun z : ↥(Regular u)=>z.val.val i) ((CP).coe_monodromy_mk γ a)
  exact hF.trans hE.symm

theorem coordinate_base (g : G hp (x₀:=x₀)) (i : Fin (m+1)) :
    coordinate u (baseRegEquiv hp u g) i=g.val (u i) :=
  Subtype.ext (fiberLabel_coord hp u g i)

variable {C : Set X} (x : C) (γ : Path.Homotopic.Quotient x₀ (x:X))

/-- Transport a genuine regular group label to the selected physical
local fiber. The inverse of actual backward transport is used to
match the precise convention of the local transported subgroup. -/
def localFrame (g : G hp (x₀:=x₀)) : projection u ⁻¹' {(x:X)} :=
  (fiberTransport CP γ.symm).symm (baseRegEquiv hp u g)

theorem coordinate_localFrame (g : G hp (x₀:=x₀)) (i : Fin (m+1)) :
    coordinate u (localFrame hp u x γ g) i=
      (fiberTransport hp γ.symm).symm (g.val (u i)) := by
  apply (fiberTransport hp γ.symm).injective
  rw [Equiv.apply_symm_apply,←coordinate_transport hp u γ.symm]
  change coordinate u ((fiberTransport CP γ.symm) ((fiberTransport CP γ.symm).symm (baseRegEquiv hp u g))) i=_
  rw [Equiv.apply_symm_apply,coordinate_base]

/-- A local loop on the true base acts by its exact local original
permutation on every underlying physical sheet coordinate. -/
theorem galois_local_path_iff (g g' : G hp (x₀:=x₀)) :
    JoinedIn (projection u ⁻¹' C) (localFrame hp u x γ g).val (localFrame hp u x γ g').val ↔
      ∃ h∈commonLocal hp x γ, g'.val=h*g.val := by
  let e := fiberTransport hp γ.symm
  constructor
  · intro hj
    obtain ⟨α,hα,hEnd⟩ := (actual_local_loop_iff_joinedIn CP).2 hj
    let A : Path x x :=
      ⟨⟨fun t=>⟨α t,hα t⟩,α.continuous.subtype_mk _⟩,Subtype.ext α.source,Subtype.ext α.target⟩
    let β := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk A)
    let k := (hp.monodromyPerm (x:X)).comp (FundamentalGroup.map ⟨Subtype.val,continuous_subtype_val⟩ x) β
    have hk : k∈localMonodromy hp x := ⟨β,rfl⟩
    have hPath : A.map continuous_subtype_val=α := by ext t;rfl
    have hkAct (a : P ⁻¹' {(x:X)}) : k a=fiberTransport hp (Path.Homotopic.Quotient.mk α) a := by
      change hp.monodromy (Path.Homotopic.Quotient.mk (A.map continuous_subtype_val)) a=_
      rw [hPath]
      rfl
    refine ⟨e.permCongrHom k,⟨k,hk,rfl⟩,?_⟩
    apply Equiv.ext
    intro s
    obtain ⟨i,hi⟩ := u.surjective s
    rw [←hi]
    have hCoord := congrArg (fun a : projection u ⁻¹' {(x:X)}=>coordinate u a i) hEnd
    change coordinate u (fiberTransport CP (.mk α) (localFrame hp u x γ g)) i=
      coordinate u (localFrame hp u x γ g') i at hCoord
    rw [coordinate_transport hp u,coordinate_localFrame hp u x γ,coordinate_localFrame hp u x γ,←hkAct] at hCoord
    have he := congrArg e hCoord
    rw [Equiv.apply_symm_apply] at he
    exact he.symm
  · rintro ⟨h,⟨k,hk,rfl⟩,hEq⟩
    obtain ⟨β,hβ⟩ := hk
    let A : Path x x := Quotient.out β.toPath
    have hRep : Path.Homotopic.Quotient.mk A=β.toPath := Quotient.out_eq _
    have hβ' : β=FundamentalGroup.fromPath (.mk A) := by rw [hRep]
    let α := A.map continuous_subtype_val
    have hkAct (a : P ⁻¹' {(x:X)}) : k a=fiberTransport hp (Path.Homotopic.Quotient.mk α) a := by
      rw [←hβ,hβ']
      rfl
    apply (actual_local_loop_iff_joinedIn CP).1
    refine ⟨α,fun t=>(A t).2,?_⟩
    apply coordinate_inj u
    intro i
    change coordinate u (fiberTransport CP (.mk α) (localFrame hp u x γ g)) i=
      coordinate u (localFrame hp u x γ g') i
    rw [coordinate_transport hp u,coordinate_localFrame hp u x γ,coordinate_localFrame hp u x γ,←hkAct]
    apply e.injective
    rw [Equiv.apply_symm_apply]
    have hh := congrFun (congrArg Equiv.toFun hEq) (u i)
    exact hh.symm

/-- Actual physical connected local regular island, on the actual
unbranched Galois cover (the finitely removed branch points are not
silently identified). -/
def island (g : G hp (x₀:=x₀)) : Set (Regular u) :=
  connectedComponentIn (projection u ⁻¹' C) (localFrame hp u x γ g).val

/-- Physical island equality is the exact left coset condition used
by the primitive retained-walk Cover.isl_eq field. -/
theorem actual_island_eq (hC : IsOpen C) (g g' : G hp (x₀:=x₀)) :
    island hp u x γ g=island hp u x γ g' ↔
      ∃ h∈commonLocal hp x γ,g'.val=h*g.val := by
  letI : LocallyPathConnectedSpace (Regular u) := (CP).isLocalHomeomorph.locallyPathConnectedSpace
  let R := projection u ⁻¹' C
  let a := (localFrame hp u x γ g).val
  let b := (localFrame hp u x γ g').val
  have ha : a∈R := by change projection u a∈C;rw [(localFrame hp u x γ g).2];exact x.2
  have hb : b∈R := by change projection u b∈C;rw [(localFrame hp u x γ g').2];exact x.2
  rw [←galois_local_path_iff hp u x γ g g']
  constructor
  · intro he
    have hm : b∈connectedComponentIn R a := by
      change b∈island hp u x γ g
      rw [he]
      exact mem_connectedComponentIn hb
    have ho : IsOpen (connectedComponentIn R a) := ((hC.preimage (CP).continuous)).connectedComponentIn
    have hP := ho.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr ha)
    exact (hP.joinedIn _ (mem_connectedComponentIn ha) _ hm).mono (connectedComponentIn_subset _ _)
  · intro h
    have hm : b∈connectedComponentIn R a :=
      ((isPathConnected_pathComponentIn ha).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self ha) pathComponentIn_subset) h
    exact connectedComponentIn_eq hm

end
end GeneralMultibrot.PrimitiveActualGaloisIslands


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
