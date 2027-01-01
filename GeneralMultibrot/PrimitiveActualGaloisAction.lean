/-
SPDX-License-Identifier: Apache-2.0
The actual connected regular frame covering carries the genuine
full global monodromy group as its deck action. The action is
reordering of a true physical frame; its right-translation convention
on the marked fiber agrees with the source primitive retained proof.
-/
module
public import GeneralMultibrot.GaloisFrameCover

@[expose] public section
open Set Function Topology Filter
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.ActualMonodromyQA
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualGaloisAction
noncomputable section
set_option maxHeartbeats 3000000

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
variable {P : E→X} (hp : IsCoveringMap P) {x₀ : X} {m : ℕ}

variable (u : Fin (m+1) ≃ ↥(P ⁻¹' {x₀}))
def baseFrame : ↥(frameProjection P m ⁻¹' {x₀}) :=
  (frameFiberEquiv x₀).symm ⟨u,u.injective⟩

abbrev G := monodromyGroup hp x₀
abbrev Regular := pathComponent (baseFrame u : Frame P m)

theorem baseFull : Surjective (frameFiberEquiv x₀ (baseFrame u)).1 := by
  change Surjective ((frameFiberEquiv x₀) ((frameFiberEquiv x₀).symm ⟨u,u.injective⟩)).val
  rw [Equiv.apply_symm_apply]
  exact u.surjective

/-- Index reordering realizing the inverse permutation on marked
physical sheet labels, as required for a left deck action. -/
def reorder (σ : G hp (x₀:=x₀)) : Equiv.Perm (Fin (m+1)) :=
  u.trans ((σ.val.symm).trans u.symm)

theorem reorder_apply (σ : G hp (x₀:=x₀)) (j : Fin (m+1)) :
    u (reorder hp u σ j)=σ.val.symm (u j) := by simp [reorder]

/-- The genuine fiber of the chosen regular component is identified
with actual monodromy, via explicit pointwise physical labels. -/
def fiberLabel := regularFrameFiberEquivMonodromy hp (baseFrame u) (baseFull u)

theorem fiberLabel_coord (σ : G hp (x₀:=x₀)) (j : Fin (m+1)) :
    ((fiberLabel hp u σ).val.val).val j = (σ.val (u j):E) := by
  change (((frameFiberEquiv x₀).symm (actOnLabels σ.val (frameFiberEquiv x₀ (baseFrame u)))).val).val j=_
  unfold baseFrame
  rw [Equiv.apply_symm_apply]
  rfl

theorem reorder_base_joined (σ : G hp (x₀:=x₀)) :
    permuteFrame (p:=P) (reorder hp u σ) (baseFrame u)∈Regular u := by
  let g := fiberLabel hp u σ⁻¹
  have he : permuteFrame (p:=P) (reorder hp u σ) (baseFrame u)=(g.val:Frame P m) := by
    apply Subtype.ext
    funext j
    change (baseFrame u).val.val (reorder hp u σ j)=g.val.val.val j
    rw [show g.val.val.val j=(σ⁻¹ : G hp).val (u j) from fiberLabel_coord hp u σ⁻¹ j]
    change ((u (reorder hp u σ j)):E) = _
    rw [reorder_apply hp u σ j]
    rfl
  rw [he]
  exact g.property

/-- Actual component-preserving deck homeomorphism for every genuine
global monodromy element. -/
def deck (σ : G hp (x₀:=x₀)) : Regular u ≃ₜ Regular u :=
  restrictToPathComponent (framePermutationHomeomorph (reorder hp u σ))
    (Joined.refl _) (reorder_base_joined hp u σ)

theorem deck_projection (σ : G hp (x₀:=x₀)) (z : Regular u) :
    frameProjection P m (deck hp u σ z)=frameProjection P m z :=
  permuteFrame_projection _ _

theorem deck_one (z : Regular u) : deck hp u 1 z=z := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change z.val.val (reorder hp u 1 j)=z.val.val j
  have he : reorder hp u 1 j=j := by apply u.injective;rw [reorder_apply];rfl
  rw [he]

theorem deck_mul (σ η : G hp (x₀:=x₀)) (z : Regular u) :
    deck hp u (σ*η) z=deck hp u σ (deck hp u η z) := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change z.val.val (reorder hp u (σ*η) j) =
    z.val.val (reorder hp u η (reorder hp u σ j))
  apply congrArg z.val.val
  apply u.injective
  rw [reorder_apply,reorder_apply,reorder_apply]
  change (σ.val*η.val).symm (u j)=η.val.symm (σ.val.symm (u j))
  rfl

/-- Left action by actual deck homeomorphisms, not an asserted
permutation action on an abstract covering surface. -/
def actualDeckAction : MulAction (G hp (x₀:=x₀)) (Regular u) where
  smul σ z := deck hp u σ z
  one_smul := deck_one hp u
  mul_smul := deck_mul hp u

/-- The right-translation convention on the true marked regular fiber
is exactly g↦g σ⁻¹. -/
theorem deck_marked_fiber (σ g : G hp (x₀:=x₀)) :
    deck hp u σ ⟨(fiberLabel hp u g).val.val,(fiberLabel hp u g).property⟩ =
      ⟨(fiberLabel hp u (g*σ⁻¹)).val.val,(fiberLabel hp u (g*σ⁻¹)).property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (fiberLabel hp u g).val.val.val (reorder hp u σ j)=
    (fiberLabel hp u (g*σ⁻¹)).val.val.val j
  rw [fiberLabel_coord,fiberLabel_coord,reorder_apply]
  rfl

/-- Every true regular frame fiber is transitive under this exact
global monodromy action (not merely some group of deck maps). -/
theorem actual_deck_transitive [∀ x : X,Finite (P ⁻¹' {x})]
    (hcard : ∀ x : X,Nat.card (P ⁻¹' {x})=m+1)
    (a b : Regular u) (he : frameProjection P m a=frameProjection P m b) :
    ∃ σ : G hp (x₀:=x₀),deck hp u σ a=b := by
  let x := frameProjection P m a
  let aa : frameProjection P m ⁻¹' {x} := ⟨a,rfl⟩
  let bb : frameProjection P m ⁻¹' {x} := ⟨b,he.symm⟩
  letI : Fintype (P ⁻¹' {x}) := Fintype.ofFinite _
  have hc : Fintype.card (P ⁻¹' {x})=m+1 := by simpa [Nat.card_eq_fintype_card] using hcard x
  have hFull (r : frameProjection P m ⁻¹' {x}) : Surjective (frameFiberEquiv x r).1 :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(frameFiberEquiv x r).2,by simpa using hc.symm⟩).2
  obtain ⟨sig,hsig⟩ := full_frames_reorder aa bb (hFull aa) (hFull bb)
  let H := framePermutationHomeomorph (p:=P) sig
  have hHb : H a.val∈Regular u := by
    change permuteFrame sig a.val∈Regular u
    rw [show permuteFrame sig a.val=b.val from hsig]
    exact b.property
  have hH := homeomorph_maps_pathComponent H a.property hHb
  let q : regularFrameFiber (baseFrame u) :=
    ⟨⟨H (baseFrame u : Frame P m),(permuteFrame_projection sig _).trans (baseFrame u).property⟩,hH (Joined.refl _)⟩
  let g := (fiberLabel hp u).symm q
  have hg := (fiberLabel hp u).apply_symm_apply q
  have hsigEq : sig=reorder hp u g⁻¹ := by
    apply Equiv.ext
    intro j
    apply u.injective
    have hcoord := congrArg (fun r : regularFrameFiber (baseFrame u)=>r.val.val.val j) hg
    rw [fiberLabel_coord] at hcoord
    change (g.val (u j):E) = ((u (sig j)):E) at hcoord
    rw [reorder_apply]
    apply Subtype.ext
    exact hcoord.symm
  refine ⟨g⁻¹,Subtype.ext ?_⟩
  change permuteFrame (p:=P) (reorder hp u g⁻¹) a.val=b.val
  rw [←hsigEq]
  exact hsig

end
end GeneralMultibrot.PrimitiveActualGaloisAction
