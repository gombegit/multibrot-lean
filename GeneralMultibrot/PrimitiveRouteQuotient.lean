/-
SPDX-License-Identifier: Apache-2.0
Genuine terminal homotopy quotient on a physical regular surface with
actual marked islands, with its actual endpoint target, reversal and
deck transport. It instantiates PrimitiveRouteCrossingBridge's
terminal-class interface on real proper arcs.
-/
module
public import GeneralMultibrot.PrimitiveRouteCrossingBridge

@[expose] public section
open Set Topology Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.PrimitiveRouteCrossingBridge
open scoped Classical
namespace GeneralMultibrot.PrimitiveRouteQuotient
noncomputable section
set_option maxHeartbeats 3000000

variable {X Isl : Type} [TopologicalSpace X] [T2Space X] (A : Arch X Isl)

/-- Equality or actual proper sliding-end homotopy gives the genuine
class relation. Identity also allows arbitrary degenerate path labels;
on actual proper terminal arcs this is precisely their homotopy. -/
def arcSetoid : Setoid (unitInterval→X) where
  r a b := a=b∨Seq A a b
  iseqv := {
    refl := fun _=>.inl rfl
    symm := by rintro a b (rfl|h);exact .inl rfl;exact .inr h.symm
    trans := by
      rintro a b c (rfl|h) (rfl|h')
      · exact .inl rfl
      · exact .inr h'
      · exact .inr h
      · exact .inr (h.trans h') }

abbrev ArcClass := Quotient (arcSetoid A)

def cls (a : unitInterval→X) : ArcClass A := Quotient.mk (arcSetoid A) a

lemma cls_of_Seq {a b : unitInterval→X} (h : Seq A a b) : cls A a=cls A b :=
  Quotient.sound (.inr h)

def reversal : ArcClass A→ArcClass A :=
  Quotient.map (fun a=>a ∘ unitInterval.symm) (by rintro a b (rfl|h);exact .inl rfl;exact .inr h.flip)

/-- A physical point's target island is actual membership, whenever
there is one. The Arch disjointness ensures it is independent of choice. -/
def pointIsland (x : X) : Option Isl := if h : ∃ I,x∈A.isle I then some h.choose else none

lemma pointIsland_eq {I : Isl} {x : X} (hx : x∈A.isle I) : pointIsland A x=some I := by
  unfold pointIsland
  rw [dif_pos ⟨I,hx⟩]
  congr 1
  exact A.disj _ _ _ (Exists.choose_spec (⟨I,hx⟩ : ∃ J,x∈A.isle J)) hx

lemma pointIsland_none {x : X} (h : ¬∃ I,x∈A.isle I) : pointIsland A x=none := dif_neg h

def target : ArcClass A→Option Isl :=
  Quotient.lift (fun a=>pointIsland A (a 1)) (by
    rintro a b (rfl|⟨J,J',H⟩)
    · rfl
    · obtain ⟨ha,hb⟩ := Sys.Hom.ends H
      rw [pointIsland_eq A ha.2,pointIsland_eq A hb.2])

variable {σ : X≃ₜ X} {τ : Isl≃Isl} (Y : Sym A σ τ)
include Y in
def translate : ArcClass A→ArcClass A :=
  Quotient.map (fun a=>σ ∘ a) (by rintro a b (rfl|h);exact .inl rfl;exact .inr (Y.seq h))

include Y in
lemma pointIsland_translate (x : X) :
    pointIsland A (σ x)=(pointIsland A x).map τ := by
  by_cases h : ∃ I,x∈A.isle I
  · obtain ⟨I,hI⟩ := h
    rw [pointIsland_eq A hI,pointIsland_eq A ((Y.isle I x).2 hI)]
    rfl
  · have hσ : ¬∃ I,σ x∈A.isle I := by
      rintro ⟨I,hI⟩
      obtain ⟨J,rfl⟩ := τ.surjective I
      exact h ⟨J,(Y.isle J x).1 hI⟩
    rw [pointIsland_none A h,pointIsland_none A hσ]
    rfl

include Y in
lemma target_translate (a : ArcClass A) :
    target A (translate A Y a)=(target A a).map τ := by
  induction a using Quotient.inductionOn with
  | _ a =>
    exact pointIsland_translate A Y (a 1)

section Labeling
variable [SecondCountableTopology X] {Λ : Type} (Z : Sys A Λ)

/-- Cut of the actual physical path, not an abstract segment tag. -/
def actualLabel (ℓ : Λ) (n : ℕ) : ArcClass A := cls A (cut (Z.γ ℓ) (Z.c ℓ n) (Z.d ℓ n))

include Y in
/-- The actual quotient gives every orientation, actual deck class and
terminal target needed for the checked route-label crossing theorem. -/
def actualTerminalLabels : TerminalLabels (USeg:=ArcClass A) Z (σ:=σ) (τ:=τ) where
  cls := cls A
  label := actualLabel A Z
  target := target A
  act := translate A Y
  rev := reversal A
  cls_hom _ _ h := cls_of_Seq A h
  cls_act _ := rfl
  cls_rev _ := rfl
  label_term _ _ _ _ := rfl
  target_term ℓ j hH hj := by
    have w := hH.wk hj
    obtain ⟨I,hv,hI⟩ := w.at_d w.pos le_rfl
    change pointIsland A (cut (Z.γ ℓ) (Z.c ℓ (Z.M ℓ j-1)) (Z.d ℓ (Z.M ℓ j-1)) 1)=Z.v ℓ (Z.M ℓ j)
    rw [cut_one,pointIsland_eq A hI,hv]
  target_act s := target_translate A Y s

end Labeling
end
end GeneralMultibrot.PrimitiveRouteQuotient
