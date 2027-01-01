/-
SPDX-License-Identifier: Apache-2.0
Connection between the actual checked marked-route crossing theorem
and the exact terminal-label/trace conclusion of PrimitiveWalkLossB.
It uses genuine route homotopy classes, not a new crossing hypothesis.
-/
module
public import GeneralMultibrot.RouteOrderVerified
public import GeneralMultibrot.PrimitiveWalkLossB

@[expose] public section
open Set Function Topology
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.RouteFirstHits
open scoped Classical
namespace GeneralMultibrot.PrimitiveRouteCrossingBridge
noncomputable section
set_option maxHeartbeats 3000000

variable {X Isl Λ USeg : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable {A : Arch X Isl} (Z : Sys A Λ) (B : Rim A)

/-- Directly derive a flanked bundle from equality of the genuine
prefix and terminal classes, rather than assuming the bundles. The
strict start-coordinate inequalities ensure the three labels differ. -/
theorem route_flanks_of_classes {k : ℕ} (hk : 1≤k) {f g₁ g₂ : Λ}
    (hp : ∀ j,1≤j→j≤k→Z.pcls B j g₁=Z.pcls B j f∧Z.pcls B j g₂=Z.pcls B j f)
    (hl : Z.lcls B k g₁=Z.lcls B k f∧Z.lcls B k g₂=Z.lcls B k f)
    (h1 : Z.coord B g₁<Z.coord B f) (h2 : Z.coord B f<Z.coord B g₂) : Z.Fl B k f g₁ g₂ := by
  have hne₁ : g₁≠f := fun h=>by rw [h] at h1;exact lt_irrefl _ h1
  have hne₂ : g₂≠f := fun h=>by rw [h] at h2;exact lt_irrefl _ h2
  have hne₁₂ : g₁≠g₂ := fun h=>by rw [h] at h1;exact lt_asymm h1 h2
  have hP₁ : Z.PRel B k g₁ f := ((Z.pcls_eq B).1 (hp k hk le_rfl).1).resolve_left hne₁
  refine ⟨fun j hj hjk=>?_,((Z.lcls_eq B).1 hl.1).resolve_left hne₁,
    ((Z.lcls_eq B).1 hl.2).resolve_left hne₂,hP₁.same,h1,h2⟩
  exact ((Z.pcls_eq B).1 ((hp j hj hjk).1.trans (hp j hj hjk).2.symm)).resolve_left hne₁₂

variable {σ : X≃ₜ X} {τ : Isl≃Isl} (Y : Sym A σ τ)

/-- The actual quotient-label interface. 'cls' records ordinary proper
homotopy in the real exterior with endpoints sliding on their islands.
The source's 'useg' must be this label of the actual cut path.
No crossing conclusion appears in these fields. -/
structure TerminalLabels where
  cls : (unitInterval→X)→USeg
  label : Λ→ℕ→USeg
  target : USeg→Option Isl
  act : USeg→USeg
  rev : USeg→USeg
  cls_hom : ∀ a b,Seq A a b→cls a=cls b
  cls_act : ∀ a,cls (σ ∘ a)=act (cls a)
  cls_rev : ∀ a,cls (a ∘ unitInterval.symm)=rev (cls a)
  label_term : ∀ ℓ j,Z.Hits ℓ j→1≤j→label ℓ (Z.M ℓ j-1)=cls (Z.term ℓ j)
  target_term : ∀ ℓ j,Z.Hits ℓ j→1≤j→target (label ℓ (Z.M ℓ j-1))=Z.v ℓ (Z.M ℓ j)
  target_act : ∀ s,target (act s)=(target s).map τ

include Y in
/-- Exact source crossing/trace implication on the actual terminal
labels, derived using the already verified marked rectangles,
first-hit bundles and physical topological crossings. -/
theorem actual_route_label_crossing (hX : GeneralMultibrot.PlaneUniversalCover.PlaneCov X)
    (Q : TerminalLabels (USeg:=USeg) Z (σ:=σ) (τ:=τ)) {k : ℕ} (hk : 1≤k)
    {f g₁ g₂ f' g₁' g₂' : Λ}
    (hp : ∀ j,1≤j→j≤k→Z.pcls B j g₁=Z.pcls B j f∧Z.pcls B j g₂=Z.pcls B j f)
    (hl : Z.lcls B k g₁=Z.lcls B k f∧Z.lcls B k g₂=Z.lcls B k f)
    (hp' : ∀ j,1≤j→j≤k→Z.pcls B j g₁'=Z.pcls B j f'∧Z.pcls B j g₂'=Z.pcls B j f')
    (hl' : Z.lcls B k g₁'=Z.lcls B k f'∧Z.lcls B k g₂'=Z.lcls B k f')
    (h1 : Z.coord B g₁<Z.coord B f) (h2 : Z.coord B f<Z.coord B g₂)
    (h1' : Z.coord B g₁'<Z.coord B f') (h2' : Z.coord B f'<Z.coord B g₂')
    (hd : ∀ g∈({g₁,g₂}:Set Λ),∀ g'∈({g₁',g₂'}:Set Λ),∀ y∈Z.dom g,∀ y'∈Z.dom g',Z.γ g y≠σ (Z.γ g' y'))
    (hm : ∃ y∈Ioo (Z.c f (Z.M f k-1)) (Z.d f (Z.M f k-1)),
      ∃ y'∈Ioo (Z.c f' (Z.M f' k-1)) (Z.d f' (Z.M f' k-1)),Z.γ f y=σ (Z.γ f' y')) :
    (Q.label f (Z.M f k-1)=Q.act (Q.label f' (Z.M f' k-1)) ∨
     Q.label f (Z.M f k-1)=Q.rev (Q.act (Q.label f' (Z.M f' k-1)))) ∧
    (Q.label f (Z.M f k-1)=Q.act (Q.label f' (Z.M f' k-1)) →
      (∃ g'∈({g₁',g₂'}:Set Λ),Trace (fun n=>(Z.v g' n).map τ) (Z.v g₁ 0)
        (fun j=>Z.v g₁ (Z.M g₁ j)) k)∨
      ∃ g∈({g₁,g₂}:Set Λ),Trace (Z.v g) ((Z.v g₁' 0).map τ)
        (fun j=>(Z.v g₁' (Z.M g₁' j)).map τ) k) := by
  have H := route_flanks_of_classes Z B hk hp hl h1 h2
  have H' := route_flanks_of_classes Z B hk hp' hl' h1' h2'
  have hHit : Z.Hits f k := H.2.1.2.1
  have hHit' : Z.Hits f' k := H'.2.1.2.1
  obtain ⟨hCross,hTrace⟩ := Sys.crossing (Z:=Z) (B:=B) rectFact_checked hX Y hk H H' hd hm
  refine ⟨?_,?_⟩
  · rw [Q.label_term f k hHit hk,Q.label_term f' k hHit' hk]
    rcases hCross with h|h
    · exact .inl ((Q.cls_hom _ _ h).trans (Q.cls_act _))
    · exact .inr ((Q.cls_hom _ _ h).trans ((Q.cls_rev _).trans (congrArg Q.rev (Q.cls_act _))))
  · intro he
    apply hTrace
    rw [←Q.target_term f k hHit hk,←Q.target_term f' k hHit' hk,he,Q.target_act]

end
end GeneralMultibrot.PrimitiveRouteCrossingBridge
