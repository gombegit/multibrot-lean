/-
Private general-degree Multibrot proper homotopy rectangle lift.
Geometric context: Kahn–Lyubich Annals 169 (2009), Lemma 2.1; Kurik
MLC/RectFact.lean (the sliding-end and square-lift step), Apache-2.0.
A physical path homotopy with ends sliding on prescribed boundary arcs
lifts to the actual universal covering. No deck relabeling of separate
sides is permitted; each lifted side/corner is selected from one square.
-/
module
public import GeneralMultibrot.LiftedRectangleDisk

@[expose] public section

open Set Filter Topology Complex Function Metric
open scoped unitInterval

noncomputable section
namespace GeneralMultibrot.RectangleHomotopyLift

local instance : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
local instance : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

abbrev Square := unitInterval × unitInterval

def squareInterior : Set Square := Ioo 0 1 ×ˢ Ioo 0 1

def squareBoundary : Set Square := squareInteriorᶜ

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {p : E → Y}

/-- Lift the entire actual homotopy square with a prescribed basepoint.
This uses simply connectedness of the square, not separate path lifts
whose deck shifts could be inconsistent. -/
theorem square_lift (hp : IsCoveringMap p) (H : C(Square,Y))
    (z₀ : Square) (e₀ : E) (h0 : p e₀ = H z₀) :
    ∃ L : C(Square,E), p ∘ L = H ∧ L z₀ = e₀ := by
  obtain ⟨L,⟨hL0,hL⟩,-⟩ := hp.existsUnique_continuousMap_lifts H z₀ e₀ h0
  exact ⟨L,hL,hL0⟩

/-- Actual existing lift of the first path is the first side of that
square, once the two starting points coincide. -/
theorem square_lift_first_side (hp : IsCoveringMap p) {H : C(Square,Y)}
    {L : C(Square,E)} (hL : p ∘ L = H) {a : C(unitInterval,E)}
    (ha : ∀ t, p (a t) = H (0,t)) (h0 : a 0 = L (0,0)) :
    ∀ t, L (0,t) = a t := by
  have he := hp.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) a.continuous
    (funext fun t => (congrFun hL (0,t)).trans (ha t).symm) 0 h0.symm
  exact congrFun he

/-- If the physical homotopy boundary is injective, its single coherent
lift has injective boundary. This is the actual lifted rectangle marking,
not a combinatorial condition on uncoupled curves. -/
theorem square_lift_boundary_injective (H : C(Square,Y)) (L : C(Square,E))
    (hL : p ∘ L = H) (hH : InjOn H squareBoundary) :
    InjOn L squareBoundary := by
  intro x hx y hy he
  exact hH hx hy (by
    rw [← hL,Function.comp_apply,Function.comp_apply,he])

/-- A boundary path ending at a particular lifted boundary interval must
remain in that very interval if its physical parameter lies in the
interval and its start matches. This is the actual sliding-end lemma,
expressed with a continuous real boundary parametrization. -/
theorem slide_on_same_interval (hp : IsCoveringMap p)
    (γ : C(unitInterval,Y)) (L : C(unitInterval,E))
    (hL : p ∘ L = γ)
    (u : C(unitInterval,ℝ)) (β : C(ℝ,E))
    (hγ : ∀ t, p (β (u t)) = γ t) (h0 : L 0 = β (u 0)) :
    ∀ t, L t = β (u t) := by
  have he := hp.eq_of_comp_eq L.continuous (β.continuous.comp u.continuous)
    (funext fun t => (congrFun hL t).trans (hγ t).symm) 0 h0
  exact congrFun he

/-- Coherent boundary lift and both prescribed physical side-parameter
intervals. All endpoints of the rightmost side are forced by the same
square and sliding rule. This exact interface is what is needed before
invoking any Jordan filling theorem. -/
theorem marked_square_lift (hp : IsCoveringMap p) (H : C(Square,Y))
    (a : C(unitInterval,E)) (base roof : C(ℝ,E))
    (u v : C(unitInterval,ℝ))
    (ha : ∀ t, p (a t) = H (0,t))
    (hbase : ∀ t, p (base (u t)) = H (t,0))
    (hroof : ∀ t, p (roof (v t)) = H (t,1))
    (ha0 : a 0 = base (u 0)) (ha1 : a 1 = roof (v 0)) :
    ∃ L : C(Square,E), p ∘ L = H ∧
      (∀ t, L (0,t) = a t) ∧
      (∀ t, L (t,0) = base (u t)) ∧ (∀ t, L (t,1) = roof (v t)) := by
  obtain ⟨L,hL,h0⟩ := square_lift hp H (0,0) (a 0) (ha 0)
  have hfirst := square_lift_first_side hp hL ha h0.symm
  refine ⟨L,hL,hfirst,?_,?_⟩
  · let B : C(unitInterval,E) := ⟨fun t => L (t,0), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let B' : C(unitInterval,Y) := ⟨fun t => H (t,0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact slide_on_same_interval hp B' B (funext fun t => congrFun hL (t,0)) u base hbase
      (h0.trans ha0)
  · let R : C(unitInterval,E) := ⟨fun t => L (t,1), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let R' : C(unitInterval,Y) := ⟨fun t => H (t,1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact slide_on_same_interval hp R' R (funext fun t => congrFun hL (t,1)) v roof hroof
      ((hfirst 1).trans ha1)

end GeneralMultibrot.RectangleHomotopyLift
