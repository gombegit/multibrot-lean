/- The compactness argument here also works for atTop and ultrafilters.
   Compare Mathlib.Topology.Compactness.Compact. -/
module
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Set Filter Topology
namespace GeneralMultibrot

/-- Joint eventual control near every point of a compact set implies
eventual control of the entire set with respect to an arbitrary filter. -/
theorem eventually_forall_on_compact {X Y : Type*} [TopologicalSpace Y]
    {l : Filter X} {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : X × Y in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  have h : ∀ᶠ z : X × Y in l ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall (s := {z : X × Y | P z.1 z.2}) hP
  exact h.curry.mono fun _ hx => hx.self_of_nhdsSet

end GeneralMultibrot
