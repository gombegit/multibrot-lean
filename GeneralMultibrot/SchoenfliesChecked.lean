/-
Private general-degree Multibrot.
Schoenflies bridge from Kaarel Kurik, mandelbrot-mlc,
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/Schoen.lean
(Apache-2.0). The exact TauCeti source is vendored with provenance.
-/
module
public import GeneralMultibrot.LiftedRectangleFill
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval

@[expose] public section

open Set Metric Topology Function
namespace GeneralMultibrot.SchoenfliesChecked
open GeneralMultibrot.LiftedRectangleFill

/-- The actual plane Jordan-Schoenflies theorem, no extra hypothesis. -/
theorem schoenflies_checked : Schoenflies := fun _ h1 h2 h3 =>
  let ⟨e, h, _⟩ := (TauCeti.isJordanCurve_image_Icc one_pos h1 h2 h3).exists_homeomorph_image_sphere
  ⟨e, h⟩

/-- Existence of the embedded physical rectangle from its genuine
null homotopy, and exterior-collar escape. Schoenflies is now proved. -/
theorem homotopy_rectangle_inside_checked {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {p : ℂ → Y} (hp : IsCoveringMap p)
    (H : C(Sq,Y)) (z₀ : Sq) (a₀ : ℂ) (h0 : p a₀ = H z₀)
    (hH : InjOn H Osᶜ) {S : Set Y}
    (hHS : MapsTo H Osᶜ S) (hesc : ExteriorEscapes S)
    (hpoint : ∃ z ∉ Os, H z ∈ frontier S) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧
      (∀ z ∉ Os, Ψ z = H z) ∧ MapsTo Ψ Os (interior S) ∧ Set.range Ψ ⊆ S :=
  homotopy_rectangle_inside schoenflies_checked hp H z₀ a₀ h0 hH hHS hesc hpoint

end GeneralMultibrot.SchoenfliesChecked
