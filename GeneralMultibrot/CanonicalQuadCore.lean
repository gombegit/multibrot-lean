/-
Private general-degree Multibrot.
Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/Funnel.lean strip definitions, CanonD.lean QU and boundary
interface, CanonC.lean bx_pt, TwoCoords.lean inverse lemma (only),
Apache-2.0. Extracted actual conformal quadrilateral specification
and verified holomorphic inverse; no dynamics.
-/
module
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

/-- the genuine open horizontal strip -/
def S (h : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < h}
lemma isOpen_S (h : ℝ) : IsOpen (S h) := isOpen_Ioo.preimage continuous_im
lemma S_mono {h h' : ℝ} (H : h ≤ h') : S h ⊆ S h' := fun _ hz => ⟨hz.1,hz.2.trans_le H⟩
lemma bx_pt {A s y : ℝ} (hs : s ∈ Ioo 0 A) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (s + y * I : ℂ) ∈ Bx A := ⟨by simpa using hs, by simpa using hy⟩

/-- `Φ : (0, W) × (0, 1) → S h` is the uniformization, with inverse `Ψ`, of the quadrilateral `S h` with the horizontal sides `ℝ` and `(a, b) + i h`. -/
structure QU (h a b W : ℝ) (Φ Ψ : ℂ → ℂ) : Prop where
  pos : 0 < W
  d : DifferentiableOn ℂ Φ (Bx W)
  d' : DifferentiableOn ℂ Ψ (S h)
  m : MapsTo Φ (Bx W) (S h)
  m' : MapsTo Ψ (S h) (Bx W)
  l : ∀ w ∈ Bx W, Ψ (Φ w) = w
  r : ∀ z ∈ S h, Φ (Ψ z) = z
  start : ∀ x ∈ Ioo 0 W, ∃ u : ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝 (u : ℂ))
  fin : ∀ x ∈ Ioo 0 W, ∃ u ∈ Ioo a b, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝 ((u : ℂ) + h * I))
  bot : ∀ u : ℝ, Tendsto (fun z => (Ψ z).im) (𝓝[S h] (u : ℂ)) (𝓝 0)
  top : ∀ u ∈ Ioo a b, Tendsto (fun z => (Ψ z).im) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 1)
  left : ∀ u < a, Tendsto (fun z => (Ψ z).re) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 0)
  right : ∀ u > b, Tendsto (fun z => (Ψ z).re) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 W)

/-- PROVED (`QuadMap.quadMap`): **the conformal map of a quadrilateral, with its boundary behavior** (Riemann mapping theorem and Carathéodory's theorem [Ahlfors, Conformal invariants, 4-1; Pommerenke,
Boundary behaviour of conformal maps, 2.1]; explicitly an elliptic integral after `z ↦ exp (π z / h)`). For the strip `S h`, and a bounded interval `(a, b)` on its upper boundary line, there is a
conformal map onto a rectangle `(0, W) × (0, 1)` that takes the lower boundary line to the lower side, `(a, b) + i h` to the upper side, and the two remaining rays of the upper line to the left
and the right side. No dynamics, no arc diagram. -/
def QuadMap : Prop := ∀ h a b : ℝ, 0 < h → a < b → ∃ W Φ Ψ, QU h a b W Φ Ψ

lemma pt_ev {A x : ℝ} (hx : x ∈ Ioo 0 A) : (∀ᶠ y : ℝ in 𝓝[>] 0, (x + y * I : ℂ) ∈ Bx A) ∧ ∀ᶠ y : ℝ in 𝓝[<] 1, (x + y * I : ℂ) ∈ Bx A :=
  ⟨by filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using bx_pt hx hy, by filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using bx_pt hx hy⟩

lemma inv_holo {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) (hi : InjOn φ U) :
    (∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z) ∧
    DifferentiableOn ℂ (Function.invFunOn φ U) (φ '' U) := by
  have h1 : ∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z := fun z hz =>
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  refine ⟨h1, fun z hz => ?_⟩
  obtain ⟨hm, he⟩ := h1 z hz
  set w := Function.invFunOn φ U z
  have deriv_ne : ∀ x ∈ U, deriv φ x ≠ 0 :=
    fun x hx => TauCeti.deriv_ne_zero_of_injOn hd hU hi hx
  have h2 := deriv_ne w hm
  have hOpen (V : Set ℂ) (hVo : IsOpen V) (hVU : V ⊆ U) : IsOpen (φ '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    have hs : HasStrictDerivAt φ (deriv φ x) x :=
      (hd.analyticAt (hU.mem_nhds (hVU hx))).hasStrictDerivAt
    rw [← hs.map_nhds_eq (deriv_ne _ (hVU hx))]
    exact image_mem_map (hVo.mem_nhds hx)
  have hO : IsOpen (φ '' U) := hOpen U hU subset_rfl
  refine (HasDerivAt.of_local_left_inverse (f := φ) (f' := deriv φ w) ?_ ?_ h2 ?_).differentiableAt.differentiableWithinAt
  · rw [ContinuousAt, Filter.tendsto_def]
    intro N hN
    obtain ⟨N', hN', hNo, hwN⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hU.mem_nhds hm))
    have h3 : IsOpen (φ '' N') := hOpen N' hNo fun x hx => (hN' hx).2
    refine mem_of_superset (h3.mem_nhds ⟨w, hwN, he⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h4 := h1 _ (mem_image_of_mem φ (hN' hx).2)
    rw [mem_preimage, hi h4.1 (hN' hx).2 h4.2]; exact (hN' hx).1
  · exact (hd.differentiableAt (hU.mem_nhds hm)).hasDerivAt
  · filter_upwards [hO.mem_nhds hz] with y hy using (h1 y hy).2

end GeneralMultibrot.CanonicalQuadCore
