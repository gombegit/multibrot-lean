/-
Private general-degree Multibrot.
Adaptation of Kaarel Kurik, mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/RectFactC.lean, Apache-2.0.
Degree-neutral surface topology, proving the finite marked route count.
-/
module
public import GeneralMultibrot.RouteCountA

set_option autoImplicit true

@[expose] public section

open Set Filter Topology Function
open scoped Manifold ContDiff
noncomputable section
namespace GeneralMultibrot.RouteArcPush
open GeneralMultibrot.RouteOrder
/-- the plane is a surface -/
lemma hsurf_plane : HSurf ℂ := fun y => by
  let f : ℂ → HP := fun z => ⟨(z.re, Real.exp z.im), (Real.exp_pos _).le⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im)
  have hi : Injective f := fun z w h => by
    have h1 : (z.re, Real.exp z.im) = (w.re, Real.exp w.im) := congrArg Subtype.val h
    exact Complex.ext (Prod.ext_iff.1 h1).1 (Real.exp_injective (Prod.ext_iff.1 h1).2)
  have hr : range f = {z : HP | 0 < z.1.2} := by
    ext z; constructor
    · rintro ⟨w, rfl⟩; exact Real.exp_pos _
    · intro hz; exact ⟨⟨z.1.1, Real.log z.1.2⟩, Subtype.ext (Prod.ext rfl (Real.exp_log hz))⟩
  have ho : IsOpen (range f) := by rw [hr]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hind : IsInducing f := by
    refine isInducing_iff_nhds.2 fun z => le_antisymm (map_le_iff_le_comap.1 hf.continuousAt) ?_
    let k : HP → ℂ := fun w => ⟨w.1.1, Real.log w.1.2⟩
    have hk : ContinuousAt k (f z) := by
      have h1 : k = fun w : HP => ((w.1.1 : ℝ) : ℂ) + ((Real.log w.1.2 : ℝ) : ℂ) * Complex.I := by funext w; exact Complex.mk_eq_add_mul_I _ _
      rw [h1]
      have h2 : ContinuousAt (fun w : HP => Real.log w.1.2) (f z) := ContinuousAt.log (continuous_snd.comp continuous_subtype_val).continuousAt (Real.exp_pos _).ne'
      exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).continuousAt).add ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const)
    have hkf : ∀ w, k (f w) = w := fun w => Complex.ext rfl (Real.log_exp _)
    intro V hV
    refine ⟨k ⁻¹' V, hk (by rw [hkf]; exact hV), fun w hw => ?_⟩
    have : k (f w) ∈ V := hw
    rwa [hkf] at this
  have hemb : IsOpenEmbedding f := ⟨⟨hind, hi⟩, ho⟩
  exact ⟨hemb.toOpenPartialHomeomorph f, trivial⟩


end GeneralMultibrot.RouteArcPush
