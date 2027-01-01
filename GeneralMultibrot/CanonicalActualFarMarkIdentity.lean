/-
Private all-degree Multibrot. The compatible side marking at the far
flower is uniquely determined by its genuine covering transition,
not the arbitrary choice of a reflected extension construction. This
identifies independently chosen marked HP side intervals exactly.
-/
module
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualFarMarkIdentity

/-- Real far line label uniqueness, for the actual strip transition. -/
theorem actual_far_boundary_mark_eq {h k:ℝ}(hk:0<k){T:ℂ→ℂ}{r r':ℝ→ℝ}
    (hr:∀ x:ℝ,Tendsto T (𝓝[S k] (x:ℂ)) (𝓝[S h] ((r x:ℂ)+h*I)))
    (hr':∀ x:ℝ,Tendsto T (𝓝[S k] (x:ℂ)) (𝓝[S h] ((r' x:ℂ)+h*I))):r=r':=by
  funext x
  letI:=real_neBot k hk x
  have he:=tendsto_nhds_unique ((hr x).mono_right nhdsWithin_le_nhds) ((hr' x).mono_right nhdsWithin_le_nhds)
  simpa using congrArg Complex.re he

end GeneralMultibrot.CanonicalActualFarMarkIdentity
