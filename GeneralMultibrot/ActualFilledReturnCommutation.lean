/-
Private general-degree Multibrot AL1.1. The genuine filled proper
returns and nonproper filled inclusions commute whenever the two
compositions have the same physical projection and the correct
shared marked cap. The actual filled immersion need not be globally
injective: local regularity and connectedness suffice. This enables
sewn cross-level identities without confusing physical lifts.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualFilledReturnCommutation
set_option maxHeartbeats 800000

/-- Two actual continuous physical lifts into a locally regular
holomorphic filled immersion coincide throughout a connected domain
if their physical maps agree and they agree at one marked anchor. -/
theorem actual_filled_lift_eq {D V:Set ℂ}{Q L M:ℂ→ℂ}
    (hD:IsPreconnected D)(hV:IsOpen V)(hQ:DifferentiableOn ℂ Q V)(hQn:∀z∈V,deriv Q z≠0)
    (hL:ContinuousOn L D)(hM:ContinuousOn M D)(hLm:MapsTo L D V)
    (hRel:∀z∈D,Q (L z)=Q (M z)){z₀:ℂ}(hz₀:z₀∈D)(hBase:L z₀=M z₀):EqOn L M D:=by
  apply local_lift_eq hD hL hM ?_ hRel hz₀ hBase
  intro z hz
  have hStrict:HasStrictDerivAt Q (deriv Q (L z)) (L z):=
    (hQ.analyticAt (hV.mem_nhds (hLm hz))).hasStrictDerivAt
  have hInv:=hStrict.hasStrictFDerivAt_equiv (hQn _ (hLm hz))
  exact ⟨_,(hInv.toOpenPartialHomeomorph Q).open_source,hInv.mem_toOpenPartialHomeomorph_source,(hInv.toOpenPartialHomeomorph Q).injOn⟩

/-- In the actual target filled chart the anchor equality follows
from the true cap being bijective over its one physical compact hole.
Thus physical return/inclusion compositions in a genuine tower are
forced to agree without a separately assumed global commuting law. -/
theorem actual_filled_marked_compositions_equal {Y K D:Set ℂ}(B:FilledEnd Y K){L M:ℂ→ℂ}
    (hD:IsPreconnected D)(hL:ContinuousOn L D)(hM:ContinuousOn M D)(hLm:MapsTo L D B.D)
    (hRel:∀z∈D,B.Q (L z)=B.Q (M z)){z₀:ℂ}(hz₀:z₀∈D)(hL₀:L z₀∈B.C)(hM₀:M z₀∈B.C):
    EqOn L M D:=
  actual_filled_lift_eq hD B.Dopen B.Qdiff B.Qregular hL hM hLm hRel hz₀ (B.Qcap.injOn hL₀ hM₀ (hRel z₀ hz₀))

end GeneralMultibrot.ActualFilledReturnCommutation
