/- Private general-degree Multibrot. Split the actual filled-end
construction from its data structure to keep Lean elaboration bounded.
All proofs still use the same genuine physical charts. -/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualConcreteFilledReturn

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualConcreteFilledReturn
noncomputable section
namespace GeneralMultibrot.ActualFilledEndData
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- Two actual filled ends with a genuine regular physical cover
between their original underlying surfaces automatically carry the
sewn proper return and its exact positive local degree. -/
theorem actual_return_between_filled_ends {K K' Y Y':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}
    (hY:IsOpen Y)(hFd:Differentiable ℂ F)(hFn:∀z∈Y,deriv F z≠0)
    (hFM:MapsTo F Y Y')(hCov:IsCoveringMap hFM.restrict)(hK:MapsTo F K K'):
    ∃ e:ℤ,0<e∧∃ G:ℂ→ℂ,∃ GM:MapsTo G A.D B.D,DifferentiableOn ℂ G A.D∧
      IsProperMap GM.restrict∧MapsTo G A.C B.C∧MapsTo G (A.D\A.C) (B.D\B.C)∧
      (∀w∈A.D,B.Q (G w)=F (A.Q w))∧∀w∈B.D\B.C,{z:ℂ|z∈A.D∧G z=w}.ncard=e.toNat:=
  actual_concrete_filled_proper_return hY hFd hFn hFM hCov hK A.U B.U A.Dopen B.Dopen A.Dbounded
    A.Ccompact B.Ccompact A.CD B.CD A.HC B.HC A.KV B.KV A.Vjordan.isOpen B.Vjordan.isOpen
    A.HV B.HV B.Hdiff A.Qdiff A.QH B.QH A.Jdiff A.Jbij B.Jdiff B.Jbij A.Jproj B.Jproj A.onto A.low B.onto B.low

end GeneralMultibrot.ActualFilledEndData
