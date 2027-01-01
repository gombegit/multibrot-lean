/- Rigidity of the actual endpoint-preserving mixed generator in its infinite
primitive branch. Neither the bounded-satellite H4 endpoint nor
any statement about terminal or recurrent cases is imported. -/
module
public import GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
public import GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
namespace GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity

/-- The actual marked generator either terminates, has finitely many
primitive steps, or separates the pair by the primitive rigidity result.
No claim about the first two branches is invoked here. -/
theorem actual_generator_stop_or_finite_primitive_or_rigid {d : ℕ}(hd : 2 ≤ d)
    {a b : ℂ}(ha : a∈RepellingInfinite d)(hb : b∈RepellingInfinite d)
    (hCut : Indistinguishable d a b) :
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      (∀i,EndpointPair (V i))∧
      ((∃m:ℕ,(∀i<m,DividingMixedNext (V i) (V (i+1)))∧IdentityNormalizedMarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧
          (∀i:ℕ,2^i≤(V i).1)∧
          ((∃N:ℕ,∀i≥N,¬MarkedPhysicalPrimitiveStep (V i) (V (i+1)))∨a=b))) := by
  classical
  obtain ⟨V,hV,hA,hB,hEndpoint,hCase⟩:=actual_identity_normalized_endpoint_global_census hd ha hb hCut
  refine ⟨V,hV,hA,hB,hEndpoint,?_⟩
  rcases hCase with hStop|⟨hNext,hGrowth⟩
  · exact Or.inl hStop
  · refine Or.inr ⟨hNext,hGrowth,?_⟩
    by_cases hMany : ∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))
    · exact Or.inr (actual_marked_primitive_pair_rigid_from_left_endpoint_closure hd ha hb hCut V
        (fun i=>(hEndpoint i).1) hNext hMany)
    · exact Or.inl (by push_neg at hMany; exact hMany)

end GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity
