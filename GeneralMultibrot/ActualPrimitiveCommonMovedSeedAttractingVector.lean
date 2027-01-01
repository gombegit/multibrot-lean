/- The actual moving pbase diagonal provides a uniform equivalence
between the moved scalar and the whole vector zero on a fixed
Banach ball. This uses a genuine nondegenerate boundary leaf for
each moving boundary label, not a scalar proxy assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedVectorZerosFromSeed
public import GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
public import GeneralMultibrot.ActualPrimitiveFixedMovedAttractingSeedFamily
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
open GeneralMultibrot.ActualPrimitiveCommonMovedVectorZerosFromSeed
open GeneralMultibrot.ActualPrimitiveFixedMovedAttractingSeedFamily
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveCommonMovedSeedAttractingVector
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_common_moved_seed_attracting_vector
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}{S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (hl:∀j,labels j∈multibrotSet d)(hl0:∀j,labels j≠0)
    {w:ℕ→ℂ}(hw:∀j,criticalIter d (labels j) (w j)=w j)(hw0:∀j,w j≠0)
    (hwAtt:∀j,‖(d:ℂ)*(w j)^(d-1)‖<1)(hll:Tendsto labels atTop (𝓝 y))
    (M:CommonMovedFamily hd S labels)
    (hSeed:∀ᶠ j in atTop,M.pbase j∈ball (tanRestrict S.sub q₀) M.r∧
      M.g j (M.pbase j)=tanRestrict S.P.sub (M.pbase j)∧
      ∀z,S.c/(d:ℝ)<greenPotential d (labels j) z→
        S.P.Φ (M.pbase j) (H (cross d hd (labels j) y z))=
          M.u (j,M.pbase j)*(M.D (j,M.pbase j) (M.R j z)-M.D (j,M.pbase j) (M.R j 0))):
    ∃ρ>0,ρ≤M.r∧∀ᶠ j in atTop,∀p∈ball (tanRestrict S.sub q₀) ρ,
      moved_scalar M j p=0↔M.g j p=tanRestrict S.P.sub p:=by
  obtain ⟨hVo,_,hVb,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  have hCanon:=actual_attracting_seed_family_from_diagonal_data hd hy hl hl0 hw hw0 hwAtt hll hH hH0
    hVo (hH0 ▸ hV0) hVb (S.base.mono subset_closure)
    S.aPos S.lower S.aH S.hB S.bC S.aCd S.cde S.eh S.low S.plateau S.high S.P
    isOpen_ball (mem_ball_self M.rPos) M.room M.baseLim M.g M.data M.joint M.GExt
    (actual_common_diagonal_formula_joint M M.baseLim) (hSeed.mono fun j hj=>hj.2)
  apply actual_common_moved_vector_zeros_from_seed hd hy hH0 M
  filter_upwards[hCanon] with j hj
  obtain ⟨Hstar,βstar,hStar,hStar0,hAE,hConj,Fj,hF,hZero,hD,hClass,_⟩:=hj
  exact ⟨Fj,hF,hZero,hD,hClass⟩
end GeneralMultibrot.ActualPrimitiveCommonMovedSeedAttractingVector
