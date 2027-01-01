/- Extract the actual small canonical scalar witnesses from each
selected incoming boundary diagonal of the same moved family, and
compare their physical orders by the supplied actual same-core
canonical-weight theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
public import GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonical
public import GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonical
open GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
open GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_common_diagonal_formula_joint
    {d:ℕ}{hd:2≤d}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    {q:ℕ→Tan d (cap d y H S.s)}(hq:Tendsto q atTop (𝓝 (tanRestrict S.sub q₀))):
    ∀z,Joint (fun j w=>M.u (j,q j)*(M.D (j,q j) (M.R j w)-M.D (j,q j) (M.R j 0))) M.G z:=by
  let p₀:=tanRestrict S.sub q₀
  intro z
  let l:Filter (ℕ × ℂ):=atTop×ˢ𝓝 z
  have hIdx:Tendsto (fun p:ℕ × ℂ=>(p.1,q p.1)) l (atTop×ˢ𝓝 p₀):=
    tendsto_fst.prodMk ((hq).comp tendsto_fst)
  have hU:Tendsto (fun p:ℕ × ℂ=>M.u (p.1,q p.1)) l (𝓝 1):=M.uLim.comp hIdx
  have hPert {w:ℂ}{Z:ℕ × ℂ→ℂ}(hZ:Tendsto Z l (𝓝 w)):
      Tendsto (fun p=>M.D (p.1,q p.1) (Z p)) l (𝓝 w):=by
    let E:ℕ × ℂ→ℂ:=fun p=>M.D (p.1,q p.1) (Z p)-Z p
    have hE:Tendsto E l (𝓝 0):=by
      rw[Metric.tendsto_nhds]
      intro ε hε
      filter_upwards[hIdx.eventually (M.Dsmall ε hε)] with p hp
      simpa[E,dist_zero_right,dist_eq_norm] using hp (Z p)
    simpa[E,sub_add_cancel,zero_add] using hE.add hZ
  have h1:=hPert (M.RJ z)
  have h0:=hPert ((M.RJ 0).at (show Tendsto Prod.fst l atTop from tendsto_fst)
    (show Tendsto (fun _:ℕ × ℂ=>0) l (𝓝 0) from tendsto_const_nhds))
  simpa only [Joint,M.G0,sub_zero,one_mul] using! hU.mul (h1.sub h0)
end GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
