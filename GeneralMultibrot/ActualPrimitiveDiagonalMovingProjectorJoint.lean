/- Diagonal actual own-class restriction for the moving projector
family. The mixed principal displacement and jet normalization
from the actual common moving family yield the raw reference
joint limit on the diagonal q_j→q₀. A fixed-label projector's
literal M/Φ fields then give moving-label idempotence. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyFullData
public import GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
open GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_diagonal_moving_projector_joint
    {T:Type*}[TopologicalSpace T]{q₀:T}{q:ℕ→T}(hq:Tendsto q atTop (𝓝 q₀))
    {R J:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}(hG0:G 0=0)
    (hR:∀z,Joint (fun j=>⇑(R j)) G z)
    {D:(ℕ×T)→ℂ≃ₜℂ}{u:(ℕ×T)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hu:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    (hJ:∀j z,J j z=u (j,q j)*(D (j,q j) (R j z)-D (j,q j) (R j 0))):
    ∀z,Joint (fun j=>⇑(J j)) G z:=by
  intro z
  let l:Filter (ℕ × ℂ):=atTop×ˢ𝓝 z
  have hf : Tendsto (@Prod.fst ℕ ℂ) l atTop := tendsto_fst
  have hIdx:Tendsto (fun p:ℕ × ℂ=>(p.1,q p.1)) l (atTop×ˢ𝓝 q₀):=
    hf.prodMk (hq.comp hf)
  have hU:Tendsto (fun p:ℕ × ℂ=>u (p.1,q p.1)) l (𝓝 1):=hu.comp hIdx
  have hPert {w:ℂ}{Z:ℕ × ℂ→ℂ}(hZ:Tendsto Z l (𝓝 w)):
      Tendsto (fun p=>D (p.1,q p.1) (Z p)) l (𝓝 w):=by
    let E:ℕ × ℂ→ℂ:=fun p=>D (p.1,q p.1) (Z p)-Z p
    have hE:Tendsto E l (𝓝 0):=by
      rw[Metric.tendsto_nhds]
      intro ε hε
      filter_upwards[hIdx.eventually (hD ε hε)] with p hp
      simpa[E,dist_zero_right,dist_eq_norm] using hp (Z p)
    have h:=hE.add hZ
    simpa[E,sub_add_cancel,zero_add] using! h
  have hF:=hPert (hR z)
  have hF0:=hPert ((hR 0).at
    (show Tendsto Prod.fst l atTop from tendsto_fst)
    (show Tendsto (fun _ : ℕ × ℂ=>0) l (𝓝 0) from tendsto_const_nhds))
  have hLim:=hU.mul (hF.sub hF0)
  have he:(fun p:ℕ × ℂ=>J p.1 p.2)=fun p=>u (p.1,q p.1)*
      (D (p.1,q p.1) (R p.1 p.2)-D (p.1,q p.1) (R p.1 0)):=funext fun p=>hJ _ _
  change Tendsto (fun p:ℕ × ℂ=>J p.1 p.2) l (𝓝 (G z))
  rw[he]
  simpa[hG0,sub_zero,one_mul] using! hLim

end GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
