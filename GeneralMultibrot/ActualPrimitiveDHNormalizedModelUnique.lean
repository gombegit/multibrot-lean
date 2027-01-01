/- The physically marked DH return determines one normalized model
coefficient, independent of all allowed analytic chart choices. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedLocalGlobalUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
open GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
open GeneralMultibrot.ActualPrimitiveNormalizedLocalGlobalUniqueness
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
set_option maxHeartbeats 3500000

structure GlobalMarkedModel {d p:ℕ}(hd:2≤d){c y:ℂ}
    (R:MarkedReturnData d p c)(A:ℝ) extends ActualNormalizedMarkedModel (y:=y) hd R A where
  G:ℂ≃ₜℂ
  β:BeltramiCoeff
  Gqc:IsQCAnalytic G β
  U:Set ℂ
  Uopen:IsOpen U
  fillU:littleFill R.L⊆U
  agreement:EqOn G J U

/-- Actual normalized analytic model and its global QC extension. -/
theorem actual_DH_global_marked_model_exists {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(hc:c∈multibrotSet d)(R:MarkedReturnData d p c)
    (hy:y∈criticalIter d c ''littleFill R.L)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^p)=phaseAngle A):
    Nonempty (GlobalMarkedModel (y:=y) hd R A):=by
  obtain ⟨a,J,V0,ha,hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImage,hAE,
    ⟨G,β,hG,U,hUo,hKU,hEq⟩,s,ρ,H,hs,hρ,hLand,hHc,hHE,hHO,hHU⟩:=
    actual_marked_return_normalized_global_model_access hd hp hc R.L R.component R.connected R.bounded R.full R.skip R.zero hy hA hAP
  exact ⟨{toActualNormalizedMarkedModel:=⟨a,J,V0,ha,hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImage,hAE,
    s,ρ,H,hs,hρ,hLand,hHc,hHE,hHO,hHU⟩,G:=G,β:=β,Gqc:=hG,U:=U,Uopen:=hUo,fillU:=hKU,agreement:=hEq}⟩

/-- The actual repelling characteristic mark, moved p−1 steps back
into the central phase, is neither an arbitrary chosen point nor 0. -/
theorem actual_central_representative_nonzero {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(R:MarkedReturnData d p c)(hy:y∈criticalIter d c ''littleFill R.L)
    (hRep:1<‖cycleMultiplier d c y p‖):
    (criticalIter d c)^[p-1] y∈littleFill R.L∧(criticalIter d c)^[p-1] y≠0:=by
  constructor
  · obtain ⟨w,hw,he⟩:=hy
    rw[←he,←Function.iterate_succ_apply,show (p-1).succ=p by omega]
    exact littleFill_return_invariant R.L hw
  · intro he
    have hz:cycleMultiplier d c y p=0:=(cycleMultiplier_eq_zero_iff hd c y p).2
      ⟨p-1,by omega,he⟩
    rw[hz,norm_zero] at hRep
    linarith

/-- Full pointwise uniqueness on the same original central return.
Independent globalization and local collar choices are permitted. -/
theorem actual_DH_global_marked_model_unique {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(R:MarkedReturnData d p c)(hy:y∈criticalIter d c ''littleFill R.L)
    (hRep:1<‖cycleMultiplier d c y p‖){A:ℝ}
    (M N:GlobalMarkedModel (y:=y) hd R A):
    M.a=N.a∧EqOn M.J N.J (littleFill R.L):=by
  obtain ⟨hm,hm0⟩:=actual_central_representative_nonzero hd hp R hy hRep
  exact actual_two_local_globalized_normalized_models_equal hd (return_continuous d c p)
    (fun z hz=>littleFill_return_invariant R.L hz) R.zero hm hm0 M.aM N.aM
    M.V0open N.V0open M.fillV0 N.fillV0 M.J0 N.J0 M.conjugacy N.conjugacy
    M.filled_image N.filled_image M.ae_holo N.ae_holo M.Gqc N.Gqc M.Uopen N.Uopen
    M.fillU N.fillU M.agreement N.agreement M.mark_landing N.mark_landing

/-- An actual normalized coefficient exists and is unique. This is a
pointwise statement, not a parameter-family continuity or tuning
homeomorphism theorem. -/
theorem actual_DH_normalized_coefficient_existsUnique {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(hc:c∈multibrotSet d)(R:MarkedReturnData d p c)
    (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y p‖)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^p)=phaseAngle A):
    ∃!a:ℂ,∃M:GlobalMarkedModel (y:=y) hd R A,M.a=a:=by
  obtain ⟨M⟩:=actual_DH_global_marked_model_exists hd hp hc R hy hA hAP
  refine ⟨M.a,⟨M,rfl⟩,?_⟩
  rintro a ⟨N,rfl⟩
  exact (actual_DH_global_marked_model_unique hd hp R hy hRep N M).1


/-- Changing the actual small-return domains does not change the
coefficient, provided they realize the same literal DH raw survivor.
The characteristic point is forced by the SAME original ray; it is
not a newly selected fixed point. -/
theorem actual_DH_same_raw_fill_models_unique {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y y':ℂ}(R S:MarkedReturnData d p c)(hy:y∈criticalIter d c ''littleFill R.L)
    (hRep:1<‖cycleMultiplier d c y p‖){A:ℝ}
    (hA:A∈landingAngles d hd c y)(hA':A∈landingAngles d hd c y')
    (hFill:littleFill R.L=littleFill S.L)
    (M:GlobalMarkedModel (y:=y) hd R A)(N:GlobalMarkedModel (y:=y') hd S A):
    M.a=N.a∧EqOn M.J N.J (littleFill R.L):=by
  have he:y=y':=tendsto_nhds_unique hA hA'
  subst y'
  obtain ⟨hm,hm0⟩:=actual_central_representative_nonzero hd hp R hy hRep
  have hNKV:littleFill R.L⊆N.V0:=hFill.symm ▸ N.fillV0
  have hNKU:littleFill R.L⊆N.U:=hFill.symm ▸ N.fillU
  have hNI:N.J ''littleFill R.L=filledJuliaSet d N.a:=hFill.symm ▸ N.filled_image
  have hNAe:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ N.J z:=
    hFill.symm ▸ N.ae_holo
  exact actual_two_local_globalized_normalized_models_equal hd (return_continuous d c p)
    (fun z hz=>littleFill_return_invariant R.L hz) R.zero hm hm0 M.aM N.aM
    M.V0open N.V0open M.fillV0 hNKV M.J0 N.J0 M.conjugacy N.conjugacy
    M.filled_image hNI M.ae_holo hNAe M.Gqc N.Gqc M.Uopen N.Uopen
    M.fillU hNKU M.agreement N.agreement M.mark_landing N.mark_landing

end GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
