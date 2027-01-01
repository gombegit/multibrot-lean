/- A genuine same-label input sequence on the common physical cap
is fixed by the actual constructed projector. This directly applies
to the corrected weak-limit charts after exact raw=hybrid equality.
No abstract fixed-class/retraction hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_genuine_same_model_projector_zeros
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {a' a h b c e e₀:ℝ}(ha':0<a')(haa:a'<a)(ha:a<c/(d:ℝ))
    (hbc:b<c)(hce₀:c/(d:ℝ)<e₀)(he₀e:e₀<e)(he₀b:e₀<b)
    {X:Set ℂ}{q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:ℕ→Tan d X}(hq:∀j,q j∈ball q₀ P.ε)(hqLim:Tendsto q atTop (𝓝 q₀))
    {J:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJ0:∀j,J j 0=0)
    (hAE:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j) z)
    (hJoint:∀z,Joint (fun j=>⇑(J j)) H z)
    (hInverse:∀z,Joint (fun j=>⇑(J j).symm) H.symm z)
    (hInput:∀j z,J j z∈cap d y H e→fn (q j) (J j z)=J j (criticalIter d y z)):
    ∀ᶠ j in atTop,P.proj (q j)=tanRestrict P.sub (q j):=by
  obtain ⟨hM,hΦJ,hΦI,hPJ,hPI⟩:=P.seq q hq hqLim
  have hOutput(j:ℕ)(z:ℂ)(hz:P.J (q j) z∈cap d y H e):
      fn (P.proj (q j)) (P.J (q j) z)=P.J (q j) (criticalIter d y z):=by
    rw[P.ret _ (hq j) _ (subset_closure hz),(P.J (q j)).symm_apply_apply]
  exact actual_fixed_label_idempotence_from_output_conjugacy hd hy hH hH0
    ha' haa ha hbc hce₀ he₀e he₀b P.sub hBase
    (fun j=>P.Φqc _ (hq j)) (fun j=>P.Jqc _ (hq j)) hJ
    (fun j=>P.Jzero _ (hq j)) hJ0 (fun j=>P.hybrid _ (hq j)) hAE
    hPJ hInverse hJoint hΦJ
    (fun j z hz=>(P.matching _ (hq j) z hz).2.1)
    (fun j=>P.Φeq _ (hq j)) hLow hPlateau hHigh
    (fun j=>P.Leq _ (hq j)) (fun j=>P.Lhol _ (hq j))
    hOutput hInput
end GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
