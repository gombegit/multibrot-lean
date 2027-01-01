/- Finitely many genuine incoming actual hybrid sequences, each
retaining its corrected limit and its own centralizer. Once one
common tiny old cap has been chosen, all diagonal own-class
identities hold cofinally for the SAME moved projector family. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingRecenterOwnClassHigh
public import GeneralMultibrot.ActualPrimitiveFiniteCofinalBranches
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMovingRecenterOwnClassHigh
open GeneralMultibrot.ActualPrimitiveFiniteCofinalBranches
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi globalPhi)
namespace GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure IncomingBranch (d:ℕ)(hd:2≤d)(y:ℂ)(labels:ℕ→ℂ)
    (H:ℂ≃ₜℂ)(X:Set ℂ)(q:ℕ→Tan d X) where
  C:ℂ≃ₜℂ
  H₁:ℂ≃ₜℂ
  core:C ''filledJuliaSet d y=filledJuliaSet d y
  align:∀z,H₁ (C z)=H z
  B:ℕ→ℂ≃ₜℂ
  J:ℕ→ℂ≃ₜℂ
  βB:ℕ→BeltramiCoeff
  βJ:ℕ→BeltramiCoeff
  K:ℝ
  L:ℝ
  t:ℝ
  ξ:ℝ
  Kpos:1≤K
  Lpos:1≤L
  tpos:1<t
  ξpos:0<ξ
  Bqc:∀j,IsQCAnalytic (B j) (βB j)
  BK:∀j,(βB j).K≤K
  Jqc:∀j,IsQCAnalytic (J j) (βJ j)
  JK:∀j,(βJ j).K≤L
  BId:∀j,EqOn (B j) id (filledJuliaSet d (labels j))
  Bhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (B j) z
  Jhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J j) z
  J0:∀j,J j 0=0
  Kphys:ℕ→Set ℂ
  Jcore:∀j,J j ''filledJuliaSet d (labels j)=Kphys j
  formula:∀j,∀z∉filledJuliaSet d (labels j),B j z=globalChi d hd (labels j)
    (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (labels j) z))))
  R₁:ℂ≃ₜℂ
  Jraw:∀z,Joint (fun j=>⇑(J j)) R₁ z
  JrawI:∀z,Joint (fun j=>⇑((J j).symm)) R₁.symm z
  R₁ext:∀z∉filledJuliaSet d y,R₁ z=H₁ z
  R₁core:R₁ ''filledJuliaSet d y=H₁ ''filledJuliaSet d y
  comm:∀j z,Real.exp (greenPotential d (labels j) z)≤t→
    criticalIter d (labels j) (B j z)=B j (criticalIter d (labels j) z)
  conj:∀j z,J j z∈X→ greenPotential d (labels j) z<ξ→
    fn (q j) (J j z)=J j (criticalIter d (labels j) z)

theorem actual_finite_incoming_recenter_high
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hll:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    (q:I→ℕ→Tan d X)(hq:∀i j,q i j∈ball q₀ P.ε)(hqLim:∀i,Tendsto (q i) atTop (𝓝 q₀))
    (T:∀i,IncomingBranch d hd y labels H X (q i))
    (hRoom:∀i w,w∈closure (cap d y H e)→
      Real.exp (matedGreen d y (T i).H₁ w)<Real.exp ((T i).ξ)∧
      Real.exp (matedGreen d y H w)<(T i).t)
    {R:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}(hG0:G 0=0)
    (hR:∀z,Joint (fun j=>⇑(R j)) G z)
    (hGExt:∀z∉filledJuliaSet d y,G z=H z)
    {D:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hu:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    (g:ℕ→Tan d X→Tan d (cap d y H e))
    (hData:∀i j,∃Q:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic Q β∧Q 0=0∧
      (∀z,Q z=u (j,q i j)*(D (j,q i j) (R j z)-D (j,q i j) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ Q z)∧
      EqOn (fn (g j (q i j))) (conjugateIter d (labels j) Q) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        L (Q z)=P.Φ (q i j) (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (Q '' {z|c/(d:ℝ)<greenPotential d (labels j) z})):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀ᶠ j in atTop,∀i:I,
      g (φ j) (q i (φ j))=tanRestrict P.sub (q i (φ j))∧
      ∀z,c/(d:ℝ)<greenPotential d (labels (φ j)) z→
        P.Φ (q i (φ j)) (H (cross d hd (labels (φ j)) y z))=
          u (φ j,q i (φ j))*(D (φ j,q i (φ j)) (R (φ j) z)-D (φ j,q i (φ j)) (R (φ j) 0)):=by
  apply finite_cofinal_subsequence (P:=fun (i:I) (j:ℕ)=>
    g j (q i j)=tanRestrict P.sub (q i j)∧
    ∀z,c/(d:ℝ)<greenPotential d (labels j) z→
      P.Φ (q i j) (H (cross d hd (labels j) y z))=
        u (j,q i j)*(D (j,q i j) (R j z)-D (j,q i j) (R j 0)))
  intro i φ hφ
  let W:=T i
  let reindex:ℕ×Tan d X→ℕ×Tan d X:=fun k=>(φ k.1,k.2)
  have hIdx:Tendsto reindex (atTop×ˢ𝓝 q₀) (atTop×ˢ𝓝 q₀):=
    (hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  have hJoint {J:ℕ→ℂ≃ₜℂ}{A:ℂ≃ₜℂ}(hJ:∀z,Joint (fun j=>⇑(J j)) A z):
      ∀z,Joint (fun j=>⇑(J (φ j))) A z:=fun z=>(hJ z).at
        (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hQ:∀j z,W.J (φ j) z∈cap d y H e→ greenPotential d (labels (φ j)) z<W.ξ→
      fn (q i (φ j)) (W.J (φ j) z)=W.J (φ j) (criticalIter d (labels (φ j)) z):=
    fun j z hz hh=>W.conj (φ j) z (P.sub hz) hh
  exact actual_moving_recenter_projector_own_class_high hd hy
    (fun j=>hl (φ j)) (hll.comp hφ.tendsto_atTop)
    hH hH0 W.core W.align hBase ha' haa hah hhb hbc had hce heh hLow hPlateau hHigh P
    (fun j=>hq i (φ j)) ((hqLim i).comp hφ.tendsto_atTop)
    hG0 (hJoint hR) hGExt
    (D:=D∘reindex) (u:=u∘reindex)
    (fun ε hε=>hIdx.eventually (hD ε hε)) (hu.comp hIdx)
    (g:=fun j=>g (φ j) (q i (φ j))) (fun j=>hData i (φ j))
    W.Kpos W.Lpos (fun j=>W.Bqc (φ j)) (fun j=>W.BK (φ j))
    (fun j=>W.Jqc (φ j)) (fun j=>W.JK (φ j)) (fun j=>W.BId (φ j))
    (fun j=>W.Bhy (φ j)) (fun j=>W.Jhy (φ j)) (fun j=>W.J0 (φ j))
    (fun j=>W.Jcore (φ j)) (fun j=>W.formula (φ j))
    (hJoint W.Jraw) (fun z=>(W.JrawI z).at (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd)
    W.R₁ext W.R₁core (fun j=>W.comm (φ j)) hQ
    (fun w hw=>(hRoom i w hw).1) (fun w hw=>(hRoom i w hw).2)
end GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
