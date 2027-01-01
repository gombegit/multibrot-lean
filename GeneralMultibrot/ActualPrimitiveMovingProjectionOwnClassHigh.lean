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
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction (tanRestrict)
namespace GeneralMultibrot.ActualPrimitiveMovingProjectionOwnClassHigh
set_option autoImplicit false
set_option maxHeartbeats 5000000

private theorem actual_diagonal_moving_projector_joint_high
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

theorem actual_moving_projector_own_class_on_diagonal_high
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)
    (hll:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:ℕ→Tan d X}(hq:∀j,q j∈ball q₀ P.ε)(hqLim:Tendsto q atTop (𝓝 q₀))
    {R:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}(hG0:G 0=0)
    (hR:∀z,Joint (fun j=>⇑(R j)) G z)
    (hGExt:∀z∉filledJuliaSet d y,G z=H z)
    {D:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hu:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    {g:ℕ→Tan d (cap d y H e)}
    (hData:∀j,∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q j)*(D (j,q j) (R j z)-D (j,q j) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j)) (conjugateIter d (labels j) J) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        L (J z)=P.Φ (q j) (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    {J₁:ℕ→ℂ≃ₜℂ}{β₁:ℕ→BeltramiCoeff}{R₁:ℂ≃ₜℂ}
    (hJ₁:∀j,IsQCAnalytic (J₁ j) (β₁ j))(hJ10:∀j,J₁ j 0=0)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J₁ j) z)
    (hR₁:∀z,Joint (fun j=>⇑(J₁ j)) R₁ z)
    (hR₁I:∀z,Joint (fun j=>⇑(J₁ j).symm) R₁.symm z)
    (hR₁Ext:∀z∉filledJuliaSet d y,R₁ z=H z)
    (hConj₁:∀j z,J₁ j z∈cap d y H e→fn (q j) (J₁ j z)=J₁ j (criticalIter d (labels j) z)):
    ∀ᶠ j in atTop,g j=tanRestrict P.sub (q j)∧
      ∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        P.Φ (q j) (H (cross d hd (labels j) y z))=
          u (j,q j)*(D (j,q j) (R j z)-D (j,q j) (R j 0)):=by
  choose J β L hQ h0 hFormula hHy hEq hL hLhol using hData
  have hJoint:=actual_diagonal_moving_projector_joint_high hqLim hG0 hR hD hu hFormula
  have hFillG:G '' filledJuliaSet d y=H '' filledJuliaSet d y:=
    (corrected_exterior_image_and_inverse (Kphys:=filledJuliaSet d y) (Kmodel:=H ''filledJuliaSet d y)
      (H:=H) (Jraw:=G) rfl (fun z hz=>(hGExt z hz).symm)).1
  have hFill₁:R₁ '' filledJuliaSet d y=H '' filledJuliaSet d y:=
    (corrected_exterior_image_and_inverse (Kphys:=filledJuliaSet d y) (Kmodel:=H ''filledJuliaSet d y)
      (H:=H) (Jraw:=R₁) rfl (fun z hz=>(hR₁Ext z hz).symm)).1
  let e':ℝ:=(c/(d:ℝ)+e)/2
  have hce':c/(d:ℝ)<e':=by dsimp[e'];linarith
  have he'e:e'<e:=by dsimp[e'];linarith
  have he'b:e'<b:=he'e.trans (heh.trans hhb)
  have hConj₀:∀j z,J j z∈cap d y H e→fn (g j) (J j z)=J j (criticalIter d (labels j) z):=by
    intro j z hz
    rw[hEq j (subset_closure hz)]
    simp[conjugateIter]
  have hAll:=actual_moving_label_idempotence_high hd hy hl hll hH hH0 ha' haa had hbc hce' he'e he'b
    P.sub hBase (fun j=>P.Φqc _ (hq j)) hQ hJ₁ h0 hJ10 hHy hHy₁
    hJoint hR₁ hR₁I hFillG hFill₁ hGExt hR₁Ext (P.seq q hq hqLim).2.1
    (fun j z hz=>(P.matching _ (hq j) z hz).2.1)
    (fun j=>P.Φeq _ (hq j)) hLow hPlateau hHigh hL hLhol hConj₀ hConj₁
  filter_upwards[hAll] with j hj
  refine ⟨hj.1,?_⟩
  intro z hz
  rw[←hL j z hz,hj.2.1 z hz,hFormula]
end GeneralMultibrot.ActualPrimitiveMovingProjectionOwnClassHigh
