/- A literal constructed fixed-label physical projector retained as
one coherent object for several adjacent nesting comparisons.
This packages the actual source producer, not arbitrary assumed
projector identities. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveConstructedFixedLabelProjector
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveConstructedFixedLabelProjector
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
set_option autoImplicit false
set_option maxHeartbeats 3000000

def cap (d:ℕ)(y:ℂ)(H:ℂ≃ₜℂ)(e:ℝ):Set ℂ:=
  {z:ℂ|matedGreen d y H z<e}

structure Projection (d:ℕ)(y:ℂ)(H:ℂ≃ₜℂ)
    (X:Set ℂ)(q₀:Tan d X)(a' a h b c e:ℝ)(χ:ℂ→ℝ) where
  sub : cap d y H e⊆X
  ε : ℝ
  εpos : 0<ε
  r : ℝ
  rpos : 0<r
  M : Tan d X × ℂ→ℂ
  Φ : Tan d X→ℂ≃ₜℂ
  D : Tan d X→ℂ≃ₜℂ
  J : Tan d X→ℂ≃ₜℂ
  L : Tan d X→ℂ≃ₜℂ
  β : Tan d X→BeltramiCoeff
  βΦ : Tan d X→BeltramiCoeff
  κ : Tan d X→BeltramiCoeff
  u : Tan d X→ℂ
  proj : Tan d X→Tan d (cap d y H e)
  base : proj q₀=tanRestrict sub q₀
  baseD : D q₀=Homeomorph.refl ℂ
  baseU : u q₀=1
  baseJ : J q₀=H
  disk : ∀z,matedGreen d y H z∈Icc a' c→closedBall z r⊆X
  uAnalytic : AnalyticOnNhd ℂ u (ball q₀ ε)
  projDiff : DifferentiableOn ℂ proj (ball q₀ ε)
  matching : ∀q∈ball q₀ ε,∀z,matedGreen d y H z∈Icc a' c→
    M (q,z)∈ball z (r/2) ∧ fn q (M (q,z))=fn q₀ z ∧
    ∀v∈closedBall z r,fn q v=fn q₀ z→v=M (q,z)
  Φqc : ∀q∈ball q₀ ε,IsQCAnalytic (Φ q) (βΦ q)
  Dprincipal : ∀q∈ball q₀ ε,IsPrincipalSolution (β q) (D q)
  Φeq : ∀q∈ball q₀ ε,∀z,Φ q z=z+χ z • (M (q,z)-z)
  Jqc : ∀q∈ball q₀ ε,IsQCAnalytic (J q) (κ q)
  Jzero : ∀q∈ball q₀ ε,J q 0=0
  Jeq : ∀q∈ball q₀ ε,∀z,J q z=u q*(D q (H z)-D q (H 0))
  hybrid : ∀q∈ball q₀ ε,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J q) z
  inner : ∀q∈ball q₀ ε,J q '' {z|greenPotential d y z≤(c/(d:ℝ)+e)/2}⊆cap d y H e
  outer : ∀q∈ball q₀ ε,closure (cap d y H e)⊆J q '' {z|greenPotential d y z<(e+h)/2}
  ret : ∀q∈ball q₀ ε,∀z∈closure (cap d y H e),
    fn (proj q) z=J q (criticalIter d y ((J q).symm z))
  Leq : ∀q∈ball q₀ ε,∀z,L q (J q z)=Φ q (H z)
  Lhol : ∀q∈ball q₀ ε,DifferentiableOn ℂ (L q) (J q '' {z:ℂ|c/(d:ℝ)<greenPotential d y z})
  seq : ∀p:ℕ→Tan d X,(∀j,p j∈ball q₀ ε)→Tendsto p atTop (𝓝 q₀)→
    TendstoUniformlyOn (fun j z=>M (p j,z)) id atTop {z:ℂ|matedGreen d y H z∈Icc a' c}∧
    (∀z,Joint (fun j=>⇑(Φ (p j))) id z)∧(∀z,Joint (fun j=>⇑(Φ (p j)).symm) id z)∧
    (∀z,Joint (fun j=>⇑(J (p j))) H z)∧∀z,Joint (fun j=>⇑(J (p j)).symm) H.symm z

theorem actual_constructed_fixed_label_data
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (q₀:Tan d X)
    (hBaseEq:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)
    (hCap:cap d y H ξ⊆X)
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)(hχI:∀z,χ z∈Icc (0:ℝ) 1)
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0):
    Nonempty (Projection d y H X q₀ a' a h b c e χ):=by
  obtain ⟨ε,hε,r,hr,M,Φ,D,J,L,β,βΦ,κ,μ,u,g,hBaseg,hD0,hu0,hJ0,hDisk,
    hU,hμ,hμ0,hG,hPoint,hSeq⟩:=
    actual_constructed_fixed_label_projector hd hy hH hH0 hHy hX hX0 q₀ hBaseEq hJet
      ha' haa hah hhb hbc hcξ had hce heh hCap hχ hχI hLow hPlateau hHigh
  refine ⟨{
    sub:=fun z hz=>hCap ((show matedGreen d y H z < e from hz).trans (heh.trans (hhb.trans (hbc.trans hcξ))))
    ε:=ε,εpos:=hε,r:=r,rpos:=hr,M:=M,Φ:=Φ,D:=D,J:=J,L:=L,β:=β,βΦ:=βΦ,κ:=κ,u:=u
    proj:=g,base:=hBaseg,baseD:=hD0,baseU:=hu0,baseJ:=hJ0,disk:=hDisk
    uAnalytic:=hU,projDiff:=hG,matching:=fun q hq=>(hPoint q hq).1
    Φqc:=fun q hq=>(hPoint q hq).2.2.1
    Dprincipal:=fun q hq=>(hPoint q hq).2.2.2.1
    Φeq:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,hF,_,_,_,_,_,_,_,_,_⟩:=hPoint q hq
      exact hF
    Jqc:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,hJ,_,_,_,_,_,_,_,_⟩:=hPoint q hq
      exact hJ
    Jzero:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,hz,_,_,_,_,_,_,_⟩:=hPoint q hq
      exact hz
    Jeq:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,he,_,_,_,_,_,_⟩:=hPoint q hq
      exact he
    hybrid:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_,_,_,_,_⟩:=hPoint q hq
      exact hh
    inner:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi,_,_,_,_⟩:=hPoint q hq
      exact hi
    outer:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ho,_,_,_⟩:=hPoint q hq
      exact ho
    ret:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_,_⟩:=hPoint q hq
      exact hr
    Leq:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩:=hPoint q hq
      exact he
    Lhol:=by
      intro q hq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh⟩:=hPoint q hq
      exact hh
    seq:=hSeq }⟩
end GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
