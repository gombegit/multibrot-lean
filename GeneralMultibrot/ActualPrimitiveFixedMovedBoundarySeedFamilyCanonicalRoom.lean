/- The true selected moving chart at a diagonal fixed point supplies
a canonical seed on the SAME common source. All arbitrary dependent
witnesses J are identified by the literal affine D,R,u formula.
The only eventual hypotheses are actual diagonal fixedness and high
identity, obtained by the moving own-class comparator. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedMovedBoundaryScalarSeedWithCanonical
public import GeneralMultibrot.ActualPrimitiveMovingPositiveCollarRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveFixedMovedBoundaryScalarSeedWithCanonical
open GeneralMultibrot.ActualPrimitiveMovingPositiveCollarRoom
namespace GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonicalRoom
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_boundary_seed_family_from_diagonal_data_canonical_room
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hLabels:∀j,labels j∈frontier (multibrotSet d))
    (hLabelsLim:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {O:Set (Tan d X)}(hO:IsOpen O)(hq₀:q₀∈O)(hOP:O⊆ball q₀ P.ε)
    {q:ℕ→Tan d X}(hq:Tendsto q atTop (𝓝 q₀))
    (g:ℕ→Tan d X→Tan d (cap d y H e))
    {D:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}{R:ℕ→ℂ≃ₜℂ}
    (hData:∀j q,q∈O→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q)*(D (j,q) (R j z)-D (j,q) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j q)) (conjugateIter d (labels j) J) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        L (J z)=P.Φ q (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    (hJoint:∀j qstar,qstar∈O→∀v:ℕ→Tan d X,(∀n,v n∈O)→Tendsto v atTop (𝓝 qstar)→
      (∀z,Joint (fun n=>⇑(P.Φ (v n))) (P.Φ qstar) z)∧
      ∀z,Joint (fun n w=>u (j,v n)*(D (j,v n) (R j w)-D (j,v n) (R j 0)))
        (fun w=>u (j,qstar)*(D (j,qstar) (R j w)-D (j,qstar) (R j 0))) z)
    {G:ℂ≃ₜℂ}(hGExt:∀z∉filledJuliaSet d y,G z=H z)
    (hDiagJoint:∀z,Joint (fun j w=>u (j,q j)*(D (j,q j) (R j w)-D (j,q j) (R j 0))) G z)
    (hDiag:∀ᶠ j in atTop,g j (q j)=tanRestrict P.sub (q j)∧
      ∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        P.Φ (q j) (H (cross d hd (labels j) y z))=
          u (j,q j)*(D (j,q j) (R j z)-D (j,q j) (R j 0))):
    ∀ᶠ j in atTop,∃Hstar:ℂ≃ₜℂ,∃βstar:BeltramiCoeff,
      IsQCAnalytic Hstar βstar∧Hstar 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ Hstar z)∧
      EqOn (fn (q j)) (conjugateIter d (labels j) Hstar) (cap d y H e)∧
      Hstar ''filledJuliaSet d (labels j)⊆cap d y H e∧
      ∃Fj:Tan d X→ℂ,AnalyticAt ℂ Fj (q j)∧Fj (q j)=0∧fderiv ℂ Fj (q j)≠0∧
      (∀ᶠ p in 𝓝 (q j),Fj p=0→ g j p=tanRestrict P.sub p)∧
      ∃s E₁ A' A H₁ B₁ C₁:ℝ,∃Ch:ℂ→ℝ,
        0<E₁∧E₁<H₁∧H₁<B₁∧B₁<C₁∧C₁<s∧0<A'∧A'<A∧A<C₁/(d:ℝ)∧C₁/(d:ℝ)<E₁∧
        ContDiff ℝ 1 Ch∧(∀z,Ch z∈Icc (0:ℝ) 1)∧
        (∀z,matedGreen d (labels j) Hstar z≤A'→Ch z=0)∧
        (∀z,matedGreen d (labels j) Hstar z∈Icc A B₁→Ch z=1)∧
        (∀z,C₁≤matedGreen d (labels j) Hstar z→Ch z=0)∧
        ∃hU:cap d (labels j) Hstar s⊆X,
        ∃B0:Projection d (labels j) Hstar (cap d (labels j) Hstar s) (tanRestrict hU (q j))
          A' A H₁ B₁ C₁ E₁ Ch,
        ∃Ψ:Tan d (cap d (labels j) Hstar s)→ℂ,
          AnalyticAt ℂ Ψ (tanRestrict hU (q j))∧Ψ (tanRestrict hU (q j))=0∧
          (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hUZ:cap d (labels j) Hstar s⊆Z,
            (fderiv ℂ Ψ (tanRestrict hU (q j))).comp (tanRestrict hUZ)≠0)∧
          (∀ᶠ p in 𝓝 (tanRestrict hU (q j)),Ψ p=0↔B0.proj p=tanRestrict B0.sub p)∧
          (∀p,Fj p=Ψ (tanRestrict hU p)):=by
  have hEvO:∀ᶠ j in atTop,q j∈O:=hq.eventually_mem (hO.mem_nhds hq₀)
  have hAll:∀j,∀p:{p:Tan d X//p∈O},∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,p.1)*(D (j,p.1) (R j z)-D (j,p.1) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j p.1)) (conjugateIter d (labels j) J) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        L (J z)=P.Φ p.1 (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels j) z}):=
    fun j p=>hData j p.1 p.2
  choose J β L hQC hZero hFormula hHy hEq hHighEq hHol using hAll
  classical
  let Jout(j:ℕ)(p:Tan d X):ℂ≃ₜℂ:=if hp:p∈O then J j ⟨p,hp⟩ else H
  let βout(j:ℕ)(p:Tan d X):BeltramiCoeff:=if hp:p∈O then β j ⟨p,hp⟩ else βH
  let Lout(j:ℕ)(p:Tan d X):ℂ→ℂ:=if hp:p∈O then L j ⟨p,hp⟩ else id
  have hF(j:ℕ)(p:Tan d X)(hp:p∈O)(z:ℂ):
      Jout j p z=u (j,p)*(D (j,p) (R j z)-D (j,p) (R j 0)):=by
    simpa[Jout,hp] using hFormula j ⟨p,hp⟩ z
  have hDJoint:∀z,Joint (fun j=>⇑(Jout j (q j))) G z:=by
    intro z
    apply (hDiagJoint z).congr'
    filter_upwards[tendsto_fst.eventually hEvO] with w hw
    exact (hF w.1 (q w.1) hw w.2).symm
  let eMid:ℝ:=(c/(d:ℝ)+e)/2
  let ξext:ℝ:=(eMid+e)/2
  have hc:0<c:=(ha'.trans haa).trans (hah.trans (hhb.trans hbc))
  have hcMid:c/(d:ℝ)<eMid:=by dsimp[eMid];linarith
  have hMidE:eMid<e:=by dsimp[eMid];linarith
  have hMidExt:eMid<ξext:=by dsimp[ξext];linarith
  have hξext:0<ξext:=(div_pos hc (by positivity)).trans (hcMid.trans hMidExt)
  have hξe:ξext<e:=by dsimp[ξext];linarith
  have hRoom:=actual_moving_positive_collar_room hd hLabelsLim hDJoint hGExt hξext hξe
  filter_upwards[hEvO,hDiag,hRoom] with j hj hjD hjR
  have hQout(p:Tan d X)(hp:p∈O):IsQCAnalytic (Jout j p) (βout j p)∧Jout j p 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (Jout j p) z)∧
      EqOn (fn (g j p)) (conjugateIter d (labels j) (Jout j p)) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→Lout j p (Jout j p z)=P.Φ p (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ (Lout j p) (Jout j p '' {z|c/(d:ℝ)<greenPotential d (labels j) z}):=by
    simpa[Jout,βout,Lout,hp] using ⟨hQC j ⟨p,hp⟩,hZero j ⟨p,hp⟩,hHy j ⟨p,hp⟩,
      hEq j ⟨p,hp⟩,hHighEq j ⟨p,hp⟩,hHol j ⟨p,hp⟩⟩
  have hJloc(v:ℕ→Tan d X)(hv:∀n,v n∈O)(hvL:Tendsto v atTop (𝓝 (q j))):
      (∀z,Joint (fun n=>⇑(P.Φ (v n))) (P.Φ (q j)) z)∧
      ∀z,Joint (fun n=>⇑(Jout j (v n))) (Jout j (q j)) z:=by
    obtain ⟨h1,h2⟩:=hJoint j (q j) hj v hv hvL
    refine ⟨h1,?_⟩
    intro z
    have he1:(fun n:ℕ=>⇑(Jout j (v n)))=
      (fun n w=>u (j,v n)*(D (j,v n) (R j w)-D (j,v n) (R j 0))):=
        funext (fun n=>funext (hF j (v n) (hv n)))
    have he2:⇑(Jout j (q j))=(fun w=>u (j,q j)*(D (j,q j) (R j w)-D (j,q j) (R j 0))):=
      funext (hF j (q j) hj)
    rw[he1,he2]
    exact h2 z
  have hStar:EqOn (fn (q j)) (conjugateIter d (labels j) (Jout j (q j))) (cap d y H e):=by
    intro z hz
    have he:fn (g j (q j)) z=fn (q j) z:=by
      rw[hjD.1,fn_tanRestrict_eq P.sub _ (subset_closure hz)]
    exact he.symm.trans ((hQout _ hj).2.2.2.1 (subset_closure hz))
  have hHighstar:∀z,c/(d:ℝ)<greenPotential d (labels j) z→
      Jout j (q j) z=P.Φ (q j) (H (cross d hd (labels j) y z)):=by
    intro z hz
    rw[hF j (q j) hj]
    exact (hjD.2 z hz).symm
  have hKRoom:Jout j (q j) ''filledJuliaSet d (labels j)⊆cap d y H e:=by
    rintro _ ⟨z,hz,rfl⟩
    apply hjR
    change greenPotential d (labels j) ((Jout j (q j)).symm (Jout j (q j) z))<ξext
    rw[(Jout j (q j)).symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hξext
  refine ⟨Jout j (q j),βout j (q j),(hQout _ hj).1,(hQout _ hj).2.1,(hQout _ hj).2.2.1,hStar,hKRoom,?_⟩
  exact actual_fixed_moved_boundary_scalar_seed_with_canonical hd hy (hLabels j) hH hH0
    (hQout _ hj).2.1 (hQout _ hj).1 (hQout _ hj).2.2.1 hX hX0 hXb hBase
    ha' haa hah hhb hbc had hce heh hLow hPlateau hHigh P (hOP hj) hHighstar
    hO hj hOP (g j) (Jout j) (βout j) (Lout j) hQout hJloc hStar hcMid hMidExt hMidE hjR
end GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonicalRoom
