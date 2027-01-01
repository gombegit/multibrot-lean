/- End-to-end actual fixed-label analytic projector with selected
physical inverse, prescribed shared-lower cutoff, literal compact
first-exit seed, same principal, exact normalized Tan output and
global physical external comparison. Both source and output
domain are literal subsets of the fixed reference plane.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalSourceBand
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
public import GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipal
public import GeneralMultibrot.ActualPrimitiveFixedLabelNormalizedOutput
public import GeneralMultibrot.ActualPrimitiveNormalizedExteriorMap
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import GeneralMultibrot.ActualPrimitiveFixedLabelFamilyJoint
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
open GeneralMultibrot.ActualPrimitivePhysicalSourceBand
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
open GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipal
open GeneralMultibrot.ActualPrimitiveFixedLabelNormalizedOutput
open GeneralMultibrot.ActualPrimitiveNormalizedExteriorMap
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelFamilyJoint
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualPrimitiveConstructedFixedLabelProjector
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_mated_positive_level_nonempty
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ){r:ℝ}(hr:0<r):
    ∃z:ℂ,matedGreen d y H z=r:=by
  let v:ℂ:=Real.exp r
  have hv:(y,v)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖v‖
    rw[greenPotential_zero_of_mem hd hy,Real.exp_zero]
    change 1<‖((Real.exp r:ℝ):ℂ)‖
    rw[Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le]
    exact Real.one_lt_exp_iff.2 hr
  let w:=globalChi d hd y v
  have hw:(y,w)∈dynamicalDomain d:=(globalChart d hd).chi_maps (y,v) hv
  have hN:‖globalPhi d hd y w‖=Real.exp (greenPotential d y w):=
    (globalChart d hd).phi_norm (y,w) hw
  rw[(globalChart d hd).phi_chi (y,v) hv] at hN
  change ‖((Real.exp r:ℝ):ℂ)‖=Real.exp (greenPotential d y w) at hN
  rw[Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le] at hN
  refine ⟨H w,?_⟩
  change greenPotential d y (H.symm (H w))=r
  rw[H.symm_apply_apply]
  exact (Real.exp_injective hN).symm

theorem actual_constructed_fixed_label_projector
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
    (hCap:{z:ℂ|matedGreen d y H z<ξ}⊆X)
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)(hχI:∀z,χ z∈Icc (0:ℝ) 1)
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0):
    let W:={z:ℂ|matedGreen d y H z<e}
    let B:={z:ℂ|matedGreen d y H z∈Icc b c}
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
    ∃ε>0,∃r>0,∃M:Tan d X × ℂ→ℂ,
      ∃Φ D J L:Tan d X→ℂ≃ₜℂ,
      ∃β βΦ κ:Tan d X→BeltramiCoeff,∃μ:Tan d X→C(B,ℂ),∃u:Tan d X→ℂ,
      ∃g:Tan d X→Tan d W,
      g q₀=tanRestrict (show W⊆X from fun z hz=>hCap ((show matedGreen d y H z < e from hz).trans (heh.trans (hhb.trans (hbc.trans hcξ))))) q₀ ∧
      D q₀=Homeomorph.refl ℂ∧u q₀=1∧J q₀=H∧
      (∀z,matedGreen d y H z∈Icc a' c→closedBall z r⊆X)∧
      AnalyticOnNhd ℂ u (ball q₀ ε)∧
      DifferentiableOn ℂ μ (ball q₀ ε)∧μ q₀=0∧
      DifferentiableOn ℂ g (ball q₀ ε)∧
      (∀q∈ball q₀ ε,
        (∀z,matedGreen d y H z∈Icc a' c→
          M (q,z)∈ball z (r/2) ∧ fn q (M (q,z))=fn q₀ z ∧
          ∀v∈closedBall z r,fn q v=fn q₀ z→v=M (q,z))∧
        u q≠0 ∧ IsQCAnalytic (Φ q) (βΦ q) ∧ IsPrincipalSolution (β q) (D q) ∧
        ‖μ q‖≤1/3 ∧
        Tower (conjugateIter d y H) {z:ℂ|matedGreen d y H z<h}
          (refRotation (conjugateIter d y H)) (seedExt (μ q)) (β q).μ∧
        (∀z∉{z:ℂ|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β q).μ z=0)∧
        (∀z,Φ q z=z+χ z •(M (q,z)-z))∧
        IsQCAnalytic (J q) (κ q)∧J q 0=0∧
        (∀z,J q z=u q*(D q (H z)-D q (H 0)))∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J q) z)∧
        J q '' {z|greenPotential d y z≤(c/(d:ℝ)+e)/2}⊆W∧
        closure W⊆J q '' {z|greenPotential d y z<(e+h)/2}∧
        (∀z∈closure W,fn (g q) z=J q (criticalIter d y ((J q).symm z)))∧
        (∀z,L q (J q z)=Φ q (H z))∧
        DifferentiableOn ℂ (L q) (J q '' {z:ℂ|c/(d:ℝ)<greenPotential d y z}))∧
      (∀p:ℕ→Tan d X,(∀j,p j∈ball q₀ ε)→Tendsto p atTop (𝓝 q₀)→
        TendstoUniformlyOn (fun j z=>M (p j,z)) id atTop {z:ℂ|matedGreen d y H z∈Icc a' c}∧
        (∀z,Joint (fun j=>⇑(Φ (p j))) id z)∧(∀z,Joint (fun j=>⇑(Φ (p j)).symm) id z)∧
        (∀z,Joint (fun j=>⇑(J (p j))) H z)∧∀z,Joint (fun j=>⇑(J (p j)).symm) H.symm z):=
by
  dsimp only
  let τ:=matedGreen d y H
  let W:={z:ℂ|τ z<e}
  let B:={z:ℂ|τ z∈Icc b c}
  let S:={z:ℂ|τ z∈Icc a' c}
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
  letI:CompleteSpace (Tan d X):=complete (by omega) hX hX0
  have hh:0<h:=ha'.trans (haa.trans hah)
  have he:0<e:=(div_pos (hh.trans (hhb.trans hbc)) (by positivity:(0:ℝ)<d)).trans hce
  have hcd:c<(d:ℝ)*h:=by
    have hd0:0<(d:ℝ):=by positivity
    simpa [mul_comm] using (div_lt_iff₀ hd0).1 (hce.trans heh)
  have hWsub:W⊆X:=fun z hz=>hCap (hz.trans (heh.trans (hhb.trans (hbc.trans hcξ))))
  have hBase:DifferentiableOn ℂ (conjugateIter d y H) {z|τ z<h}:=
    ((fn_diff q₀).1.mono (fun z hz=>hCap ((show τ z < h from hz).trans (hhb.trans (hbc.trans hcξ))))).congr
      (fun z hz=>(hBaseEq (hCap ((show τ z < h from hz).trans (hhb.trans (hbc.trans hcξ))))).symm)
  have hS:IsCompact S:=isCompact_matedGreenSet hd y H isCompact_Icc
  have hSX:S⊆X:=fun z hz=>hCap (hz.2.trans_lt hcξ)
  obtain ⟨z,hz⟩:=actual_mated_positive_level_nonempty hd hy H (hh.trans hhb)
  have hSne:S.Nonempty:=⟨z,by change τ z∈Icc a' c;rw[show τ z=b from hz];exact ⟨(haa.trans (hah.trans hhb)).le,hbc.le⟩⟩
  have hReg:∀z∈S,deriv (fn q₀) z≠0:=by
    intro z hz
    refine physicalGreen_regular hd hy H.symm hX (fn_diff q₀).1 ?_ (hSX hz) ?_
    · intro w hw
      rw[hBaseEq hw]
      simp [conjugateIter]
    · exact ha'.trans_le hz.1
  obtain ⟨R,r,η,M,hRc,hSR,hRX,hr,hη,hDisks,hMatch,hMId,hM⟩:=
    actual_common_physical_collar (by omega) hX hX0 hS hSne hSX q₀ hReg
  obtain ⟨δ,hδ,Φ,D,β,βΦ,μ,hδη,hμ,hμ0,hD0,hμB,hSupp,hPhys,hJoint⟩:=
    actual_fixed_label_physical_principal hd hy hH ha' haa hah hhb hbc hcd had hBase
      isOpen_ball (mem_ball_self hη) isOpen_interior hSR hM
      (fun z hz=>hMId z (interior_subset hz)) hχ hχI hLow hPlateau hHigh
  have hpδ:q₀∈ball q₀ δ:=mem_ball_self hδ
  obtain ⟨ε,hε,u,g,J,κ,hεδ,hu0,hJ0,hA,hU,hG,hOutput⟩:=
    actual_fixed_label_normalized_output hd hy hH hH0 hHy hh hhb hbc.le hce heh hBase hJet
      isOpen_ball hpδ (fun q hq=>(hPhys q hq).2.1) hD0
      (fun q hq=>(hPhys q hq).2.2.2.1) (fun q hq=>(hPhys q hq).2.2.2.2.2.1) hJoint
  have hBaseg:g q₀=tanRestrict hWsub q₀:=by
    apply Subtype.ext
    ext z
    obtain ⟨_,_,_,_,_,_,_,hRet⟩:=hOutput q₀ (mem_ball_self hε)
    have hq:fn (g q₀) z=fn (tanRestrict hWsub q₀) z:=by
      rw[hRet z z.2,hJ0,fn_tanRestrict_eq hWsub q₀ z.2,
        hBaseEq (hCap ((show τ z ≤ e from (actual_mated_open_cap hd hy H he).2.2.2.2.1 z.2).trans_lt
          (heh.trans (hhb.trans (hbc.trans hcξ)))))]
      rfl
    rw[fn_of _ z.2,fn_of _ z.2] at hq
    exact add_right_cancel hq
  let L:Tan d X→ℂ≃ₜℂ:=fun q=>(((J q).symm.trans H).trans (Φ q))
  refine ⟨ε,hε,r,hr,M,Φ,D,J,L,β,βΦ,κ,μ,u,g,hBaseg,hD0,hu0,hJ0,(fun z hz=>hDisks z (interior_subset (hSR hz))),hU,
    hμ.mono hεδ,hμ0,hG,?_,?_⟩
  · intro q hq
    have hqδ:=hεδ hq
    have hqη:=hδη hqδ
    obtain ⟨hΦQ,hDsol,hΦEq,hT,hRatio,hHol,hExt⟩:=hPhys q hqδ
    obtain ⟨hu,hJQ,hJz,hJFormula,hJHy,hJInner,hJOuter,hJReturn⟩:=hOutput q hq
    have hImage:H '' {z:ℂ|c/(d:ℝ)<greenPotential d y z}
        ={z:ℂ|c/(d:ℝ)<τ z}:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;simpa [τ,matedGreen] using hw
      · intro hz;exact ⟨H.symm z,hz,H.apply_symm_apply z⟩
    have hL:=actual_normalized_exterior_map hu hJFormula
      (by rw[hImage];exact hExt)
    exact ⟨fun z hz=>hMatch q hqη z (interior_subset (hSR hz)),hu,hΦQ,hDsol,
      hμB q hqδ,hT,hSupp q hqδ,hΦEq,hJQ,hJz,hJFormula,hJHy,hJInner,hJOuter,hJReturn,hL⟩
  · intro p hp hpLim
    have hpε:q₀∈ball q₀ ε:=mem_ball_self hε
    have hχOff:∀z∉S,χ z=0:=by
      intro z hz
      change ¬(a'≤τ z∧τ z≤c) at hz
      by_cases ha:τ z≤a'
      · exact hLow z ha
      · have hc:c<τ z:=lt_of_not_ge (fun hle=>hz ⟨(lt_of_not_ge ha).le,hle⟩)
        exact hHigh z hc.le
    letI:CompactSpace S:=isCompact_iff_compactSpace.1 hS
    obtain ⟨m,hm,hmEq⟩:=actual_joint_holomorphic_compact_family isOpen_ball isOpen_interior hS hSR hM
    have hm0:∀z:S,m q₀ z=z:=fun z=>(hmEq q₀ (mem_ball_self hη) z).trans (hMId z (interior_subset (hSR z.2)))
    have hmLim:Tendsto (fun j=>m (p j)) atTop (𝓝 (m q₀)):=
      ((hm.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη))).continuousAt.tendsto.comp hpLim)
    have hMun:TendstoUniformlyOn (fun j z=>M (p j,z)) id atTop S:=by
      apply Metric.tendstoUniformlyOn_iff.2
      intro ε' hε'
      filter_upwards[(Metric.tendsto_nhds.1 hmLim ε' hε')] with j hj
      intro z hz
      have he:dist (m (p j) ⟨z,hz⟩) (m q₀ ⟨z,hz⟩)≤dist (m (p j)) (m q₀):=
        ContinuousMap.dist_apply_le_dist _
      rw[hmEq _ (hδη (hεδ (hp j))) _,hm0] at he
      simpa [dist_comm] using he.trans_lt hj
    refine ⟨hMun,?_⟩
    exact actual_fixed_label_family_joint hd hH0 isOpen_ball hpε hS isOpen_interior hSR
      (hM.mono (prod_mono (hεδ.trans hδη) subset_rfl))
      (fun z hz=>hMId z (interior_subset hz)) hχI hχOff
      (fun q hq=>(hPhys q (hεδ hq)).2.2.1)
      (fun q hq=>(hPhys q (hεδ hq)).2.1) hD0 (hU q₀ hpε).continuousAt hu0
      (fun q hq=>(hOutput q hq).1) (fun q hq=>(hOutput q hq).2.2.2.1)
      (fun q hq=>hSupp q (hεδ hq))
      ((hμ.differentiableAt (isOpen_ball.mem_nhds hpδ)).continuousAt)
      (fun q hq=>hμB q (hεδ hq)) (fun q hq=>(hPhys q (hεδ hq)).2.2.2.1)
      hp hpLim

end GeneralMultibrot.ActualPrimitiveConstructedFixedLabelProjector
