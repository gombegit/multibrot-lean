/- Same physical fixed-label projection and actual moving-label normalized
projectors on ONE common Banach slice. The only subsequence selections
are genuine bounded normalized QC mating and cofinal support/room.
The actual pointwise limit is the SAME existing projection, with the
finite-rotation comparison on the literal external marked class.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceFullTan
public import GeneralMultibrot.ActualPrimitiveProjectionBoundaryPointwise
public import GeneralMultibrot.ActualPrimitiveUniformMatedNormalizedProjectorsJoint
public import GeneralMultibrot.ActualPrimitiveProjectionRecoverSeedJoint
public import GeneralMultibrot.ActualPrimitiveFixedUniformPhysicalContour
public import GeneralMultibrot.ActualPrimitiveMovedLabelMarkedChart
public import GeneralMultibrot.ActualPrimitiveMovedLabelExteriorMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceFullTan
open GeneralMultibrot.ActualPrimitiveProjectionBoundaryPointwise
open GeneralMultibrot.ActualPrimitiveUniformMatedNormalizedProjectorsJoint
open GeneralMultibrot.ActualPrimitiveProjectionRecoverSeedJoint
open GeneralMultibrot.ActualPrimitiveFixedUniformPhysicalContour
open GeneralMultibrot.ActualPrimitiveProjectionRecoverSeed
open GeneralMultibrot.ActualPrimitiveUniformExternalMark
open GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
open GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualPrimitiveMovedLabelMarkedChart
open GeneralMultibrot.ActualPrimitiveMovedLabelExteriorMap
open GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
namespace GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyJointData
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_boundary_projection_common_moving_family_joint_data
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d)){H:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)(hCap:cap d y H ξ⊆X)
    {ξext:ℝ}(hξext:ξ<ξext)(hRoomX:closure X⊆cap d y H ξext)
    (hHolExt:DifferentiableOn ℂ (conjugateIter d y H) (cap d y H ξext))
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)(hχI:∀z,χ z∈Icc (0:ℝ) 1)
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hlLim:Tendsto labels atTop (𝓝 y)):
    let W:=cap d y H e
    ∃φ:ℕ→ℕ,StrictMono φ∧∃pbase:ℕ→Tan d X,∃R:ℕ→ℂ≃ₜℂ,∃βR:ℕ→BeltramiCoeff,
    ∃G:ℂ≃ₜℂ,∃D:(ℕ×Tan d X)→ℂ≃ₜℂ,∃u:(ℕ×Tan d X)→ℂ,
      Tendsto pbase atTop (𝓝 q₀)∧
      (∀z,Joint (fun j=>⇑(R j)) G z)∧(∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)∧
      G 0=0∧(∀z∉filledJuliaSet d y,G z=H z)∧
      (∀j,IsQCAnalytic (R j) (βR j)∧R j 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels (φ j))→DifferentiableAt ℂ (R j) z)∧
        DifferentiableOn ℂ (conjugateIter d (labels (φ j)) (R j))
          {z|matedGreen d (labels (φ j)) (R j) z<ξext}∧
        EqOn (fn (pbase j)) (conjugateIter d (labels (φ j)) (R j)) (closure X))∧
      (∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)∧
      Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1)∧
      ∃r>0,∃Bound:ℝ,0<Bound∧
      ball q₀ r⊆ball q₀ P.ε∧∃g:ℕ→Tan d X→Tan d W,
      (∀j,DifferentiableOn ℂ (g j) (ball q₀ r))∧
      (∀j q,q∈ball q₀ r→‖g j q‖≤Bound)∧
      (∀j,∀q∈ball q₀ r,∀v:ℕ→Tan d X,(∀n,v n∈ball q₀ r)→Tendsto v atTop (𝓝 q)→
        (∀z,Joint (fun n w=>P.Φ (v n) w) (P.Φ q) z)∧
        (∀z,Joint (fun n w=>u (j,v n)*(D (j,v n) (R j w)-D (j,v n) (R j 0)))
          (fun w=>u (j,q)*(D (j,q) (R j w)-D (j,q) (R j 0))) z)∧
        (∀z,Joint (fun n w=>(R j).symm ((D (j,v n)).symm
          (D (j,v n) (R j 0)+(u (j,v n))⁻¹*w)))
          (fun w=>(R j).symm ((D (j,q)).symm
          (D (j,q) (R j 0)+(u (j,q))⁻¹*w))) z))∧
      (∀q∈ball q₀ r,Tendsto (fun j=>g j q) atTop (𝓝 (P.proj q)))∧
      (∀j q,q∈ball q₀ r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
        IsQCAnalytic J β∧J 0=0∧
        (∀z,J z=u (j,q)*(D (j,q) (R j z)-D (j,q) (R j 0)))∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels (φ j))→DifferentiableAt ℂ J z)∧
        DifferentiableOn ℂ (conjugateIter d (labels (φ j)) J)
          (J '' {z|greenPotential d (labels (φ j)) z<h})∧
        Nrm d (conjugateIter d (labels (φ j)) J)∧
        EqOn (fn (g j q)) (conjugateIter d (labels (φ j)) J) (closure W)∧
        (∀z,c/(d:ℝ)<greenPotential d (labels (φ j)) z→L (J z)=P.Φ q (H (cross d hd (labels (φ j)) y z)))∧
        DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels (φ j)) z})∧
        InjOn L (J '' {z|c/(d:ℝ)<greenPotential d (labels (φ j)) z})):=by
  dsimp only
  letI:CompleteSpace (Tan d X):=complete (by omega) hX hX0
  let τ:=matedGreen d y H
  let K:={z:ℂ|τ z∈Icc b c}
  let W:=cap d y H e
  let Uext:=H.symm⁻¹'(filledJuliaSet d y)ᶜ
  let l:=(e+h)/2
  let v:=(e+l)/2
  let Uobs:=cap d y H l
  let Wplus:=cap d y H v
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hh:0<h:=ha'.trans (haa.trans hah)
  have hc:0<c:=hh.trans (hhb.trans hbc)
  have he:0<e:=(div_pos hc (by positivity:(0:ℝ)<d)).trans hce
  have hel:e<l:=by dsimp[l];linarith
  have hlh:l<h:=by dsimp[l];linarith
  have hev:e<v:=by dsimp[v];linarith
  have hvl:v<l:=by dsimp[v];linarith
  have hcl:c/(d:ℝ)<l:=hce.trans hel
  have hcd:c<(d:ℝ)*h:=by simpa[mul_comm] using (div_lt_iff₀ (by positivity:0<(d:ℝ))).1 (hce.trans heh)
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hWz⟩:=actual_mated_open_cap hd hyM H he
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hUz⟩:=actual_mated_open_cap hd hyM H (he.trans hel)
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hVz⟩:=actual_mated_open_cap hd hyM H (he.trans hev)
  have hW0:(0:ℂ)∈W:=hH0 ▸ hWz
  have hU0:(0:ℂ)∈Uobs:=hH0 ▸ hUz
  have hWW:closure W⊆Wplus:=fun z hz=>(hWcl hz).trans_lt hev
  have hVU:closure Wplus⊆Uobs:=fun z hz=>(hVcl hz).trans_lt hvl
  have hK:IsCompact K:=isCompact_matedGreenSet hd y H isCompact_Icc
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  have hUext:IsOpen Uext:=(isClosed_filledJuliaSet hd y).isOpen_compl.preimage H.symm.continuous
  have hKext:K⊆Uext:=by
    intro z hz he
    have he0:=greenPotential_zero_of_mem_filled hd he
    have hbz:b≤greenPotential d y (H.symm z):=hz.1
    linarith[hhb,hh]
  obtain ⟨r₀,hr₀,μ,hr₀P,hμ,hμ₀,hPhiCont,hRatio⟩:=actual_projection_recover_same_physical_seed_joint hd hyM hH hX hX0 hBase
    ha' haa hah hhb hbc hcξ had hce heh hCap hχ hχI hLow hPlateau hHigh P
  obtain ⟨φ,hφ,R,βR,G,B,pbase,hB,hPbase,hRJ,hRI,hG0,hGreen,hGext,hGret,hRdata⟩:=
    actual_boundary_projection_reference_full_tan hd hy hH hH0 hHybrid hX hXb hX0 hBase hc hcξ hξext hCap hRoomX hHolExt hl hlNe hlLim
  have hHhome:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βinv,hHinv⟩:=hH.inverse_isQCAnalytic
  rw[hHhome] at hHinv
  let aJ:=labels∘φ
  let I(j:ℕ):ℂ→ℂ:=R j∘cross d hd y (aJ j)∘H.symm
  have hIB:∀j,I j ''K⊆{z:ℂ|matedGreen d (aJ j) (R j) z∈Icc b c}:=
    fun j=>actual_mating_seed_height hd hyM (hl (φ j)) H.symm (R j) hKext (fun z hz=>hz)
  have hRhol:∀j,DifferentiableOn ℂ (conjugateIter d (aJ j) (R j))
      {z:ℂ|matedGreen d (aJ j) (R j) z<h}:=fun j=>
    (hRdata j).2.2.2.1.mono (fun z hz=>hz.trans (hhb.trans (hbc.trans (hcξ.trans hξext))))
  have hBaseHol:DifferentiableOn ℂ (conjugateIter d y G) Uobs:=
    ((fn_diff q₀).1.mono (show Uobs ⊆ X from fun z hz=>hCap ((show matedGreen d y H z < l from hz).trans (hlh.trans (hhb.trans (hbc.trans hcξ)))))).congr
      (fun z hz=>(hGret (hz.trans (hlh.trans (hhb.trans (hbc.trans (hcξ.trans hξext)))))).trans
        (hBase (hCap (hz.trans (hlh.trans (hhb.trans (hbc.trans hcξ)))))).symm)
  have hBaseJet:iteratedDeriv d (conjugateIter d y G) 0=(d.factorial:ℂ):=by
    have hOo:IsOpen (cap d y H ξext):=isOpen_lt (matedGreen_continuous hd y H) continuous_const
    have hz0:(0:ℂ)∈cap d y H ξext:=by
      rw[←hH0];simpa[cap,matedGreen,greenPotential_zero_of_mem hd hyM] using hc.trans (hcξ.trans hξext)
    have hEq:conjugateIter d y G=ᶠ[𝓝 (0:ℂ)]conjugateIter d y H:=Filter.eventually_of_mem (hOo.mem_nhds hz0) (fun _ hz=>hGret hz)
    rw[Filter.EventuallyEq.iteratedDeriv_eq d hEq,←hH0];exact hJet
  have hObsCap:∀z∈closure Uobs,matedGreen d y G z<h:=fun z hz=>by rw[hGreen];exact (hUcl hz).trans_lt hlh
  obtain ⟨γ,hγ,hEnd,hBand,hOff,hWind⟩:=actual_fixed_uniform_physical_contour hd hyM G hh hhb hbc.le hcl hlh
    (W:=Uobs) (fun z hz=>by change matedGreen d y G z ≤ l;rw[hGreen];exact hUcl hz)
  obtain ⟨r,hr,Bound,hBound,β,D,hrP,hDsmall,hAL,hUL,hDdata⟩:=
    actual_uniform_mated_normalized_projectors_joint hd (fun j=>hl (φ j)) (hlLim.comp hφ.tendsto_atTop)
      (fun j=>(hRdata j).1) hRJ hRI hG0 hh hhb hbc.le hcd hRhol
      hK hUext hKext (fun j=>(hRdata j).2.2.2.2.2.1)
      (fun j=>(hRdata j).2.2.2.2.2.2.1) hIB (fun j=>(hRdata j).2.2.2.2.2.2.2)
      isOpen_ball (mem_ball_self hr₀) hUo hUk hU0 hObsCap γ hγ hEnd hBand hOff hWind
      hWo hWb hW0 hVo hWW hVk hVU hBaseHol hBaseJet hμ hμ₀
  let u(i:ℕ×Tan d X):ℂ:=actualJetScale d
    (iteratedDeriv d (fun z=>D i (conjugateIter d (aJ i.1) (R i.1) ((D i).symm z)))
      (D i (R i.1 0))/(d.factorial:ℂ))
  obtain ⟨ε,hε,hIso⟩:=actual_root_rotation_isolated hd
  let mark:ℂ:=4
  have hm:mark≠0:=by dsimp[mark];norm_num
  have hmExt:mark∉filledJuliaSet d y:=by
    intro hz
    have hNorm:=mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd y hz)
    have hyN:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hyM)
    have hmN:‖mark‖=4:=by dsimp[mark];norm_num
    linarith
  have hMark0:H mark≠0:=fun he=>hm (H.injective (he.trans hH0.symm))
  obtain ⟨δ,hδ,hMarkRatio⟩:=actual_mark_ratio_room hMark0 hε
  have hMarkLim:=actual_moving_normalized_mark_mixed hDsmall hUL hRJ hG0 mark
  rw[hGext mark hmExt] at hMarkLim
  obtain ⟨js,hjs,qs,hqs,hMarkNear⟩:=eventually_prod_iff.1
    (hMarkLim.eventually_mem (ball_mem_nhds _ hδ))
  have hSmallSeed:∀ᶠ q in 𝓝 q₀,‖μ q‖≤1/2:=by
    have hmc:ContinuousAt μ q₀:=
      ((hμ q₀ (mem_ball_self hr₀)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))).continuousAt
    have he:=hmc.norm.tendsto.eventually_mem (Iio_mem_nhds (show ‖μ q₀‖<(1/2:ℝ) by rw[hμ₀,norm_zero];norm_num))
    exact he.mono fun _ h=>h.le
  obtain ⟨r',hr',hNearFull⟩:=Metric.mem_nhds_iff.1
    (((hqs.and (ball_mem_nhds _ hr)).and
      ((actual_projection_mark_continuous_at_base P mark).eventually_mem (ball_mem_nhds _ hδ))).and hSmallSeed)
  have hNear(q:Tan d X)(hq:q∈ball q₀ r'):= (hNearFull hq).1
  have hSmall'(q:Tan d X)(hq:q∈ball q₀ r'):‖μ q‖≤1/2:=(hNearFull hq).2
  have hr'R:ball q₀ r'⊆ball q₀ r:=fun q hq=>(hNear q hq).1.2
  have hr'P:ball q₀ r'⊆ball q₀ P.ε:=hr'R.trans (hrP.trans hr₀P)
  -- The same normalized principal certificate is now retained on every index of a tail.
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hjs.and hDdata)
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun i j hij=>by dsimp[η];omega
  have hGood(j:ℕ):=hN (η j) (by dsimp[η];omega)
  choose g hg hBoundG hLocal hPr hSupp hHol hRet hTransfer using fun j=>(hGood j).2
  -- Pointwise actual global normalized chart and conformal external map are
  -- constructed from the same D and transported seed (no independent metric).
  have hCharts(j:ℕ)(q:Tan d X)(hq:q∈ball q₀ r'):
      ∃J:ℂ≃ₜℂ,∃κ:BeltramiCoeff,∃L:ℂ→ℂ,
        IsQCAnalytic J κ∧J 0=0∧
        (∀z,J z=u (η j,q)*(D (η j,q) (R (η j) z)-D (η j,q) (R (η j) 0)))∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (aJ (η j))→DifferentiableAt ℂ J z)∧
        DifferentiableOn ℂ (conjugateIter d (aJ (η j)) J)
          (J '' {z|greenPotential d (aJ (η j)) z<h})∧
        Nrm d (conjugateIter d (aJ (η j)) J)∧
        EqOn (fn (g j q)) (conjugateIter d (aJ (η j)) J) (closure W)∧
        (∀z,c/(d:ℝ)<greenPotential d (aJ (η j)) z→L (J z)=P.Φ q (H (cross d hd (aJ (η j)) y z)))∧
        DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (aJ (η j)) z})∧
        InjOn L (J '' {z|c/(d:ℝ)<greenPotential d (aJ (η j)) z}):=by
    have hqR:=hr'R hq
    have hq₀:=hrP hqR
    obtain ⟨ν,hν,hνB,hνEq,hTower⟩:=hTransfer j
    have hu:(u (η j,q))≠0:=(hRet j q hqR 0 (subset_closure hW0)).1
    have hForm:∀z∈closure W,fn (g j q) z=u (η j,q)*
      (D (η j,q) (conjugateIter d (aJ (η j)) (R (η j))
        ((D (η j,q)).symm (D (η j,q) (R (η j) 0)+(u (η j,q))⁻¹*z)))-D (η j,q) (R (η j) 0)):=
      fun z hz=>(hRet j q hqR z hz).2
    obtain ⟨J,κ,hJqc,hJform,hJ0,hJhy,hJhol,hJnorm,hJeq⟩:=actual_moved_label_marked_chart hd (aJ (η j))
      (hRdata (η j)).1 (hPr j q hqR) (hRdata (η j)).2.2.1 hh (hTower q hqR)
      (hHol j q hqR) hu hWo hW0 (g j q) hForm
    obtain ⟨L,hLeq,hLhol,hLinj⟩:=actual_moved_label_exterior_map hd hyM (hl (φ (η j)))
      hHinv (hRdata (η j)).1 (hPr j q hqR).isQCAnalytic (P.Φqc q (hr₀P hq₀))
      (hRatio q hq₀).1 (hRdata (η j)).2.2.2.2.2.1 hu hJform (le_refl (c/(d:ℝ)))
      (div_pos hc (by positivity)) hhb rfl
      ((hRatio q hq₀).2.2)
      (fun z=>by rw[hνEq q z,(hRatio q hq₀).2.1 z])
      (fun z hz=>(hTower q hqR).out z (not_lt_of_ge hz))
      (fun z hz=>by by_contra hn;exact hz (hSupp j q hqR z hn))
    exact ⟨J,κ,L,hJqc,hJ0,hJform,hJhy,hJhol,hJnorm,hJeq,hLeq,hLhol,hLinj⟩
  -- Uniform norm in Tan from uniform physical function norm and bounded W.
  obtain ⟨Bz,hBz⟩:=(hWb.closure).exists_norm_le
  let C:=Bound+(max Bz 0)^d+1
  have hC:0<C:=by dsimp[C];positivity
  have hNormG:∀j q,q∈ball q₀ r'→‖g j q‖≤C:=by
    intro j q hq
    apply (BoundedContinuousFunction.norm_le hC.le).2
    intro z
    have hF:=hBoundG j q (hr'R hq) z z.2
    rw[fn_of _ z.2] at hF
    have hzB:‖(z:ℂ)‖≤max Bz 0:=(hBz _ z.2).trans (le_max_left _ _)
    have hPow:‖(z:ℂ)^d‖≤(max Bz 0)^d:=by rw[norm_pow];gcongr
    have hn:‖(g j q).1 z‖≤‖(g j q).1 z+(z:ℂ)^d‖+‖(z:ℂ)^d‖:=by
      simpa using norm_sub_le ((g j q).1 z+(z:ℂ)^d) ((z:ℂ)^d)
    dsimp[C];linarith
  let reidx(i:ℕ×Tan d X):ℕ×Tan d X:=(η i.1,i.2)
  have hIdx:Tendsto reidx (atTop×ˢ𝓝 q₀) (atTop×ˢ𝓝 q₀):=
    (hη.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  have hR'j:∀z,Joint (fun j=>⇑(R (η j))) G z:=fun z=>(hRJ z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hR'i:∀z,Joint (fun j=>⇑((R (η j)).symm)) G.symm z:=fun z=>(hRI z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  refine ⟨φ∘η,hφ.comp hη,pbase∘η,R∘η,βR∘η,G,D∘reidx,u∘reidx,hPbase.comp hη.tendsto_atTop,
    hR'j,hR'i,hG0,hGext,fun j=>⟨(hRdata (η j)).1,(hRdata (η j)).2.1,
      (hRdata (η j)).2.2.1,(hRdata (η j)).2.2.2.1,(hRdata (η j)).2.2.2.2.1⟩,
    fun ε hε=>hIdx.eventually (hDsmall ε hε),hUL.comp hIdx,r',hr',C,hC,hr'P,g,
    fun j=>(hg j).mono hr'R,hNormG,?_,?_,?_⟩
  · intro j q hq v hv hvLim
    obtain ⟨hDJ,hDI,hUJ⟩:=hLocal j q (hr'R hq) (hSmall' q hq) v
      (fun n=>hr'R (hv n)) (fun n=>hSmall' _ (hv n)) hvLim
    have hΦJ:∀z,Joint (fun n w=>P.Φ (v n) w) (P.Φ q) z:=by
      intro z
      have hp:(q,z)∈ball q₀ r₀×ˢ(univ:Set ℂ):=⟨hrP (hr'R hq),mem_univ _⟩
      have hAt:=hPhiCont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds hp)
      have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
      have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
      have he := hAt.tendsto.comp ((hvLim.comp hfst).prodMk_nhds hsnd)
      exact he
    have hD0:Tendsto (fun n=>D (η j,v n) (R (η j) 0)) atTop
        (𝓝 (D (η j,q) (R (η j) 0))):=(hDJ _).pt
    have hU0:u (η j,q)≠0:=(hRet j q (hr'R hq) 0 (subset_closure hW0)).1
    refine ⟨hΦJ,?_,?_⟩
    · intro z
      have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
      have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
      have hDJz:Joint (fun n w=>D (η j,v n) (R (η j) w))
          (fun w=>D (η j,q) (R (η j) w)) z:=
        (hDJ (R (η j) z)).at hfst (((R (η j)).continuous.tendsto z).comp hsnd)
      exact (hUJ.comp hfst).mul (hDJz.sub (hD0.comp hfst))
    · intro z
      have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
      have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
      have hArg:Tendsto (fun p:ℕ × ℂ=>D (η j,v p.1) (R (η j) 0)+(u (η j,v p.1))⁻¹*p.2)
          (atTop×ˢ𝓝 z) (𝓝 (D (η j,q) (R (η j) 0)+(u (η j,q))⁻¹*z)):=
        (hD0.comp hfst).add (((hUJ.comp hfst).inv₀ hU0).mul hsnd)
      exact (R (η j)).symm.continuous.continuousAt.tendsto.comp ((hDI _).at hfst hArg)
  · intro q hq
    choose J κ L hJ hJ0 hJform hJy hJhol hJnorm hJeq hLeq hLhol hLinj using fun j=>hCharts j q hq
    have hNewMark:∀ᶠ j in atTop,dist (J j mark) (H mark)<δ:=Eventually.of_forall fun j=>by
      rw[hJform j mark]
      exact mem_ball.1 (hMarkNear (hGood j).1 (hNear q hq).1.1)
    exact actual_projection_boundary_pointwise hd hy hH0 hX hBase ha' haa hah hhb hbc hcξ had hce heh hCap
      hPlateau hHigh P (hr'P hq) (fun j=>hl (φ (η j))) (fun j=>hlNe (φ (η j)))
      (hlLim.comp (hφ.tendsto_atTop.comp hη.tendsto_atTop)) J κ L hJ hJ0 hJy hJhol hJnorm hLeq hLhol hLinj
      hε hIso hδ hm hmExt hMarkRatio (mem_ball.1 (hNear q hq).2) hNewMark (fun j=>g j q) hJeq
  · intro j q hq
    exact hCharts j q hq
end GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyJointData
