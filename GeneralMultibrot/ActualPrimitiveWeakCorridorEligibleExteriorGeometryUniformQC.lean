/- Closedness of the actual weak-eligible graph over the compact
boundary-to-center model corridor. The input frames are actual
original returns or exact eligible recovered returns, with their
literal old physical source trap. The output is a genuine same-
center original polynomial-like return, not a scalar-zero proxy. -/
module
public import GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
public import GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameExteriorLimit
public import GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit
public import GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
open GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameExteriorLimit
open GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveOOWeakClosure GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleExteriorGeometryUniformQC
set_option maxHeartbeats 5000000

theorem actual_weak_corridor_eligible_exterior_geometry_uniform_QC {ι:Type*}(l:Ultrafilter ι){d p:ℕ}
    (hd:2≤d)(hp:0<p){Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (A:ℂ→ℂ)(hA:Continuous A){Lcap:ℝ}{Up:Set ℂ}{a₀ c₀ y:ℂ}
    (W:Weak d p A (X.nr d p A) X.R Lcap Up X.Q X.H (closure X.W) a₀ c₀)
    {c:ι→ℂ}(hc:Tendsto c l (𝓝 c₀))
    (T:ι→CorridorFrame d Y b B C ρ)
    (hy:Tendsto (fun j=>(T j).a) l (𝓝 y))
    (hPoly:∀j,(T j).P=normalizedReturn d p A (c j))
    (hOldTrap:∀j,fill (T j).L⊆closure X.W):
    ∃P:ℂ→ℂ,∃L₀:Frame d P,∃H:ℂ≃ₜℂ,∃βH:BeltramiCoeff,∃N:Set ℂ,
      EqOn P (normalizedReturn d p A c₀) L₀.U∧
      TendstoLocallyUniformlyOn (fun j=>(T j).P) P l L₀.U∧
      IsQCAnalytic H βH∧H 0=0∧H ''fill L₀=filledJuliaSet d y∧
      IsOpen N∧fill L₀⊆N∧N⊆L₀.U∧
      (∀z∈N,H (P z)=criticalIter d y (H z))∧
      (∀ᵐ z:ℂ,z∈fill L₀→DifferentiableAt ℂ H z)∧
      (∀Q:Set ℂ,IsOpen Q→fill L₀⊆Q→∀ᶠ j in l,fill (T j).L⊆Q)∧
      ∃Jraw:ℂ≃ₜℂ,EqOn H Jraw (fill L₀)ᶜ∧
      ∃Δ≥1,∃J:ι→ℂ≃ₜℂ,∃β:ι→BeltramiCoeff,∃ξ>0,
        (∀j,IsQCAnalytic (J j) (β j))∧(∀j,(β j).K≤Δ)∧(∀j,J j 0=0)∧
        (∀j,J j ''fill (T j).L=filledJuliaSet d (T j).a)∧
        (∀j,∀ᵐ z:ℂ,z∈fill (T j).L→DifferentiableAt ℂ (J j) z)∧
        (∀j,{z:ℂ|greenPotential d (T j).a (J j z)<ξ}⊆(T j).L.U)∧
        (∀j z,greenPotential d (T j).a (J j z)<ξ→J j ((T j).P z)=criticalIter d (T j).a (J j z))∧
        (∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (Jraw z)))∧
        (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (Jraw.symm z)))∧
        ∃R:MarkedReturnData d p c₀,R.L.U=W.source.E∧R.L.V=W.source.V∧c₀∈multibrotSet d∧
          ((fun z:ℂ=>A c₀*z) ''littleFill R.L)=fill L₀∧
          (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c₀)^[i] ''littleFill R.L)
            ((criticalIter d c₀)^[j] ''littleFill R.L))∧
          (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c₀ V a₀):=by
  let F(j:ι):ℂ→ℂ:=(T j).P
  let L(j:ι):Frame d (F j):=(T j).L
  let a(j:ι):ℂ:=(T j).a
  let J₀(j:ι):ℂ≃ₜℂ:=(T j).J
  let β₀(j:ι):BeltramiCoeff:=(T j).β
  let O(j:ι):Set ℂ:=(T j).O
  have hZero(j:ι):(0:ℂ)∈fill (L j):=(T j).zero
  have hSrcLo(j:ι):b≤‖deriv (L j).source.φ 0‖:=(T j).fLo
  have hSrcHi(j:ι):‖deriv (L j).source.φ 0‖≤B:=(T j).fHi
  have hTarLo(j:ι):b≤‖deriv (L j).target.φ 0‖:=(T j).gLo
  have hTarHi(j:ι):‖deriv (L j).target.φ 0‖≤B:=(T j).gHi
  have hCrit(j:ι):‖F j 0‖≤C:=(T j).critical
  have hNest(j:ι):(L j).U⊆(L j).target.φ ''closedBall (0:ℂ) ρ:=(T j).nest
  have hJet(j:ι):(deriv (L j).source.φ 0)^d=(L j).ω*deriv (L j).target.φ 0:=(T j).jet
  have ha(j:ι):a j∈Y:=(T j).label
  have hJ₀(j:ι):IsQCAnalytic (J₀ j) (β₀ j):=(T j).qc
  have hJ₀0(j:ι):J₀ j 0=0:=(T j).center
  have hMap(j:ι):J₀ j ''fill (L j)=filledJuliaSet d (a j):=(T j).img
  have hO(j:ι):IsOpen (O j):=(T j).Oopen
  have hKO(j:ι):fill (L j)⊆O j:=(T j).core
  have hConj(j:ι)(z:ℂ)(hz:z∈O j):J₀ j (F j z)=criticalIter d (a j) (J₀ j z):=(T j).conj z hz
  have hAE(j:ι):∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (J₀ j) z:=(T j).ae
  classical
  let f j:ℂ→ℂ:=(L j).source.φ
  let g j:ℂ→ℂ:=(L j).target.φ
  have hCut(j:ι):∀z∈closure (L j).U,‖(L j).target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (g j ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((L j).target.φd.continuousOn.mono (closedBall_subset_ball hρ1))
    have hCl:closure (L j).U⊆g j ''closedBall (0:ℂ) ρ:=closure_minimal (hNest j) hCompact.isClosed
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCl hz
    change ‖(L j).target.ψ ((L j).target.φ w)‖≤ρ
    rw[(L j).target.right w (closedBall_subset_ball hρ1 hw)]
    exact mem_closedBall_zero_iff.1 hw
  have hRat(j:ι):‖deriv (g j) 0‖≤(B/b)*‖deriv (f j) 0‖:=by
    calc ‖deriv (g j) 0‖≤B:=hTarHi j
      _=(B/b)*b:=by field_simp
      _≤_:=
        mul_le_mul_of_nonneg_left (hSrcLo j) (div_pos hB hb).le
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_framed_hybrid_exact_connected_label hd hρ hρ1 (div_pos hB hb) (by norm_num:0<(1:ℝ))
  have hEvery(j:ι):∃Wf:Set ℂ,IsOpen Wf∧fill (L j)⊆Wf∧Wf⊆(L j).U∧
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''fill (L j)=filledJuliaSet d (a j)∧
      (∀z∈Wf,J (F j z)=criticalIter d (a j) (J z))∧
      (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ J z)∧
      {w|greenPotential d (a j) w<1/(d:ℝ)}⊆J ''Wf:=
    hGen (L j) (hZero j) (hCut j) (hRat j) (hYM (ha j)) (J₀ j) (β₀ j)
      (hJ₀ j) (hJ₀0 j) (hMap j) (hO j) (hKO j) (hConj j) (hAE j)
  choose Wf hW hKW hWU J β hJ hJK hJ0 hJImg hConjJ hAEJ hGreen using hEvery
  have hJG(j:ι):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  obtain ⟨bK,CK,hbK,hCK,hAnch⟩:=actual_uniform_framed_core_anchors hd hb hB hC hρ hρ1
  have hCore(j:ι):fill (L j)⊆closedBall (0:ℂ) CK∧(∃z∈fill (L j),bK≤‖z‖):=
    hAnch (L j) (hZero j) (hSrcLo j) (hTarHi j) (hCrit j) (hNest j)
  have hξ:0<1/(d:ℝ):=div_pos one_pos (by exact_mod_cast (show 0<d by omega))
  have hRoom(j:ι)(z:ℂ)(hz:greenPotential d (a j) (J j z)<1/(d:ℝ)):z∈Wf j:=by
    obtain ⟨w,hw,he⟩:=hGreen j hz
    exact (J j).injective he ▸ hw
  have hF(j:ι):DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B:=
    ⟨(L j).source.φd,(L j).source.φb.injOn,by change ‖(L j).source.φ 0‖≤C;rw[(L j).source.φ0,norm_zero];exact hC,
      hSrcLo j,hSrcHi j⟩
  have hG(j:ι):DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B:=
    ⟨(L j).target.φd,(L j).target.φb.injOn,by change ‖(L j).target.φ 0‖≤C;rw[(L j).target.φ0];exact hCrit j,
      hTarLo j,hTarHi j⟩
  obtain ⟨P,L₀,u,H,βH,N,hu,hulim,hH,hH0,hHM,hN,hKN,hNU,hConjH,hAEH,hP,hfLim,hgLim,
    hω,hjet,hPLim,hKupper,hCap,Jraw,hRaw0,hRawFill,hRawExt,hRawJoint,hRawInv⟩:=
    actual_corridor_atlas_frame_exterior_limit l hd hb hρ1 hF hG
      (fun j=>by change (L j).source.φ ''ball 0 1⊆_;rw[(L j).source.φb.image_eq];exact hNest j)
      (fun j=>(L j).source.φ0) (fun j=>(L j).phase) hJet (fun j=>(L j).power)
      hY hYM hClass ha hJG hJ0 hJImg hJ hAEJ hbK (fun j=>(hCore j).1) (fun j=>(hCore j).2) hξ
      (fun j z hz=>by change z∈(L j).source.φ ''ball 0 1;rw[(L j).source.φb.image_eq];exact hWU j (hRoom j z hz))
      (fun j z hz=>hConjJ j z (hRoom j z hz))
  have huy:u=y:=tendsto_nhds_unique hulim hy
  have hyM:y∈multibrotSet d:=huy ▸ hYM hu
  have hFillY:fill L₀=Jraw.symm ''filledJuliaSet d y:=huy ▸ hRawFill
  have hImgY:H ''fill L₀=filledJuliaSet d y:=huy ▸ hHM
  have hQb:Bornology.IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hQ:TauCeti.IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hRawBound(j:ι):(J j).symm ''filledJuliaSet d (a j)⊆closure X.W:=by
    have he:(J j).symm ''filledJuliaSet d (a j)=fill (L j):=by rw[←hJImg j,image_image];simp
    rw[he]
    exact hOldTrap j
  have hOldQ:fill L₀⊆X.Q:=by
    rw[hFillY]
    exact actual_model_hybrid_limit_inside_full_old_target l hd (fun j=>hYM (ha j))
      hy hRawInv isClosed_closure X.WQ hQ hRawBound
  have hEq:EqOn P (normalizedReturn d p A c₀) L₀.U:=by
    intro z hz
    have h1:=hPLim.tendsto_at hz
    have h2: Tendsto (fun j=>normalizedReturn d p A (c j) z) l
        (𝓝 (normalizedReturn d p A c₀ z)):=
      (normalized_return_parameter_continuousAt hA W.scale z).tendsto.comp hc
    exact tendsto_nhds_unique h1 (h2.congr fun j=>congrFun (hPoly j).symm z)
  have hK:IsCompact (fill L₀):=hFillY.symm ▸ (isCompact_filledJuliaSet hd y).image Jraw.symm.continuous
  have hKc:IsPreconnected (fill L₀):=hFillY.symm ▸
    ((connected_filledJulia_and_boundary hd hyM).1.isPreconnected).image _ Jraw.symm.continuous.continuousOn
  have hKf:IsPreconnected (fill L₀)ᶜ:=by
    rw[hFillY,←Jraw.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd y).isPreconnected.image _ Jraw.symm.continuous.continuousOn
  have hZeroY:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hyM
  have hK0:(0:ℂ)∈fill L₀:=hFillY.symm ▸
    ⟨0,hZeroY,Jraw.injective (by rw[Jraw.apply_symm_apply,hRaw0])⟩
  obtain ⟨v,hv,hvN⟩:=actual_model_uniform_filled_anchor hd hyM
  have hv0:v≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hvN))
  have hKn:(fill L₀).Nontrivial:=hFillY.symm ▸
    ⟨Jraw.symm 0,mem_image_of_mem _ hZeroY,Jraw.symm v,mem_image_of_mem _ hv,
      fun he=>hv0 (Jraw.symm.injective he).symm⟩
  obtain ⟨R,hRU,hRV,hM,hExact,hPhase,hLinked,J',β',hQC,hJ0',hJMap,Ophys,hOp,hOcore,hOconj,hHy⟩:=
    actual_weak_exact_hybrid_eligibility hd hp X A W hK hKc hKf hKn hK0 hOldQ
      hH hH0 hImgY hN hKN
      (fun z hz=>by rw[←hEq (hNU hz),←huy];exact hConjH z hz) hAEH
  refine ⟨P,L₀,H,βH,N,hEq,hPLim,hH,hH0,hImgY,hN,hKN,hNU,
    (fun z hz=>huy ▸ hConjH z hz),hAEH,hKupper,Jraw,hRawExt,
    Δ,hΔ,J,β,1/(d:ℝ),hξ,hJ,hJK,hJ0,hJImg,hAEJ,?_,?_,hRawJoint,hRawInv,
    R,hRU,hRV,hM,hExact,hPhase,hLinked⟩
  · intro j z hz
    exact hWU j (hRoom j z hz)
  · intro j z hz
    exact hConjJ j z (hRoom j z hz)
end GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleExteriorGeometryUniformQC
