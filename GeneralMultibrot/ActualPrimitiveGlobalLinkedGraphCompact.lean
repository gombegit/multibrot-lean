/-
Actual global linked primitive eligibility graph compactness, with
uniform original frames obtained before any chart or own-copy
recognition. Replaces the weak-chart-specific endpoint in the
current compactness proof by the global frame-limit recovery.

Jaswal, The size of primitive copies of the Multibrot sets and
local connectivity , DOI 10.5281/zenodo.25428419,
Lemma 4.2(a)–(c). SOURCE ONLY until kernel checked.
-/
module
public import GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
public import GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
public import GeneralMultibrot.ActualPrimitiveLiteralCorridorScaleFloor
public import GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRawLimit
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
public import Mathlib.Topology.Sequences
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveLiteralCorridorScaleFloor
open GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
open GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRawLimit GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
set_option maxHeartbeats 7000000
set_option autoImplicit false

theorem actual_global_linked_graph_limit_and_core {d n:ℕ}(hd:2≤d)(hp:2≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {q:ℕ→ℂ × ℂ}{q₀:ℂ × ℂ}
    (hLim:Tendsto q atTop (𝓝 q₀))
    (R:∀j,MarkedReturnData d (n+1) (q j).1)
    (hData:∀j,(q j).2∈Y∧(q j).1∈multibrotSet d∧
        (∀i<n+1,∀k<n+1,i≠k→Disjoint ((criticalIter d (q j).1)^[i] ''littleFill (R j).L)
          ((criticalIter d (q j).1)^[k] ''littleFill (R j).L))∧
        (∀V:Set ℂ,IsOpen V→littleFill (R j).L⊆V→Linked d (n+1) (q j).1 V a)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
          J ''littleFill (R j).L=filledJuliaSet d (q j).2∧
          ∃O:Set ℂ,IsOpen O∧littleFill (R j).L⊆O∧
            (∀z∈O,J ((criticalIter d (q j).1)^[n+1] z)=criticalIter d (q j).2 (J z))∧
            (∀ᵐ z:ℂ,z∈littleFill (R j).L→DifferentiableAt ℂ J z)):
    ∃R₀:MarkedReturnData d (n+1) q₀.1,
      q₀∈GlobalLinkedGraph d (n+1) a Y∧
      ∀Q:Set ℂ,IsOpen Q→
        (fun z:ℂ=>(scalePolynomial d n σ).eval q₀.1*z) ''littleFill R₀.L⊆Q→
        ∀ᶠ j in (hyperfilter ℕ:Filter ℕ),
          (fun z:ℂ=>(scalePolynomial d n σ).eval (q j).1*z) ''littleFill (R j).L⊆Q:=by
  let A:ℂ→ℂ:=fun c=>(scalePolynomial d n σ).eval c
  have hA:Continuous A:=(scalePolynomial d n σ).continuous
  have hcSeq:Tendsto (fun j=>(q j).1) atTop (𝓝 q₀.1):=
    continuous_fst.continuousAt.tendsto.comp hLim
  have hySeq:Tendsto (fun j=>(q j).2) atTop (𝓝 q₀.2):=
    continuous_snd.continuousAt.tendsto.comp hLim
  have hYa(j:ℕ):(q j).2∈Y:=(hData j).1
  have hMc(j:ℕ):(q j).1∈multibrotSet d:=(hData j).2.1
  choose hSep hLink J β hJ hJ0 hImg O hO hKO hConj hAE using fun j=>(hData j).2.2
  have hY₀:q₀.2∈Y:=hY.isClosed.mem_of_tendsto hySeq (Eventually.of_forall hYa)
  obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=hFrames
  have hEvery(j:ℕ):∃T:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n+1) (q j).1,
      let α:=A (q j).1
      α≠0∧T.P=actualReturn d n σ (q j).1∧T.a=(q j).2∧
      T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
      fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill (R j).L∧
      R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n+1→Disjoint ((criticalIter d (q j).1)^[i] ''R'.L.U) R'.L.V)∧
      (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) (q j).1 U a):=
    hFrame le_rfl le_rfl le_rfl le_rfl hp hσ (hMc j) (R j) (hSep j) (hLink j)
      (hYa j) (J j) (β j) (hJ j) (hJ0 j) (hImg j) (hO j) (hKO j) (hConj j) (hAE j)
  choose T R' hSc hPoly hLabel hFU hFV hK hSame hRoom hPhase hLinked using hEvery
  let l:Ultrafilter ℕ:=hyperfilter ℕ
  have hl:(l:Filter ℕ)≤atTop:=Nat.hyperfilter_le_atTop
  have hc:Tendsto (fun j=>(q j).1) l (𝓝 q₀.1):=hcSeq.mono_left hl
  have hy:Tendsto (fun j=>(T j).a) l (𝓝 q₀.2):=
    (hySeq.mono_left hl).congr (fun j=>(hLabel j).symm)
  have hFloor(j:ℕ):b/16≤‖A (q j).1‖:=
    actual_literal_corridor_scale_floor (T j) (R' j) (hFV j) (hRoom j)
  have hFloor0:b/16≤‖A q₀.1‖:=le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hA.continuousAt.tendsto.comp hc).norm) (Eventually.of_forall hFloor)
  have hA₀:A q₀.1≠0:=norm_ne_zero_iff.1 (ne_of_gt ((div_pos hb (by norm_num)).trans_le hFloor0))
  have hPhaseN:∀ᶠ j in l,∀i,0 < i → i<n+1→
    Disjoint (phase d i (q j).1 (A (q j).1) '' ((T j).L.source.φ ''ball (0:ℂ) 1))
      ((T j).L.target.φ ''ball (0:ℂ) 1):=by
    apply Eventually.of_forall
    intro j i hi hip
    rw[(T j).L.source.φb.image_eq,(T j).L.target.φb.image_eq,hFU j,hFV j]
    exact actual_normalized_phase_disjoint_of_physical (hSc j) (hPhase j i hi hip)
  let F(j:ℕ):ℂ→ℂ:=(T j).P
  let L(j:ℕ):Frame d (F j):=(T j).L
  let a(j:ℕ):ℂ:=(T j).a
  let J₀(j:ℕ):ℂ≃ₜℂ:=(T j).J
  let β₀(j:ℕ):BeltramiCoeff:=(T j).β
  let O(j:ℕ):Set ℂ:=(T j).O
  have hZero(j:ℕ):(0:ℂ)∈fill (L j):=(T j).zero
  have hSrcLo(j:ℕ):b≤‖deriv (L j).source.φ 0‖:=(T j).fLo
  have hSrcHi(j:ℕ):‖deriv (L j).source.φ 0‖≤B:=(T j).fHi
  have hTarLo(j:ℕ):b≤‖deriv (L j).target.φ 0‖:=(T j).gLo
  have hTarHi(j:ℕ):‖deriv (L j).target.φ 0‖≤B:=(T j).gHi
  have hCrit(j:ℕ):‖F j 0‖≤C:=(T j).critical
  have hNest(j:ℕ):(L j).U⊆(L j).target.φ ''closedBall (0:ℂ) ρ:=(T j).nest
  have hJet(j:ℕ):(deriv (L j).source.φ 0)^d=(L j).ω*deriv (L j).target.φ 0:=(T j).jet
  have ha(j:ℕ):a j∈Y:=(T j).label
  have hJ₀(j:ℕ):IsQCAnalytic (J₀ j) (β₀ j):=(T j).qc
  have hJ₀0(j:ℕ):J₀ j 0=0:=(T j).center
  have hMap(j:ℕ):J₀ j ''fill (L j)=filledJuliaSet d (a j):=(T j).img
  have hO(j:ℕ):IsOpen (O j):=(T j).Oopen
  have hKO(j:ℕ):fill (L j)⊆O j:=(T j).core
  have hConj(j:ℕ)(z:ℂ)(hz:z∈O j):J₀ j (F j z)=criticalIter d (a j) (J₀ j z):=(T j).conj z hz
  have hAE(j:ℕ):∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (J₀ j) z:=(T j).ae
  let f j:ℂ→ℂ:=(L j).source.φ
  let g j:ℂ→ℂ:=(L j).target.φ
  have hCut(j:ℕ):∀z∈closure (L j).U,‖(L j).target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (g j ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((L j).target.φd.continuousOn.mono (closedBall_subset_ball hρ1))
    have hCl:closure (L j).U⊆g j ''closedBall (0:ℂ) ρ:=closure_minimal (hNest j) hCompact.isClosed
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCl hz
    change ‖(L j).target.ψ ((L j).target.φ w)‖≤ρ
    rw[(L j).target.right w (closedBall_subset_ball hρ1 hw)]
    exact mem_closedBall_zero_iff.1 hw
  have hRat(j:ℕ):‖deriv (g j) 0‖≤(B/b)*‖deriv (f j) 0‖:=by
    calc ‖deriv (g j) 0‖≤B:=hTarHi j
      _=(B/b)*b:=by field_simp
      _≤_:=
        mul_le_mul_of_nonneg_left (hSrcLo j) (div_pos hB hb).le
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_framed_hybrid_exact_connected_label hd hρ hρ1 (div_pos hB hb) (by norm_num:0<(1:ℝ))
  have hEvery(j:ℕ):∃Wf:Set ℂ,IsOpen Wf∧fill (L j)⊆Wf∧Wf⊆(L j).U∧
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''fill (L j)=filledJuliaSet d (a j)∧
      (∀z∈Wf,J (F j z)=criticalIter d (a j) (J z))∧
      (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ J z)∧
      {w|greenPotential d (a j) w<1/(d:ℝ)}⊆J ''Wf:=
    hGen (L j) (hZero j) (hCut j) (hRat j) (hYM (ha j)) (J₀ j) (β₀ j)
      (hJ₀ j) (hJ₀0 j) (hMap j) (hO j) (hKO j) (hConj j) (hAE j)
  choose Wf hW hKW hWU J β hJ hJK hJ0 hJImg hConjJ hAEJ hGreen using hEvery
  have hJG(j:ℕ):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  obtain ⟨bK,CK,hbK,hCK,hAnch⟩:=actual_uniform_framed_core_anchors hd hb hB hC.le hρ hρ1
  have hCore(j:ℕ):fill (L j)⊆closedBall (0:ℂ) CK∧(∃z∈fill (L j),bK≤‖z‖):=
    hAnch (L j) (hZero j) (hSrcLo j) (hTarHi j) (hCrit j) (hNest j)
  have hξ:0<1/(d:ℝ):=div_pos one_pos (by exact_mod_cast (show 0<d by omega))
  have hRoom(j:ℕ)(z:ℂ)(hz:greenPotential d (a j) (J j z)<1/(d:ℝ)):z∈Wf j:=by
    obtain ⟨w,hw,he⟩:=hGreen j hz
    exact (J j).injective he ▸ hw
  have hF(j:ℕ):DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B:=
    ⟨(L j).source.φd,(L j).source.φb.injOn,by change ‖(L j).source.φ 0‖≤C;rw[(L j).source.φ0,norm_zero];exact hC.le,
      hSrcLo j,hSrcHi j⟩
  have hG(j:ℕ):DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B:=
    ⟨(L j).target.φd,(L j).target.φb.injOn,by change ‖(L j).target.φ 0‖≤C;rw[(L j).target.φ0];exact hCrit j,
      hTarLo j,hTarHi j⟩
  obtain ⟨P,L₀,u,H,βH,N,hu,hulim,hH,hH0,hHM,hN,hKN,hNU,hConjH,hAEH,hP,hfLim,hgLim,
    hω,hjet,hPLim,hKupper,hCap,Jraw,hRaw0,hRawFill,hRawJoint,hRawInv⟩:=
    actual_corridor_atlas_frame_raw_limit l hd hb hρ1 hF hG
      (fun j=>by change (L j).source.φ ''ball 0 1⊆_;rw[(L j).source.φb.image_eq];exact hNest j)
      (fun j=>(L j).source.φ0) (fun j=>(L j).phase) hJet (fun j=>(L j).power)
      hY hYM hClass ha hJG hJ0 hJImg hJ hAEJ hbK (fun j=>(hCore j).1) (fun j=>(hCore j).2) hξ
      (fun j z hz=>by change z∈(L j).source.φ ''ball 0 1;rw[(L j).source.φb.image_eq];exact hWU j (hRoom j z hz))
      (fun j z hz=>hConjJ j z (hRoom j z hz))
  have huy:u=q₀.2:=tendsto_nhds_unique hulim hy
  have hFillY:H ''fill L₀=filledJuliaSet d q₀.2:=huy ▸ hHM
  have hZeroY:(0:ℂ)∈filledJuliaSet d q₀.2:=(mem_multibrotSet_iff_zero_mem_filled d _).1 (hYM hY₀)
  have hK0:(0:ℂ)∈fill L₀:=by
    obtain ⟨z,hz,he⟩:=hFillY.symm ▸ hZeroY
    exact (H.injective (he.trans hH0.symm)) ▸ hz
  have hEq:EqOn P (phase d (n+1) q₀.1 (A q₀.1)) L₀.U:=by
    intro z hz
    have h1:=hPLim.tendsto_at hz
    have h2:Tendsto (fun j=>phase d (n+1) (q j).1 (A (q j).1) z) l
        (𝓝 (phase d (n+1) q₀.1 (A q₀.1) z)):=
      actual_phase_moving_point_tendsto hc (hA.continuousAt.tendsto.comp hc) hA₀ tendsto_const_nhds
    exact tendsto_nhds_unique h1 (h2.congr fun j=>by
      change (actualReturn d n σ (q j).1) z=(T j).P z
      rw[hPoly j])
  obtain ⟨r,hr,hCoreRoom⟩:=hCap
  have hUpper:∀Q:Set ℂ,IsOpen Q→fill L₀⊆Q→
    ∀ᶠ j in l,(fun z:ℂ=>A (q j).1*z) ''littleFill (R' j).L⊆Q:=by
    intro Q hQ hKQ
    exact (hKupper Q hQ hKQ).mono (fun j hj=>hK j ▸ hj)
  obtain ⟨R₀,hK₀,hGraph,hEv⟩:=actual_raw_normalized_frame_limit_global_witness hd (by omega:0<n+1)
    hc hY₀ A hA hA₀ R' hLinked (fun j=>(hG j).1) (fun j=>(hG j).2.1)
    hPhaseN L₀ hEq hfLim hgLim hK0 hr.1.le hr.2 hCoreRoom hUpper
    H βH hH hH0 hFillY hN hKN hNU (fun z hz=>huy ▸ hConjH z hz) hAEH
  exact ⟨R₀,hGraph,fun Q hQ hKQ=>(hEv Q hQ hKQ).mono (fun j hj=>hSame j ▸ hj)⟩

theorem actual_global_linked_graph_compact {d n:ℕ}(hd:2≤d)(hp:2≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1):
    IsCompact (GlobalLinkedGraph d (n+1) a Y):=by
  let E:=GlobalLinkedGraph d (n+1) a Y
  have hClosed:IsClosed E:=by
    apply IsSeqClosed.isClosed
    intro q q₀ hq hLim
    have hData(j:ℕ):(q j).2∈Y∧(q j).1∈multibrotSet d∧
      ∃R:MarkedReturnData d (n+1) (q j).1,
        (∀i<n+1,∀k<n+1,i≠k→Disjoint ((criticalIter d (q j).1)^[i] ''littleFill R.L)
          ((criticalIter d (q j).1)^[k] ''littleFill R.L))∧
        (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d (n+1) (q j).1 V a)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
          J ''littleFill R.L=filledJuliaSet d (q j).2∧
          ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
            (∀z∈O,J ((criticalIter d (q j).1)^[n+1] z)=criticalIter d (q j).2 (J z))∧
            (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z):=hq j
    choose R hR using fun j=>(hData j).2.2
    obtain ⟨R₀,hGraph,_⟩:=actual_global_linked_graph_limit_and_core hd hp σ hσ a hFrames hY hYM hClass hLim R
      (fun j=>⟨(hData j).1,(hData j).2.1,hR j⟩)
    exact hGraph
  have hBound:E⊆closedBall (0:ℂ) 2×ˢY:=by
    intro q hq
    exact ⟨multibrotSet_subset_closedBall hd hq.2.1,hq.1⟩
  exact ((isCompact_closedBall (0:ℂ) 2).prod hY).of_isClosed_subset hClosed hBound

end GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
