/- SOURCE ONLY. Actual common finite cut-family bridge: keep
the literal complete preceding rank caps and the partial selected
channel; the partial initial disk point is IDENTICAL to its
ordered rank endpoint. Proper points avoid all next flowers.
The terminal point is a physical limit, not a claimed disk limit. -/
module
public import GeneralMultibrot.ActualB13RankedPartialBridgeActualAssembly
public import GeneralMultibrot.ActualB13AllChildPinnedRectangle
public import GeneralMultibrot.ActualB13TowerAllAbsolutePhaseCapsWithExactPin
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.DynamicalRays (landing_mem_boundary)
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 8000000

theorem actual_retained_ranked_partial_bridge_all_children
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax)
    (hm:0<m)(hϑ:ϑ∈landingAngles d hd c (T.cell (n+2)).y):
    let i₀:=zeroPhase T n
    let j₀:=zeroChild T n
    let N:=T.cell (n+1)
    let P:=T.p (n+1)
    let i₁:Fin P:=⟨0,T.p_pos _⟩
    let f:=criticalIter d c
    let A₀:=(V.full n i₀).data
    let W₀:=V.W n i₀
    ∃Census:RawRankCensus hd c P N.y N.A N.B 1 (f '' littleFill (T.L (n+1))) (N.W i₁),
      (∀j,Census.w j=Census.v (rankSuccessor hd j))∧
      ∃zret:ℝ×ℝ→ℂ,
        ∃Base:StageRankedCapData Census (W₀.g j₀) W₀.Φ (A₀.Dyn.G^[T.q n]) zret m C,
          ContinuousOn zret (Icc N.A N.B×ˢIoo (0:ℝ) 1)∧
          MapsTo zret (Icc N.A N.B×ˢIoo (0:ℝ) 1) 𝔻∧
          (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,W₀.Φ (zret z)=physicalStrip hd c (z.2,z.1))∧
          Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
          ∃Ord:ActualRankOrdinaryInverseWitness (W₀.g j₀) (A₀.Dyn.G^[T.q n]) d,
      ∃k:Fin d,Census.Uall k<R.base.α∧R.base.α<Census.Vall k∧Base.left.j k=R.rawShift∧
      ∃G₀:ℂ→ℂ,
        Tendsto (fun t:ℝ=>G₀ (R.base.returned (R.base.β,t))) (𝓝[>]0) (𝓝 0)∧
      let γ:=directPhysicalRankCap hd c (Census.v k) (T.cell (n+2)).y (Census.Uall k) R.base.α (1/(d:ℝ)^P)
      ∀(i:Fin (T.p n))(j:Fin (T.q n)),
        let W:=V.W n i
        let e:=(T.child n i j).val
        ∃J Jchild G:ℂ→ℂ,
          DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
          (∀z∈𝔻,f^[P-e] (W.Φ (J z))=W₀.Φ z)∧
          (∀z∈𝔻,W.Φ (J z)=f^[i.val] (W₀.Φ ((A₀.Dyn.G^[T.q n-j.val]) z)))∧
          DifferentiableOn ℂ Jchild 𝔻∧MapsTo Jchild 𝔻 𝔻∧Jchild 0=0∧
          EqOn (G∘J∘R.base.D) (Jchild∘G₀) 𝔻∧
          ∃ζ:ℝ→ℂ,MapsTo ζ (Ico 0 1) 𝔻∧
            ContinuousOn ζ (Ioo 0 1)∧ζ 0=J (R.base.D 0)∧
            ζ 0=J (actual_deck_translate (W₀.g j₀) (Base.left.j k) 0)∧
            Tendsto ζ (𝓝[>]0) (𝓝 (J (R.base.D 0)))∧
            (∀t∈Ico (0:ℝ) 1,W.Φ (ζ t)=f^[e] (γ t))∧
            MapsTo (f^[e]∘γ) (Ico 0 1) (positivePostcritical d c)ᶜ∧
            DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
            dd 0 (G 0)≤Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m∧
            (∀z∈CanonicalQuadCore.S (W.childH j),
              (V.W (n+1) (T.child n i j)).p (G ((W.g j).T' z))=
                (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z))∧
            (∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=W.Φ z)∧
            capReturnTendsto G ζ∧
            (∀ε:ℝ,0<ε→∀ᶠ t in 𝓝[<] (1:ℝ),((W.g j).T (ζ t)).im<ε):=by
  intro i₀ j₀ N P i₁ f A₀ W₀
  let S:=Icc N.A N.B×ˢIoo (0:ℝ) 1
  let D:ℝ:=(d:ℝ)^P
  let L:=W₀.g j₀
  let I:=(V.full n i₀).data.Dyn.G^[T.q n]
  have hD:0<D:=by positivity
  obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,hPhases⟩:=
    actual_tower_all_absolute_phase_caps_with_exact_pin V hm n
  obtain ⟨k,hK,hLU,hUV⟩:=actual_retained_next_divider_literal_rank R hϑ Census
  let hp₀:GeneralMultibrot.CanonicalHyperbolic.Univ W₀.Ω W₀.p:=
    ⟨W₀.cover.diff,W₀.cover.maps,W₀.cover.deriv_ne,W₀.cover.lift⟩
  obtain ⟨hPd,hPreg⟩:=actual_filled_projection_regular W₀.A W₀.D hp₀ sdiff_subset
  have hPhi0:W₀.Φ 0=N.y:=by
    have hT:=((hPd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp R.retLim)
    have hL:Tendsto (fun t:ℝ=>physicalStrip hd c (t,N.A)) (𝓝[>]0) (𝓝 N.y):=by
      simp only [physicalStrip_eq_angle_ray]
      exact N.gap.1
    refine tendsto_nhds_unique hT (hL.congr' ?_)
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    exact (R.base.returnedPhysical (N.A,t) ⟨⟨le_rfl,N.gap.2.2.1.le⟩,ht⟩).symm
  have hPhi0G:W₀.Φ 0∈filledJuliaSet d c:=by
    rw[hPhi0]
    exact (isClosed_filledJuliaSet hd c).frontier_subset
      (landing_mem_boundary hd (globalChart d hd) hc.1 (norm_phaseAngle _) N.gap.1)
  have hI: DifferentiableOn ℂ I 𝔻:=
    (actual_physical_inverse_iterate (F:=f^[T.p n]) (R:=W₀.Φ)
      (V.full n i₀).data.Dyn.Gdiff (V.full n i₀).data.Dyn.Gmaps (V.full n i₀).data.Dyn.Gzero
      (actual_bush_inverse_physical_identity (by omega:0<d) (V.full n i₀).data.A
       (V.full n i₀).data.B (V.full n i₀).data.R (V.full n i₀).data.J (V.full n i₀).data.D₁
       (V.full n i₀).data.D₂ (V.full n i₀).data.hPow (V.full n i₀).data.Dyn) (T.q n)).1
  have hRawBack:∀z∈S,I (actual_deck_translate L R.rawShift (R.base.returned z))=
      R.base.returned ((z.1+Census.k k)/D,z.2/D):=by
    intro z hz
    have hraw : actual_deck_translate L R.rawShift (R.base.returned z) = R.base.raw z :=
      (R.rawDeck z hz).symm
    rw [hraw,hK]
    exact R.inverseRaw z hz
  let z₀:ℂ:=(Ord.ε/2:ℝ)*Complex.I
  have hz₀:z₀∈CanonicalQuadCore.S Ord.ε:=by
    simpa [z₀,CanonicalQuadCore.S] using Ord.epsPos
  have hShift:=actual_same_raw_band_deck_from_rectangle Census L Base.left hI hPd hPreg
    N.gap.2.2.1.le (T.p_pos (n+1)) hc.1 hPhi0G R.retCont hzc R.base.returnedMap R.base.returnedPhysical
    hzP R.retLim hzLim k hRawBack Ord.σMaps Ord.UMaps Ord.σPeriod Ord.UPeriod Ord.inverse
    (CanonicalQuadCore.S_mono Ord.epsLe) hz₀
  obtain ⟨G₀,hG₀d,hG₀m,hG₀near,hG₀phys,hG₀pin,hG₀Low,hAll⟩:=actual_B13_squares_sheet_forward_of_retained_tuple X R.base
  refine ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift.symm,G₀,hG₀Low,?_⟩
  intro γ i j W e
  obtain ⟨J',Jchild,G,hJ'd,hJ'm,hJ'0,hChildd,hChildm,hChild0,hGd,hGm,hGnear,hSheet,hGphys,hSquare,hFwd',hReturn',hParentLow⟩:=hAll i j
  obtain ⟨hZm,hZc,hZp⟩:=actual_retained_rectangle_all_child_phase R i j hJ'd hJ'm hFwd' hReturn'
  let Z:=J'∘R.base.D∘R.base.returned
  let τ:=fun t:ℝ=>(D*directCapAngle (Census.Uall k) R.base.α t-(R.base.k:ℝ),directCapPotential t)
  have hCU:D*Census.Uall k=N.A+R.base.k:=by rw[←hK];exact Census.left k
  have hCA:D*R.base.α≤N.B+R.base.k:=by
    rw[←hK,←Census.right]
    exact mul_le_mul_of_nonneg_left hUV.le hD.le
  have hτ:MapsTo τ (Ioo (0:ℝ) 1) S:=by
    intro t ht
    have hθ:=directCapAngle_mem hLU.le t
    have hL:=mul_le_mul_of_nonneg_left hθ.1 hD.le
    have hR:=mul_le_mul_of_nonneg_left hθ.2 hD.le
    exact ⟨⟨by dsimp[τ];linarith,by dsimp[τ];linarith⟩,directCapPotential_mem ht⟩
  let ζ:=fun t:ℝ=>if t=0 then J' (R.base.D 0) else Z (τ t)
  have hζ0:ζ 0=J' (R.base.D 0):=by simp[ζ]
  have hZLim:Tendsto (fun t:ℝ=>Z (N.A,t)) (𝓝[>]0) (𝓝 (J' (R.base.D 0))):=by
    have hT:=((R.base.Ddiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp R.retLim)
    have hU:=((hJ'd.differentiableAt (isOpen_ball.mem_nhds (R.base.Dmaps (mem_ball_self one_pos)))).continuousAt.tendsto.comp hT)
    exact hU
  have hζLim:Tendsto ζ (𝓝[>]0) (𝓝 (J' (R.base.D 0))):=hZLim.congr' (by
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with t ht
    obtain ⟨hθ,hT⟩:=directCap_beg (Census.Uall k) R.base.α ht.2.le
    simp[ζ,τ,ht.1.ne',hθ,hT,hCU])
  have hD0:R.base.D 0=actual_deck_translate L R.rawShift 0:=by
    have hRaw:=actual_retained_raw_rectangle_eq R
    have hT:=((R.base.Ddiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp R.retLim)
    have hU:=(((actual_deck_translate_diff L R.rawShift).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp R.retLim)
    apply tendsto_nhds_unique hT
    refine hU.congr' ?_
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    have hz:(N.A,t)∈S:=⟨⟨le_rfl,N.gap.2.2.1.le⟩,ht⟩
    change actual_deck_translate L R.rawShift (R.base.returned (N.A,t)) = R.base.D (R.base.returned (N.A,t))
    exact (R.rawDeck _ hz).symm.trans (hRaw hz).symm
  have hζDeck:ζ 0=J' (actual_deck_translate L (Base.left.j k) 0):=by rw[hζ0,hD0,hShift]
  have hζm:MapsTo ζ (Ico 0 1) 𝔻:=by
    intro t ht
    rcases ht.1.eq_or_lt with e|ht0
    · have e':t=0:=e.symm
      rw[e',hζ0];exact hJ'm (R.base.Dmaps (mem_ball_self one_pos))
    · simp only[ζ,ht0.ne',if_false]
      exact hZm (hτ ⟨ht0,ht.2⟩)
  have hζc:ContinuousOn ζ (Ioo 0 1):=by
    apply (hZc.comp (by unfold τ directCapAngle directCapPotential;fun_prop) hτ).congr
    intro t ht
    simp[ζ,ht.1.ne',Z]
  have hζp:∀t∈Ioo (0:ℝ) 1,W.Φ (ζ t)=f^[e] (γ t):=by
    intro t ht
    have hθ:=hZp _ (hτ ht)
    have hTs:0<(1/D)*directCapPotential t:=mul_pos (one_div_pos.2 hD) (directCapPotential_mem ht).1
    have hPi:e≤P:=(T.child n i j).isLt.le
    have hD':D=(d:ℝ)^e*(d:ℝ)^(P-e):=by dsimp[D];rw[←pow_add,show e+(P-e)=P by omega]
    have hE:(d:ℝ)^e*((1/D)*directCapPotential t)=directCapPotential t/(d:ℝ)^(P-e):=by
      rw[hD'];field_simp
    have hAng:(D*directCapAngle (Census.Uall k) R.base.α t-(R.base.k:ℝ)+R.base.k)/(d:ℝ)^(P-e)=
      (d:ℝ)^e*directCapAngle (Census.Uall k) R.base.α t:=by rw[sub_add_cancel,hD'];field_simp
    simp only[ζ,ht.1.ne',if_false]
    rw[hθ]
    simp only [τ]
    dsimp only [P] at hAng
    rw [hAng]
    rw[show γ t=directPhysicalStrip hd c ((1/D)*directCapPotential t,directCapAngle (Census.Uall k) R.base.α t) by
      simp[γ,D,directPhysicalRankCap,ht.1.ne',ht.2.ne],
      directPhysicalStrip_iterate hd hc.1 hTs e,hE,physicalStrip_eq_angle_ray]
    rfl

  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ W.Ω W.p:=⟨W.cover.diff,W.cover.maps,W.cover.deriv_ne,W.cover.lift⟩
  obtain ⟨hWpd,_⟩:=actual_filled_projection_regular W.A W.D hp sdiff_subset
  have hStart:W.Φ (ζ 0)=f^[e] (γ 0):=by
    have h1:Tendsto (W.Φ∘ζ) (𝓝[>]0) (𝓝 (W.Φ (ζ 0))):=by
      rw[hζ0]
      exact (hWpd.differentiableAt (isOpen_ball.mem_nhds (hJ'm (R.base.Dmaps (mem_ball_self one_pos))))).continuousAt.tendsto.comp hζLim
    have hScale:Tendsto (fun t:ℝ=>(1/D)*t) (𝓝[>]0) (𝓝[>]0):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · have hT := (continuous_const.mul continuous_id : Continuous (fun t:ℝ=>(1/D)*t)).tendsto (0:ℝ)
        change Tendsto (fun t : ℝ => (1/D)*t) (𝓝 (0:ℝ)) (𝓝 ((1/D)*0)) at hT
        rw [mul_zero] at hT
        exact hT.mono_left nhdsWithin_le_nhds
      · filter_upwards[self_mem_nhdsWithin] with t ht
        exact mul_pos (one_div_pos.2 hD) ht
    have hLand0:Tendsto (fun t:ℝ=>directPhysicalStrip hd c (t,Census.Uall k)) (𝓝[>]0) (𝓝 (Census.v k)):=Census.vLand k
    have hLand:Tendsto γ (𝓝[>]0) (𝓝 (γ 0)):=by
      rw[show γ 0=Census.v k by simp[γ,directPhysicalRankCap]]
      refine (hLand0.comp hScale).congr' ?_
      filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with t ht
      obtain ⟨hθ,hT⟩:=directCap_beg (Census.Uall k) R.base.α ht.2.le
      have ht1:t≠1:=by linarith[ht.2]
      simp[γ,directPhysicalRankCap,ht.1.ne',ht1,hθ,hT,D]
    have h2:Tendsto (f^[e]∘γ) (𝓝[>]0) (𝓝 (f^[e] (γ 0))):=
      ((iterate_holo d c e).continuous.continuousAt.tendsto.comp hLand)
    exact tendsto_nhds_unique h1 (h2.congr' (by
      filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
      exact (hζp t ht).symm))
  have hProper:∀t∈Ico (0:ℝ) 1,W.Φ (ζ t)=f^[e] (γ t):=by
    intro t ht
    rcases ht.1.eq_or_lt with h|ht0
    · rw[←h];exact hStart
    · exact hζp t ⟨ht0,ht.2⟩
  have hSafe:MapsTo (f^[e]∘γ) (Ico 0 1) (positivePostcritical d c)ᶜ:=by
    intro t ht
    rw[Function.comp_apply,←hProper t ht]
    exact actual_B8_projection_avoids_full_positive_orbit hc W (hζm ht)
  refine ⟨J',Jchild,G,hJ'd,hJ'm,hJ'0,hReturn',hFwd',hChildd,hChildm,hChild0,hSquare,ζ,hζm,hζc,hζ0,hζDeck,hζLim,hProper,hSafe,hGd,hGm,hGnear,hSheet,hGphys,?_,?_⟩
  · have hChildLow:Tendsto (fun t:ℝ=>Jchild (G₀ (R.base.returned (R.base.β,t))))
        (𝓝[>]0) (𝓝 0):=by
      have hT:=((hChildd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp hG₀Low)
      rwa[hChild0] at hT
    have hChange:Tendsto (fun t:ℝ=>1-t) (𝓝[<]1) (𝓝[>]0):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · have hT := (continuous_const.sub continuous_id : Continuous (fun t:ℝ=>1-t)).tendsto (1:ℝ)
        change Tendsto (fun t : ℝ => 1-t) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ)-1)) at hT
        rw [sub_self] at hT
        exact hT.mono_left nhdsWithin_le_nhds
      · filter_upwards[self_mem_nhdsWithin] with t ht;exact sub_pos.2 ht
    refine (hChildLow.comp hChange).congr' ?_
    filter_upwards[Ioo_mem_nhdsLT (show (2/3:ℝ)<1 by norm_num)] with t ht
    have ht0:0<t:=by linarith[ht.1]
    have ht'':1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.2 ht.2,by linarith⟩
    obtain ⟨hAngle,hPotential⟩:=directCap_end (Census.Uall k) R.base.α ht.1.le
    have hβ:D*R.base.α-R.base.k=R.base.β:=R.base.beta.symm
    have hτ':τ t=(R.base.β,1-t):=by simp[τ,hAngle,hPotential,hβ]
    have he:R.base.returned (R.base.β,1-t)∈𝔻:=R.base.returnedMap ⟨R.base.betaI,ht''⟩
    change Jchild (G₀ (R.base.returned (R.base.β,1-t)))=G (ζ t)
    rw[show ζ t=J' (R.base.D (R.base.returned (R.base.β,1-t))) by simp[ζ,ht0.ne',Z,hτ']]
    exact (hSquare he).symm

  · intro ε hε
    have hChange:Tendsto (fun t:ℝ=>1-t) (𝓝[<]1) (𝓝[>]0):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · have hT := (continuous_const.sub continuous_id : Continuous (fun t:ℝ=>1-t)).tendsto (1:ℝ)
        change Tendsto (fun t : ℝ => 1-t) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ)-1)) at hT
        rw [sub_self] at hT
        exact hT.mono_left nhdsWithin_le_nhds
      · filter_upwards[self_mem_nhdsWithin] with t ht;exact sub_pos.2 ht
    have hLow:=hChange.eventually (hParentLow ε hε)
    filter_upwards[hLow,Ioo_mem_nhdsLT (show (2/3:ℝ)<1 by norm_num)] with t hL ht
    have ht0:0<t:=by linarith[ht.1]
    obtain ⟨hAngle,hPotential⟩:=directCap_end (Census.Uall k) R.base.α ht.1.le
    have hβ:D*R.base.α-R.base.k=R.base.β:=R.base.beta.symm
    have hτ':τ t=(R.base.β,1-t):=by simp[τ,hAngle,hPotential,hβ]
    simpa[ζ,ht0.ne',Z,hτ'] using hL

end GeneralMultibrot.ActualNormalizedFilledEnd
