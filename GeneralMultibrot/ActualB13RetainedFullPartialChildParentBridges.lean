/- SOURCE ONLY. Actual common finite cut-family bridge: keep
the literal complete preceding rank caps and the partial selected
channel; the partial initial disk point is IDENTICAL to its
ordered rank endpoint. Proper points avoid all next flowers.
The terminal point is a physical limit, not a claimed disk limit. -/
module
public import GeneralMultibrot.ActualB13AllChildPartialRankBridge
public import GeneralMultibrot.ActualB13LiteralForwardFullPartialParentLift
public import GeneralMultibrot.ActualB13EveryChildCapsWithRetainedJ
public import GeneralMultibrot.ActualB13LiteralForwardFullPartialChildLift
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
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 8000000

theorem actual_retained_full_partial_child_parent_bridges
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
            (∀ε:ℝ,0<ε→∀ᶠ t in 𝓝[<] (1:ℝ),((W.g j).T (ζ t)).im<ε)∧
            ∃r:ℝ→ℂ,FullPath 𝔻 (G 0) 0 r∧
              EqOn ((V.W (n+1) (T.child n i j)).Φ∘r)
                (f^[e]∘actual_rank_partial_bridge Census k (T.cell (n+2)).y R.base.α (1/(d:ℝ)^P)) (Icc 0 1)∧
              ∃η:ℝ→ℂ,FullPath 𝔻 (W.p 0) (W.D.ψ (W.A.H (f^[e] ((T.cell (n+2)).y)))) η∧
                EqOn (W.σ∘η) (f^[e]∘actual_rank_partial_bridge Census k (T.cell (n+2)).y R.base.α (1/(d:ℝ)^P)) (Icc 0 1) :=by
  intro i₀ j₀ N P i₁ f A₀ W₀
  obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,hAll⟩:=
    actual_retained_ranked_partial_bridge_all_children R hm hϑ
  refine ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,?_⟩
  intro γ i j W e
  obtain ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
    ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hG1,hLow⟩:=hAll i j
  obtain ⟨S₀,hAngles,hMarks,hFirst,hL,hR,hPin⟩:=
    actual_every_child_caps_with_retained_J V hm n Census hCyc Base hzc hzm hzLim i j hJd hJm hJ0 hReturn
  have hz₀:ζ 0=S₀.u k:=hζDeck.trans (by simpa only [actual_deck_translate,hPin])
  have hζLim':Tendsto ζ (𝓝[>]0) (𝓝 (S₀.u k)):=by rw[←hz₀,hζ0];exact hζLim
  obtain ⟨Hchild⟩:=actual_phase_petal_host_data V (n+1) (T.child n i j)
  have hDiv:phaseDivider T (n+1) (T.child n i j)∈phaseHost T (n+1) (T.child n i j):=
    Hchild.hostPetals ((Hchild.petals (zeroChild T (n+1))).1
      (Hchild.petals (zeroChild T (n+1))).2.2.2.2.2.1)
  have hPsi0:(V.W (n+1) (T.child n i j)).Φ 0=f^[e] ((T.cell (n+2)).y):=by
    have he:=Hchild.physical _ hDiv
    rw[Hchild.divider] at he
    exact he
  have hLift:=actual_literal_forward_full_partial_child_lift hc.1 Census
    (V.full n i).data.B (V.full n i).data.D₂ S₀ hAngles hMarks hFirst
    hGd.continuousOn hGm hGphys k (T.cell (n+2)).y R.base.α
    hζm hζc hz₀ hζLim' hζP hG1 hPsi0
  let Child:=V.W (n+1) (T.child n i j)
  have hX:f^[e] ((T.cell (n+2)).y)∈T.K (n+1) (T.child n i j):=
    (GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
      (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2))
      (T.cell (n+1)) (T.cell (n+2)) (T.nest (n+1)) (T.child n i j)).2.2.1
  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ Child.Ω Child.p:=
    ⟨Child.cover.diff,Child.cover.maps,Child.cover.deriv_ne,Child.cover.lift⟩
  obtain ⟨hΨd,_⟩:=actual_filled_projection_regular Child.A Child.D hp sdiff_subset
  have hLnd:Tendsto (W.Φ∘ζ) (𝓝[<]1) (𝓝 (f^[e] ((T.cell (n+2)).y))):=by
    have ht:=((hΨd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp hG1)
    change Tendsto (Child.Φ ∘ G ∘ ζ) (𝓝[<](1:ℝ)) (𝓝 ((V.W (n+1) (T.child n i j)).Φ 0)) at ht
    rw[hPsi0] at ht
    refine ht.congr' ?_
    filter_upwards[Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hGphys _ (hζm ⟨ht.1.le,ht.2⟩)
  have hParent:=actual_literal_forward_full_partial_parent_lift hc W j Census S₀ hAngles hMarks
    hFirst k (T.cell (n+2)).y R.base.α hX hζm hζc hz₀ hζLim' hζP hLow hLnd
  obtain ⟨r,hr,hProj⟩:=hLift
  obtain ⟨η,hη,hProjParent⟩:=hParent
  exact ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
    ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hG1,hLow,r,hr,hProj,η,hη,hProjParent⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
