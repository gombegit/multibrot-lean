/- SOURCE ONLY. Actual common finite cut-family bridge: keep
the literal complete preceding rank caps and the partial selected
channel; the partial initial disk point is IDENTICAL to its
ordered rank endpoint. Proper points avoid all next flowers.
The terminal point is a physical limit, not a claimed disk limit. -/
module
public import GeneralMultibrot.ActualB13RetainedFullPartialChildParentBridges
public import GeneralMultibrot.ActualB13ChoosePrescribedNativeAngle
public import GeneralMultibrot.ActualB13UniformActualChildDiameter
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

theorem actual_retained_full_partial_child_parent_prescribed_native
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax)
    (hm:0<m)(hC:0≤C)(hCx:0≤Cx)(hE:0≤Emax)
    {δ:ℝ}(hδ:0<δ)(hδAll:∀n i (j:Fin (T.q n)),δ≤Metric.diam
      ((V.W n i).D.ψ '' ((V.W n i).A.H '' T.K (n+1) (T.child n i j))))
    (hϑ:ϑ∈landingAngles d hd c (T.cell (n+2)).y):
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
            (∀u:Fin (T.q (n+1)),
              phaseAngle ((d:ℝ)^e*ϑ)=phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u)→
              ∃l:ℤ,|(l:ℝ)|≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*
                Real.exp (C+max (Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m) Cx))/Real.pi∧
              ∀z∈CanonicalQuadCore.S (W.childH j),
                G ((W.g j).T' z)=X.cross.G n i j u ((W.g j).T' (z+l)))∧
            capReturnTendsto G ζ∧
            (∀ε:ℝ,0<ε→∀ᶠ t in 𝓝[<] (1:ℝ),((W.g j).T (ζ t)).im<ε)∧
            ∃r:ℝ→ℂ,FullPath 𝔻 (G 0) 0 r∧
              EqOn ((V.W (n+1) (T.child n i j)).Φ∘r)
                (f^[e]∘actual_rank_partial_bridge Census k (T.cell (n+2)).y R.base.α (1/(d:ℝ)^P)) (Icc 0 1)∧
              ∃η:ℝ→ℂ,FullPath 𝔻 (W.p 0) (W.D.ψ (W.A.H (f^[e] ((T.cell (n+2)).y)))) η∧
                EqOn (W.σ∘η) (f^[e]∘actual_rank_partial_bridge Census k (T.cell (n+2)).y R.base.α (1/(d:ℝ)^P)) (Icc 0 1) :=by
  intro i₀ j₀ N P i₁ f A₀ W₀
  obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,hAll⟩:=
    actual_retained_full_partial_child_parent_bridges R hm hϑ
  refine ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,?_⟩
  intro γ i j W e
  obtain ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
    ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hG1,hLow,hLift⟩:=hAll i j
  have hCa:0≤Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m:=by
    have hM:0≤max C C':=hC.trans (le_max_left _ _)
    positivity
  refine ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
    ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,?_,hG1,hLow,hLift⟩
  intro u hu
  exact actual_retained_cross_pin_native_germ_bound_for_label X R.base i j hJm hChildd hChild0
    hGd hGm hGnear hG₀Low hGphys hSquare hForward hSheet u
    (actual_retained_angle_matches_prescribed_native_label R.base i j u hu)
    hδ hC hCx hCa (hδAll (n+1) (T.child n i j))

end GeneralMultibrot.ActualNormalizedFilledEnd
