/- All d genuine raw rank caps in every absolute phase of the
same retained B8 tower, with exact rank vertices and original
B8 deck calibration. All caps of each phase share one genuine
outer lift, including internal nonperiodic tips in degree d>2.
Reconstructed source; fresh kernel check mandatory. -/
module
public import GeneralMultibrot.ActualB13TowerStageCapsWithOrdinaryInverse
public import GeneralMultibrot.ActualB13TowerRankPhysicalGeometry
public import GeneralMultibrot.ActualB13TowerPhaseInverseFactors
public import GeneralMultibrot.ActualB13JointRingFactorControl
public import GeneralMultibrot.ActualB13AbsolutePhaseRankCapsWithExactInputPin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_tower_all_absolute_phase_caps_with_exact_pin {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0 < m)(n:ℕ):
    let i₀:=zeroPhase T n
    let j₀:=zeroChild T n
    let i₁:Fin (T.p (n+1)):=⟨0,T.p_pos (n+1)⟩
    let N:=T.cell (n+1)
    let f:=criticalIter d c
    let Q:=f ''littleFill (T.L (n+1))
    let A₀:=(V.full n i₀).data
    let W₀:=V.W n i₀
    ∃R:RawRankCensus hd c (T.p (n+1)) N.y N.A N.B 1 Q (N.W i₁),
      (∀j,R.w j=R.v (rankSuccessor hd j))∧
      ∃zret:ℝ×ℝ→ℂ,
        ∃Base:StageRankedCapData R (W₀.g j₀) W₀.Φ (A₀.Dyn.G^[T.q n]) zret m C,
          ContinuousOn zret (Icc N.A N.B×ˢIoo (0:ℝ) 1)∧
          MapsTo zret (Icc N.A N.B×ˢIoo (0:ℝ) 1) 𝔻∧
          (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,W₀.Φ (zret z)=physicalStrip hd c (z.2,z.1))∧
          Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
          ∃Ord:ActualRankOrdinaryInverseWitness (W₀.g j₀) (A₀.Dyn.G^[T.q n]) d,
          ∀i:Fin (T.p n),
            let A:=(V.full n i).data
            let W:=V.W n i
            ∃S₀:RelativePhysicalCapFamily (c:=c) hd A.B A.D₂ A.p ((d:ℝ)^i.val/(d:ℝ)^(T.p (n+1))) d,
              (∀j,S₀.U j=(d:ℝ)^i.val*R.Uall j∧S₀.V j=(d:ℝ)^i.val*R.Vall j)∧
              (∀j,S₀.x j=f^[i.val] (R.v j)∧S₀.y j=f^[i.val] (R.w j))∧
              S₀.u ⟨0,by omega⟩=0∧
              (∀j,dd 0 (S₀.u j)≤2*C+π*(d:ℝ)/m)∧
              (∀j,dd 0 (S₀.v j)≤2*C+π*((d+1:ℕ):ℝ)/m)∧
              ∃J:ℂ→ℂ,DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
                (∀z∈𝔻,W.Φ (J z)=f^[i.val] (W₀.Φ ((A₀.Dyn.G^[T.q n]) z)))∧
                (∀z∈𝔻,f^[T.p (n+1)-i.val] (W.Φ (J z))=W₀.Φ z)∧
                (∀j,S₀.u j=J ((W₀.g j₀).T' ((W₀.g j₀).T 0+Base.left.j j)))∧
              ∃u:Fin (T.q n),phaseAngle (A.Θ u)=phaseAngle ((d:ℝ)^i.val*N.A)∧
                ∀j:Fin d,
                  (∀t∈Ioo (0:ℝ) 1,S₀.cap j t∈A.l u '' S A.ring.h)∧
                  RelativeOuterAccessLift A.p A.ring.P A.ring.h
                    (A.D₂.ψ∘A.B.H∘landedPhysicalRay hd c (S₀.x j) (S₀.U j)) (S₀.u j) (A.l u)∧
                  RelativeOuterAccessLift A.p A.ring.P A.ring.h
                    (A.D₂.ψ∘A.B.H∘landedPhysicalRay hd c (S₀.y j) (S₀.V j)) (S₀.v j) (A.l u):=by
  intro i₀ j₀ i₁ N f Q A₀ W₀
  obtain ⟨R,hCyc,g,hgd,hgi,hga,hGK,zret,hzc,hzm,hzP,hzNorm,hzLim,⟨Base⟩,⟨Ord⟩⟩:=
    actual_tower_stage_caps_retained_with_ordinary_inverse V hm n
  have hGc:ContinuousOn (A₀.Dyn.G^[T.q n]) 𝔻:=
    (actual_physical_inverse_iterate (F:=f^[T.p n]) (R:=W₀.Φ)
      A₀.Dyn.Gdiff A₀.Dyn.Gmaps A₀.Dyn.Gzero
      (actual_bush_inverse_physical_identity (show 0 < d by omega) A₀.A A₀.B A₀.R A₀.J A₀.D₁ A₀.D₂ A₀.hPow A₀.Dyn)
      (T.q n)).1.continuousOn
  obtain ⟨w,hw,hwi,hNear⟩:=W₀.hNear j₀
  refine ⟨R,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,?_⟩
  intro i A W
  obtain ⟨D⟩:=actual_joint_phase_ring_package V n i
  obtain ⟨K,J,hKd,hKm,hK0,hJd,hJm,hJ0,hK,hKJ,hJP,hJBack⟩:=actual_tower_retained_phase_inverse_factors V n i
  obtain ⟨hDeck,hKinj⟩:=actual_joint_ring_factor_control D hJd hJm hJ0 hKd hKm hK0 hK hJBack
  have hG:=actual_tower_rank_physical_geometry T hc n R i
  have hIn:f^[i.val] ''range R.v⊆T.K n i:=by
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact (hG.2.2.1 j).1
  have hNC:∀j:Fin d,j.val≠0→IsPreconnected (T.K n i\{f^[i.val] (R.v j)}):=by
    intro j hj
    apply hG.2.2.2 j
    intro he
    have e:=hG.1 (he.trans hG.2.1.symm)
    exact hj (congrArg Fin.val e)
  obtain ⟨S₀,hAngles,hMarks,hFirst,hNearL,hNearR,hPin⟩:=
    actual_absolute_phase_rank_caps_with_exact_input_pin hd hc.1 R hCyc (W₀.g j₀) Base.left Base.caps N.gap.2.2.1
      hzc hzm hzLim hGc A.B A.D₂ D.phaseRing.M hJd hJm hJ0 hK0 hKJ hJP hDeck hKinj
      D.phaseRing.host.symm (fun z hz=>D.Hᵢ.physical _ (D.phaseSafe.trans sdiff_subset hz))
      D.Hᵢ.cap hIn hNC hw hwi hNear hm (W₀.hHeight j₀).1
  have hKG:T.K n i⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨x,hx,rfl⟩:=hj
    have hxG:x∈filledJuliaSet d c:=littleCycle_subset_filled (T.p_pos (n+1)) (T.L (n+1))
      (mem_littleCycle.2 ⟨0,T.p_pos (n+1),x,hx,by simp⟩)
    have hf:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun x hx=>by rwa[←preimage_filledJuliaSet hd c] at hx
    exact (hf.iterate _) hxG
  have hQZ:𝔻\A.D₂.ψ ''A.B.C⊆W.Ω:=by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    apply hz.2
    rw[←A.B.HC]
    exact image_mono (image_mono (T.child_subset hc n i j)) hj
  have hQo:IsOpen (𝔻\A.D₂.ψ ''A.B.C):=isOpen_ball.sdiff
    (A.B.Ccompact.image_of_continuousOn (A.D₂.ψd.continuousOn.mono A.B.CD)).isClosed
  have hAL:(d:ℝ)^i.val*N.A∈landingAngles d hd c (f^[i.val] N.y):=
    GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i.val) hd hc.1 N.gap.1
  obtain ⟨u,hu⟩:=A.hCov _ hAL
  have hRay:landedPhysicalRay hd c (f^[i.val] N.y) ((d:ℝ)^i.val*N.A)=
    landedPhysicalRay hd c (f^[i.val] N.y) (A.Θ u):=by
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hu
    funext t
    by_cases ht:t=0
    · simp[ht,landedPhysicalRay]
    · simp only[landedPhysicalRay,ht,if_false,hk,physical_turn]
  have hBase:RelativeOuterAccessLift A.p A.ring.P A.ring.h
      (A.D₂.ψ∘A.B.H∘landedPhysicalRay hd c (S₀.x ⟨0,by omega⟩) (S₀.U ⟨0,by omega⟩))
      (S₀.u ⟨0,by omega⟩) (A.l u):=by
    rw[(hMarks _).1,(hAngles _).1,R.v0,R.first,hRay,hFirst]
    exact actual_outer_to_relative (A.hAcs u)
  have hAll:=actual_relative_physical_cap_family_lift hd (show 0 < d by omega) hc.1 A.B A.D₂ hKG
    W.cover sdiff_subset A.ring hQZ hQo (show 0 < (d:ℝ)^i.val/(d:ℝ)^(T.p (n+1)) by positivity) S₀ hBase
  exact ⟨S₀,hAngles,hMarks,hFirst,hNearL,hNearR,J,hJd,hJm,hJ0,hJP,hJBack,hPin,u,hu.symm,hAll⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
