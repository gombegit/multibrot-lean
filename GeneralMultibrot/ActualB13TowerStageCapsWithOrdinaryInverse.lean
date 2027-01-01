/- Exact all-d value-stage caps on the retained B8 full tower,
with the literal existing M.L, normalized disk p and inverse I.
No new geometric chart or physical lift is chosen. Unverified. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualB13RankedValueStageCapsWithOrdinaryInverse
public import GeneralMultibrot.ActualB13StageRawRankCensus
public import GeneralMultibrot.ActualBushInversePhysicalIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalCoreArea (physicalDomain)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_tower_stage_caps_retained_with_ordinary_inverse {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0 < m)(n:ℕ):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j₀:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let i₁:Fin (T.p (n+1)):=⟨0,T.p_pos (n+1)⟩
    let N:=T.cell (n+1)
    let f:=criticalIter d c
    let Q:=f '' littleFill (T.L (n+1))
    let A:=(V.full n i₀).data
    let W:=V.W n i₀
    let Ω:=cell d hd c (marks d c T.p₀ T.q T.y T.X₀ n) 1 ((T.cell n).sample i₀)
    let F:=W.Φ
    ∃R:RawRankCensus hd c (T.p (n+1)) N.y N.A N.B 1 Q (N.W i₁),
      (∀j,R.w j=R.v (rankSuccessor hd j))∧
      ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧g N.y=W.p 0∧
      (∀z∈T.K n i₀,g z=W.D.ψ (W.A.H z))∧
      ∃zret:ℝ×ℝ→ℂ,
        let D:=Icc N.A N.B×ˢIoo (0:ℝ) 1
        ContinuousOn zret D∧MapsTo zret D (ball 0 1)∧
        (∀z∈D,F (zret z)=physicalStrip hd c (z.2,z.1))∧
        (∀z∈D,W.p (zret z)=g (physicalStrip hd c (z.2,z.1)))∧
        Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
        Nonempty (StageRankedCapData R (W.g j₀) F (Nat.iterate A.Dyn.G (T.q n)) zret m C)∧
        Nonempty (ActualRankOrdinaryInverseWitness (W.g j₀) (Nat.iterate A.Dyn.G (T.q n)) d):=by
  intro i₀ j₀ i₁ N f Q A W Ω F
  obtain ⟨R,hCyc⟩:=actual_stage_raw_rank_census T hc n
  have hCyc':∀i,R.w i=R.v (rankSuccessor hd i):=hCyc
  have hBack:=actual_bush_inverse_physical_identity (show 0 < d by omega)
    A.A A.B A.R A.J A.D₁ A.D₂ A.hPow A.Dyn
  have hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j:Fin (T.q n)=>A.D₂.ψ '' (A.B.H '' T.K (n+1) (T.child n i₀ j)))) A.p:=
    ⟨A.hp.diff,A.hp.maps,A.hp.deriv_ne,A.hp.lift⟩
  obtain ⟨w,hw,hwi,hNear⟩:=W.hNear j₀
  have hpa:A.p 0=A.D₂.ψ (A.B.H N.y):=by simpa[i₀] using A.hp0
  have hQeq:A.D₂.ψ '' (A.B.H '' (f^[j₀.val*T.p n+i₀.val+1] '' littleFill (T.L (n+1))))=
      A.D₂.ψ '' (A.B.H '' Q):=by simp[j₀,i₀,Q]
  obtain ⟨M,hM⟩:=actual_based_petal_mark_same_line_transport hQeq rfl (A.M j₀)
  have hML:M.L=W.g j₀:=hM
  have hNear':dd 0 (M.L.T' w)≤C:=by rwa[hML]
  have hH:m≤A.h (some j₀):=(W.hHeight j₀).1
  obtain ⟨g,hgd,hgi,hga,hGK,zret,hzc,hzm,hzP,hzNorm,hz0,hCaps,hOrd⟩:=
    actual_PhaseA_ranked_value_caps_with_ordinary_inverse hd (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
      (T.cell n) N (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1))
      A.B A.D₂ hp hpa (A.E j₀) M A.Dyn.Gdiff A.Dyn.Gmaps A.Dyn.Gzero hBack
      R hCyc' hm hH hw hwi hNear'
  refine ⟨R,hCyc',g,hgd,hgi,hga,hGK,zret,hzc,hzm,hzP,hzNorm,hz0,?_⟩
  rw[←hML]
  exact ⟨hCaps,hOrd⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
