/-  All Side.last physical bounds with the actual rotated
native departure (old label and its bounded shift) and the
unrotated final child index. The terminal metric path is
the already checked B10 side path, not an arbitrary short arc. -/
module
public import GeneralMultibrot.ActualB13SharedBoundedBlockConcatenation
public import GeneralMultibrot.ActualB13B10SidePathsOuterMargin
public import GeneralMultibrot.ActualB13FinalMetricChildReferenceWithRadial
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualCircleEnergySeparation (roundInside)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 5000000

theorem actual_choose_all_access_last_metric_paths_outer_margin
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx δ R₀ γ θ Cref Ls:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (M:Metrics T δ R₀ γ)(hB:0<B)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    {ya yO r:ℝ}(hθ:0<θ)(ha0:0<ya)(haO:ya<yO)(hOθ:yO≤θ)(hr:1<r)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (Q:∀n i,LocalStrips T n i θ Cref):
    ∃y R₁ R₂ cMax:ℝ,0<y∧y<ya∧1<R₁∧R₁<R₂∧R₂≤R₀∧R₂≤heightRadius yO∧0<cMax∧
      (∀n i,roundInside (T.K n i) (T.θ n i) R₂⊆Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B)))∧
      ∀c₁:ℝ,0<c₁→c₁≤cMax→∃Lb≥(0:ℝ),
        ∀s (κ:Fin (T.p (s+1))) (O:Set ℂ),
          let i:=actualChildParent T s κ
          let j:=actualChildOrdinal T s κ
          sidePiece T s i (heightRadius yO) c₁ r⊆O→
          let U:=actualNativeDeparture R hK κ.val s
          let W:=Q s i
          let x:=orbitMark T (s+1) κ
          let ρ:=c₁*Metric.diam (T.K (s+1) κ)
          ∃g g':ℝ→ℂ,
            Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift j ((y:ℂ)*I)) g∧
            Pth (roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₂\closedBall x (ρ/r))
              (ordinaryPx (T.φ (s+1) κ) ((y:ℂ)*I)) (x+(ρ:ℂ)) g'∧
            (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₁)∧
            Pth O (ordinaryPx (T.φ s i) ((ya:ℂ)*I)) (x+(ρ:ℂ)) (join (W.Φ∘g) g')∧
            Bp O Lb (join (W.Φ∘g) g'):=by
  obtain ⟨y,R₁,R₂,cMax,hy,hyA,hR1,hR12,hR20,hR2O,hCM,hFunnel,hS⟩:=
    actual_tower_prescribed_side_paths_with_outer_margin T M hB hc hδ hR₀ hθ ha0 haO hOθ hr hLs0 hLs
      (Cref:=Cref)
  refine ⟨y,R₁,R₂,cMax,hy,hyA,hR1,hR12,hR20,hR2O,hCM,hFunnel,?_⟩
  intro c₁ hc₁ hcMax
  obtain ⟨Lb,hLb,hStep⟩:=hS c₁ hc₁ hcMax Kshift
  refine ⟨Lb,hLb,?_⟩
  intro s κ O i j hO U W x ρ
  let W':=relabelNativeOldLift W (fun _=>U.label)
  have hj:T.child s i j=κ:=actualChildParentOrdinal _ _ _
  obtain ⟨g,g',hg,hg',hRad,hPath,hBp⟩:=hStep s i W' j U.shift U.bound O hO
  refine ⟨g,g',hg,?_,?_,?_,?_⟩
  · simpa only[hj,x,ρ] using hg'
  · simpa only[hj,x,ρ] using hRad
  · simpa only[hj,x,ρ] using! hPath
  · exact hBp

end GeneralMultibrot.ActualNormalizedFilledEnd
