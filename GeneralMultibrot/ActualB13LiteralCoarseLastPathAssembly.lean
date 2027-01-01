/- Actual final marked access uses the same literal ordinary
chart at the departure and actual affine marked disk at arrival.
Ask the prescribed B10 source for Bp in this exact coarse
Side domain, not in a homotopy-equivalent region. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarsePathProducer
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 5000000

theorem actual_literal_coarse_last_path_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (l:ℕ)(χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    {r Λ Rχ r₀ ya yO y R₁ R₂ c₁ Lb:ℝ}
    (hΛ:0<Λ)(hr:0<r)(hR:0<Rχ)
    (hya:0<ya)(hYa:heightRadius ya=Rχ/Λ)(h0a:r₀≤heightRadius ya)
    (hO:heightRadius yO≤Rχ*(r/Λ))
    (hχ:∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ))
    (hParent:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ)))
    (hChoose:∀s (κ:Fin (T.p (s+1))) (O:Set ℂ),
      let i:=actualChildParent T s κ
      let j:=actualChildOrdinal T s κ
      sidePiece T s i (heightRadius yO) c₁ r⊆O→
      let U:=actualNativeDeparture R hK κ.val s
      let W:=Q s i
      let x:=orbitMark T (s+1) κ
      let ρ:=c₁*Metric.diam (T.K (s+1) κ)
      ∃g g':ℝ→ℂ,
        Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift j ((y:ℂ)*I)) g∧
        Pth (ActualCircleEnergySeparation.roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₂\closedBall x (ρ/r))
          (ordinaryPx (T.φ (s+1) κ) ((y:ℂ)*I)) (x+(ρ:ℂ)) g'∧
        (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈ActualCircleEnergySeparation.roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₁)∧
        Pth O (ordinaryPx (T.φ s i) ((ya:ℂ)*I)) (x+(ρ:ℂ)) (join (W.Φ∘g) g')∧
        Bp O Lb (join (W.Φ∘g) g')):
    ∃g g':ℕ→ℕ→ℝ→ℂ,∀j k,(hk:k<T.p (l*j+1))→
      let κ:Fin (T.p (l*j+1)):=⟨k,hk⟩
      let i:=actualChildParent T (l*j) κ
      let a:=actualChildOrdinal T (l*j) κ
      let U:=actualNativeDeparture R hK k (l*j)
      let W:=Q (l*j) i
      let x:=actualSideMark d c k
      let ρ:=actualCoarseρ T c₁ l j k
      let P:=actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j i.val
      Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift a ((y:ℂ)*I)) (g j k)∧
      Pth (ActualCircleEnergySeparation.roundInside (T.K (l*j+1) κ) (T.θ (l*j+1) κ) R₂\closedBall x (ρ/r))
        (ordinaryPx (T.φ (l*j+1) κ) ((y:ℂ)*I)) (x+(ρ:ℂ)) (g' j k)∧
      (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈ActualCircleEnergySeparation.roundInside (T.K (l*j+1) κ) (T.θ (l*j+1) κ) R₁)∧
      FullPath P ((actualCoarseχ T χ l j i.val).symm (1/(Λ:ℂ)))
        (x+(ρ:ℂ)) (join (W.Φ∘g j k) (g' j k))∧
      Bp P Lb (join (W.Φ∘g j k) (g' j k)):=by
  classical
  -- choose once by actual stage and Fin residue. The result is
  -- extended to total Nat indices only outside the required range.
  have hEx(j:ℕ)(κ:Fin (T.p (l*j+1))):=hChoose (l*j) κ
    (actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j (actualChildParent T (l*j) κ).val)
    (actual_coarse_last_piece_contains_physical T χ l j (actualChildParent T (l*j) κ) hΛ hr hO hParent)
  choose g g' hG hG' hRad hP hB using hEx
  refine ⟨fun j k=>g j (actualTowerIndex T (l*j+1) k),
    fun j k=>g' j (actualTowerIndex T (l*j+1) k),?_⟩
  intro j k hk κ i a U W x ρ P
  have he:actualTowerIndex T (l*j+1) k=κ:=Fin.ext (Nat.mod_eq_of_lt hk)
  have hx:orbitMark T (l*j+1) κ=x:=rfl
  have hρ:c₁*Metric.diam (T.K (l*j+1) κ)=ρ:=by simp only[ρ,actualCoarseρ,he]
  have hStart:=actual_ordinary_metric_rim_point (T.exterior (l*j) i) (χ (l*j) i)
    hR hya h0a (hχ _ _)
  have hCast:((heightRadius ya:ℂ)/(Rχ:ℂ))=1/(Λ:ℂ):=by rw[hYa,Complex.ofReal_div];field_simp
  rw[hCast] at hStart
  have hs:=hP j κ
  rw[←hStart] at hs
  simpa only[he,κ,i,a,U,W,x,ρ,P,hx,hρ,actualCoarseχ,actual_TowerIndex_val] using!
    And.intro (hG j κ) (And.intro (hG' j κ) (And.intro (hRad j κ) (And.intro hs (hB j κ))))

end GeneralMultibrot.ActualNormalizedFilledEnd
