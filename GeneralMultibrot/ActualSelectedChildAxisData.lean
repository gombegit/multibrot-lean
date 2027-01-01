/- The calibrated marked child side of a single actual selected
reverse-cycle path, with the unchanged physical nested link retained.
A repeated child index therefore reuses its ring/link literally. -/
module
public import GeneralMultibrot.ActualNextAxisNestedLink
public import GeneralMultibrot.ActualSelectedChildAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualSelectedChildAxisData {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}
    {T:Fin r→Set ℂ}{δ C mOuter HOuter:ℝ}
    (M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter)
    {h H C':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink M h H C' R)
    (θ:ℝ)(γ:ℝ→ℂ) where
  l:ℂ→ℂ
  L:OuterAccessLift M.p M.ring.P M.ring.h (M.D.ψ∘M.B.H∘landedPhysicalRay hd c a θ) l
  B:ℂ→ℂ
  embed:EmbeddedMarkedStrip h H B
  eq:∀z∈S h,B z=l (J.ξ z)
  y:ℂ
  yS:y∈S h
  yMid:y.im=h/2
  yBound:dd 0 (B y)≤C'
  low:Tendsto (fun t=>B (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0)
  proj:∀z∈S h,(M.B.Q∘M.D.φ∘M.p) (B z)=R z

theorem actual_selected_child_axis_data {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}
    {T:Fin r→Set ℂ}{δ C mOuter HOuter:ℝ}
    (M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter)
    {h H C':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink M h H C' R)
    (ha:a∈K){θ:ℝ}(hθ:θ∈landingAngles d hd c a)
    {σ:ℝ→ℝ}
    {u:ℝ→ℂ}{ε:ℝ}(hε:0<ε)(huc:ContinuousOn u (Ioo 0 ε))(hum:MapsTo u (Ioo 0 ε) (S h))
    (hLow:∀η>0,∀ᶠ t in 𝓝[>]0,(u t).im<η)
    (hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hPhys:∀ᶠ t in 𝓝[>]0,R (u t)=physicalStrip hd c (σ t,θ)):
    Nonempty (ActualSelectedChildAxisData M J θ u):=by
  have Hphys:∀ᶠ t in 𝓝[>]0,M.B.Q (M.D.φ (M.ring.P (J.ξ (u t))))=physicalStrip hd c (σ t,θ):=by
    filter_upwards[Ioo_mem_nhdsGT hε,hPhys] with t ht hP
    rw[J.physical _ (hum ht),hP]
  obtain ⟨v,n,hPhase,hL,hE,hEq,hNear,hEnd,hProj⟩:=actual_selected_child_access hd M.B ha M.D M.ring M.Θ
    M.hCov hθ M.l M.hAcs J.diff J.maps J.period J.low J.embeds J.near hε huc hum hLow hσc hσ Hphys
  obtain ⟨E⟩:=hE
  obtain ⟨y,hy,hyi,hyB⟩:=hNear
  exact ⟨⟨fun z=>M.l v (z+n),hL,fun z=>M.l v (J.ξ (z+n)),E,hEq,y,hy,hyi,hyB,hEnd,
    fun z hz=>by
      change M.B.Q (M.D.φ (M.p (M.l v (J.ξ (z+n)))))=R z
      rw[hProj _ hz,J.physical _ hz]⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
