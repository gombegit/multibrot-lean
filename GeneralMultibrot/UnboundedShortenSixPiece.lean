/- Degree-neutral six-piece inverse-return agreement in the actual
center puncture complement. The six actual path estimates remain
explicit; closure is by all subloops, not total winding only. -/
module
public import GeneralMultibrot.UnboundedShortenGoodPath
public import GeneralMultibrot.UnboundedShortenActualMarkConjugacy

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate ENNReal unitInterval
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1600000

/-- The six pieces force identical lifted endpoints when the physical
projection agrees. Every mark has a genuine GMap with its logarithmic factor. -/
theorem six_piece_lift_agreement {S:Finset ℂ}{Q:ℂ→ℂ}
    (hQ:Univ (S:Set ℂ)ᶜ Q) {Ω:Set ℂ}{g:ℤ→ℂ→ℂ}
    (hMaps:∀w∈S,∃j:ℤ,∃B:ℂ→ℂ,∃δ:ℝ,GMap Ω w B δ (g j))
    {z₀ z₁ z₂ z₃ z₄ z₅ z₆:ℂ}{M N:ℝ}
    (hM:0≤M)(hN:0≤N)(hSum:4*M+2*N≤1)
    (g1:Good Ω g Q univ z₀ z₁ M)(g2:Good Ω g Q univ z₁ z₂ N)
    (g3:Good Ω g Q univ z₂ z₃ M)(g4:Good Ω g Q univ z₃ z₄ M)
    (g5:Good Ω g Q univ z₄ z₅ N)(g6:Good Ω g Q univ z₅ z₆ M)
    (hEnd:Q z₀=Q z₆):z₀=z₆:=by
  have hG:=(((((g1.trans hM hN g2).trans (by positivity) hM g3).trans (by positivity) hM g4).trans
    (by positivity) hN g5).trans (by positivity) hM g6)
  obtain ⟨Γ,hB,hΩ,hArgs⟩:=hG.mono (M':=1) (by linarith)
  apply closed_of_ang hQ Γ hB hEnd hΩ
  intro w hw
  obtain ⟨j,B,δ,hJ⟩:=hMaps w hw
  exact ⟨B,δ,g j,hJ,(hArgs j (mem_univ _)).1,(hArgs j (mem_univ _)).2⟩

/-- Once one predecessor point has been identified by the six-piece loop,
genuine analytic inverse-return lifts commute with the actual change of
universal disk. Local injectivity is proved from actual polynomial critical
values, so no abstract return conjugacy is assumed. -/
theorem actual_return_conjugacy_from_one_point {d n:ℕ}(hd:2≤d){c:ℂ}
    {Q P F R T:ℂ→ℂ}
    (hQ:Univ (centerMarks d c)ᶜ Q)(hP:Univ (centerMarks d c)ᶜ P)
    (hFd:DifferentiableOn ℂ F (ball 0 1))(hFm:MapsTo F (ball 0 1) (ball 0 1))
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hTd:DifferentiableOn ℂ T (ball 0 1))(hTm:MapsTo T (ball 0 1) (ball 0 1))
    (hF:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F z))=Q z)
    (hR:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[n] (P (R z))=P z)
    (hT:∀z∈ball (0:ℂ) 1,Q (T z)=P z)
    {w:ℂ}(hw:w∈ball (0:ℂ) 1)(hAt:F (T w)=T (R w)):
    ∀z∈ball (0:ℂ) 1,F (T z)=T (R z):=by
  let f:=fun z=>F (T z)
  let g:=fun z=>T (R z)
  let q:=fun z=>(criticalIter d c)^[n] (Q z)
  have hf:ContinuousOn f (ball 0 1):=hFd.continuousOn.comp hTd.continuousOn hTm
  have hg:ContinuousOn g (ball 0 1):=hTd.continuousOn.comp hRd.continuousOn hRm
  have he:∀z∈ball (0:ℂ) 1,q (f z)=q (g z):=by
    intro z hz
    dsimp [q,f,g]
    rw [hF _ (hTm hz),hT _ hz,hT _ (hRm hz),hR _ hz]
  have hloc:∀z∈ball (0:ℂ) 1,∃V,IsOpen V∧f z∈V∧InjOn q V:=by
    intro z hz
    apply local_cover_return_inj hd hQ (hFm (hTm hz))
    change (criticalIter d c)^[n] (Q (F (T z)))∉centerMarks d c
    rw [hF _ (hTm hz),hT _ hz]
    exact hP.maps hz
  exact lift_eq (convex_ball _ _).isPreconnected hf hg hloc he hw hAt

end GeneralMultibrot.UnboundedShorten
