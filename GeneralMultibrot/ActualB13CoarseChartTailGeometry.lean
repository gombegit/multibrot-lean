/-  Actual geometry needed to derive marked Side.tail from last:
one coarse prefix mark in the χ disk; the whole parent radial,
last metric path, and child's concluding affine segment stay
inside that same disk. -/
module
public import GeneralMultibrot.ActualB13CoarseTailFromLastClass
public import GeneralMultibrot.ActualB13AllAccessLastMetricPathsOuterMargin
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 2500000

theorem actual_coarse_chart_only_own_prefix_mark
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(s:ℕ)
    (χ:Fin (T.p s)→ℂ≃ₜℂ){r:ℝ}(hr:1<r)
    (hZero:∀i,χ i (orbitMark T s i)=0)
    (hSib:∀i j:Fin (T.p s),i≠j→∀z,‖χ i z‖<r → r≤‖χ j z‖)
    (i:Fin (T.p s)):
    ∀z:ℂ,‖χ i z‖≤1→z∈finitePostcritical d c (T.p s)→z=orbitMark T s i:=by
  intro z hNorm hz
  obtain ⟨k,hk,rfl⟩:=hz
  let j:Fin (T.p s):=⟨k-1,by have := hk.1; have := hk.2; omega⟩
  have hj:orbitMark T s j=criticalOrbit d c k:=by
    change (criticalIter d c)^[k-1+1] 0=_
    rw[Nat.sub_add_cancel hk.1]
    rfl
  by_cases e:j=i
  · exact hj.symm.trans (by rw[e])
  · have h:(‖χ j (criticalOrbit d c k)‖:ℝ)<r:=by
      rw[←hj,hZero j,norm_zero]
      exact zero_lt_one.trans hr
    exact False.elim (not_le_of_gt hr ((hSib j i e _ h).trans hNorm))

theorem actual_last_affine_inside_parent_round
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}(T:Tower hd c b B)
    (M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)
    (s:ℕ)(i:Fin (T.p s))(j:Fin (T.q s))
    {R₁ R₂ rO:ℝ}(h₁₂:R₁≤R₂)(h₂O:R₂≤rO)
    {x:ℂ}{ρ:ℝ}
    (hRad:∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈
      roundInside (T.K (s+1) (T.child s i j)) (T.θ (s+1) (T.child s i j)) R₁):
    ∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K s i) (T.θ s i) rO:=by
  intro t ht
  exact round_radius_mono (h₁₂.trans h₂O)
    (actual_round_inside_mono (T.flower_geometry hc (s+1) (T.child s i j)).1
      (M.nest s i j) (T.exterior (s+1) (T.child s i j)) (T.exterior s i) (hRad t ht))

theorem actual_coarse_last_join_inside_chart
    {χ:ℂ≃ₜℂ}{Λ r:ℝ}(hΛ:0<Λ)(hr:r≤Λ)
    {rad g η:ℝ→ℂ}
    (hRad:∀t∈I₁,‖χ (rad t)‖≤1)
    (hG:∀t∈I₁,Λ*‖χ (g t)‖<r)
    (hη:∀t∈I₁,‖χ (η t)‖≤1):
    ∀t∈I₁,‖χ (join rad (join g η) t)‖≤1:=by
  intro t ht
  unfold join
  split_ifs with he he'
  · exact hRad _ ⟨by linarith[ht.1],by linarith⟩
  · have h:=hG _ (show 2*(2*t-1)∈I₁ from ⟨by linarith[not_le.1 he],by linarith⟩)
    have h':Λ*‖χ (g (2*(2*t-1)))‖<Λ:=h.trans_le hr
    exact (lt_of_mul_lt_mul_left (by simpa only [mul_one] using h' : Λ * ‖χ (g (2*(2*t-1)))‖ < Λ*1) hΛ.le).le
  · exact hη _ ⟨by linarith[not_le.1 he'],by linarith[ht.2]⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
