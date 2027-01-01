/- Exact quantitative separation of two genuine annular levels of
a normalized filled bush. This derives the "small projected disk
lies wholly above t/4 or wholly below t/2" dichotomy needed by B10,
using the already checked physical annular-energy collar theorem. -/
module
public import GeneralMultibrot.ActualB10RingPathPush
public import GeneralMultibrot.ActualAnalyticRingBand
public import GeneralMultibrot.ActualBoundedFunnelCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualAnalyticRingBand
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 3200000

lemma lower_level {U X:Set ℂ}(R:RingCoordinates U X)(M:MarkedRingHeight R)
    {s:ℝ}(hs:0<s)(hsh:s<R.h):
    Lower X R.P s=levelInside M (s/R.h):=by
  have hh:=R.chart.af.h_pos
  ext z
  constructor
  · rintro (hz|⟨w,hw,rfl⟩)
    · change M.u z<s/R.h
      rw[M.low z hz];positivity
    · change M.u (R.P w)<s/R.h
      rw[M.strip _ (S_mono hsh.le hw)]
      exact (div_lt_div_iff_of_pos_right hh).2 hw.2
  · intro hz
    change M.u z<s/R.h at hz
    by_cases hw:z∈X
    · exact Or.inl hw
    have hzU:z∈U:=by
      by_contra hn
      rw[M.high z hn] at hz
      exact (not_lt_of_ge ((div_le_one hh).2 hsh.le)) hz
    obtain ⟨w,hwS,hwe⟩:=R.chart.af.surj z ⟨hzU,hw⟩
    rw[←hwe,M.strip _ hwS] at hz
    exact Or.inr ⟨w,⟨hwS.1,(div_lt_div_iff_of_pos_right hh).1 hz⟩,hwe⟩

theorem actual_ring_level_separation {X:Set ℂ}
    (hX:IsCompact X)(hXn:X.Nonempty)(hXD:X⊆ball (0:ℂ) 1)
    (R:RingCoordinates (ball (0:ℂ) 1) X)
    {a b L:ℝ}(ha:0<a)(hab:a<b)(hb:b<R.h)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∀x∈closure (Lower X R.P a),∀y∉Lower X R.P b,
      Metric.diam X*Real.exp (-(32*π*L^2/(b-a)+1))/2≤dist x y:=by
  obtain ⟨M⟩:=marked_ring_height_exists isOpen_ball hX hXD R
  have hh:=R.chart.af.h_pos
  have hA0:0<a/R.h:=div_pos ha hh
  have hAB:a/R.h<b/R.h:=(div_lt_div_iff_of_pos_right hh).2 hab
  have hB1:b/R.h<1:=(div_lt_one hh).2 hb
  obtain ⟨JA,JB,hn,hHeight⟩:=actual_analytic_level_band_height isOpen_ball isBounded_ball
    hX hXn R M hA0 hAB hB1
  have hLowerA:=lower_level R M ha (hab.trans hb)
  have hLowerB:=lower_level R M (ha.trans hab) hb
  intro x hx y hy
  rw[hLowerA] at hx
  rw[hLowerB] at hy
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists JB JA hn)
  have hH:C.h=b-a:=by
    change jordanRingHeight JB JA hn=b-a
    rw[hHeight]
    field_simp [hh.ne'] <;> ring
  obtain ⟨M'⟩:=marked_ring_height_exists JB.isOpen JA.isCompact_closure hn C
  have hXsub:X⊆closure (levelInside M (a/R.h)):=by
    intro z hz
    apply subset_closure
    change M.u z<a/R.h
    rw[M.low z hz];exact hA0
  let ε:=Real.exp (-(32*π*L^2/(b-a)+1))
  have hε:0<ε:=Real.exp_pos _
  have hDist:∀t∈X,dist x t*ε≤dist x y:=by
    intro t ht
    have H:=actual_annular_metric_separation M' JA.isConnected.isPreconnected.closure
      (actual_Jordan_compl_preconnected JB) JB.isBounded hL0 hL hx (hXsub ht) hy
    rw[hH] at H
    exact H
  have hdiam:Metric.diam X≤2*dist x y/ε:=by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq=>?_
    have hpD:=hDist p hp
    have hqD:=hDist q hq
    have hT:=dist_triangle p x q
    rw[dist_comm p x] at hT
    have hp':dist x p≤dist x y/ε:=(le_div_iff₀ hε).2 hpD
    have hq':dist x q≤dist x y/ε:=(le_div_iff₀ hε).2 hqD
    rw[show 2*dist x y/ε=dist x y/ε+dist x y/ε by ring]
    exact hT.trans (add_le_add hp' hq')
  change Metric.diam X*ε/2≤dist x y
  have hd:Metric.diam X*ε≤2*dist x y:=(le_div_iff₀ hε).1 hdiam
  linarith

end GeneralMultibrot.ActualB10BoundedPathClass
