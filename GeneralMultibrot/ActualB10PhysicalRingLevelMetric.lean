/- The physical funnel geometry gives both a uniform Euclidean upper
diameter of a low subfunnel from a nearby omitted point and a uniform
ordinary outer-level bound. Generic actual ring levels; no local
connectivity premise. -/
module
public import GeneralMultibrot.ActualB10PathPushBundle
public import GeneralMultibrot.ActualExteriorInverseScale
public import GeneralMultibrot.ActualOuterHalfFunnelRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualAnalyticRingBand
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 3000000

theorem actual_ring_levels_point_separation {U K:Set ℂ}
    (hU:IsOpen U)(hUb:IsBounded U)(hK:IsCompact K)(hKn:K.Nonempty)(hKU:K⊆U)
    (R:RingCoordinates U K)
    {a b L:ℝ}(ha:0<a)(hab:a<b)(hb:b<R.h)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∀x∈closure (Lower K R.P a),∀t∈closure (Lower K R.P a),∀y∉Lower K R.P b,
      dist x t*Real.exp (-(32*π*L^2/(b-a)+1))≤dist x y:=by

  obtain ⟨M⟩:=marked_ring_height_exists hU hK hKU R
  have hh:=R.chart.af.h_pos
  have hA0:0<a/R.h:=div_pos ha hh
  have hAB:a/R.h<b/R.h:=(div_lt_div_iff_of_pos_right hh).2 hab
  have hB1:b/R.h<1:=(div_lt_one hh).2 hb
  obtain ⟨JA,JB,hn,hHeight⟩:=actual_analytic_level_band_height hU hUb hK hKn R M hA0 hAB hB1
  have hLowerA:=lower_level R M ha (hab.trans hb)
  have hLowerB:=lower_level R M (ha.trans hab) hb
  intro x hx t ht y hy
  rw[hLowerA] at hx ht
  rw[hLowerB] at hy
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists JB JA hn)
  have hH:C.h=b-a:=by
    change jordanRingHeight JB JA hn=b-a
    rw[hHeight]
    field_simp [hh.ne'] <;> ring
  obtain ⟨M'⟩:=marked_ring_height_exists JB.isOpen JA.isCompact_closure hn C
  have H:=actual_annular_metric_separation M' JA.isConnected.isPreconnected.closure
      (actual_Jordan_compl_preconnected JB) JB.isBounded hL0 hL hx ht hy
  rw[hH] at H
  exact H


/-- For a true physical ring with fixed height and a nearby omitted
point of relative distance at most C, all sufficiently thin literal
ring collars are in an arbitrarily prescribed ordinary collar. -/
theorem actual_uniform_physical_funnel_thin {h C L:ℝ}(hh:0<h)(hC:0<C)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {r:ℝ}(hr:1<r):
    ∃s:ℝ,0<s∧s<h/4∧∀{U K:Set ℂ}(hU:IsOpen U)(hUb:IsBounded U)
      (hK:IsCompact K)(hKn:K.Nontrivial)(hKU:K⊆U)
      (A:RingCoordinates U K)(hA:A.h=h){x w:ℂ}(hx:x∈K)(hw:w∉U)
      (hNear:dist x w≤C*Metric.diam K),
      Lower K A.P s⊆roundInside K A.theta r:=by
  let ε:=Real.exp (-(32*π*L^2/(h/4)+1))
  have hε:0<ε:=Real.exp_pos _
  let M:=max 2 (32*C/ε)
  let k:=Real.log (M+1)
  have hM:1<M+1:=by dsimp[M];linarith [le_max_left (2:ℝ) (32*C/ε)]
  have hk:0<k:=Real.log_pos hM
  let s:=min (h/8) ((h/4)*Real.log r/(2*k))
  have hs:0<s:=lt_min (by positivity) (by positivity [Real.log_pos hr])
  have hsH:s<h/4:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨s,hs,hsH,?_⟩
  intro U K hU hUb hK hKn hKU A hA x w hx hw hNear
  have hDiam:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hOff:∀z∈S A.h,A.P z∉K:=fun z hz=>(A.chart.af.maps hz).2
  have hSep:=actual_ring_levels_point_separation hU hUb hK hKn.nonempty hKU A
    (a:=h/4) (b:=h/2) (by positivity) (by linarith) (by rw[hA];linarith) hL0 hL
  have hwB:w∉Lower K A.P (h/2):=by
    rintro (H|⟨u,hu,rfl⟩)
    · exact hw (hKU H)
    · exact hw (A.chart.af.maps (S_mono (by rw[hA];linarith) hu)).1
  have hN:∀z∈S (h/4),‖A.theta (A.P z)‖≤M:=by
    intro z hz
    have hzh:z∈S A.h:=S_mono (by rw[hA];linarith) hz
    have hD:=hSep x (subset_closure (Or.inl hx)) (A.P z)
      (subset_closure (Or.inr (mem_image_of_mem A.P hz))) w hwB
    rw[show h/2-h/4=h/4 by ring] at hD
    have hD':dist x (A.P z)*ε≤C*Metric.diam K:=hD.trans hNear
    have hF:=actual_exterior_norm_upper_from_diameter A.exteriorPair hx hDiam (hOff _ hzh)
    apply hF.trans
    apply max_le_max le_rfl
    rw[dist_comm (A.P z) x]
    apply (div_le_iff₀ hDiam).2
    have hD'' : dist x (A.P z)≤C*Metric.diam K/ε:=(le_div_iff₀ hε).2 hD'
    calc
      _≤32*(C*Metric.diam K/ε):=mul_le_mul_of_nonneg_left hD'' (by norm_num)
      _=32*C/ε*Metric.diam K:=by ring
  obtain ⟨ell,ed,ee,ep⟩:=A.chart.log_mark
  let g:=fun z:ℂ=>I*ell z
  have hg:DifferentiableOn ℂ g (S (h/4)):=(ed.mono (S_mono (by rw[hA];linarith))).const_mul _
  have hIm:∀z∈S (h/4),(g z).im=Real.log ‖A.theta (A.P z)‖:=by
    intro z hz
    have hzh:z∈S A.h:=S_mono (by rw[hA];linarith) hz
    rw[←ee _ hzh,norm_exp,Real.log_exp]
    simp[g,mul_im]
  have hgm:MapsTo g (S (h/4)) (S k):=by
    intro z hz
    rw[show g z∈S k↔0<(g z).im∧(g z).im<k from Iff.rfl,hIm z hz]
    refine ⟨Real.log_pos (A.exteriorPair.theta_maps (hOff _ (S_mono (by rw[hA];linarith) hz))),?_⟩
    exact Real.log_lt_log (one_pos.trans (A.exteriorPair.theta_maps (hOff _ (S_mono (by rw[hA];linarith) hz)))) (by linarith [hN z hz])
  have hLow:∀η>0,∃δ>0,∀z∈S (h/4),z.im<δ→(g z).im<η:=by
    intro η hη
    have hE:1<Real.exp η:=Real.one_lt_exp_iff.2 hη
    have hO:roundInside K A.theta (Real.exp η)∈𝓝ˢ K:=
      (actual_round_inside_open hK A.exteriorPair hE).mem_nhdsSet.2 subset_union_left
    obtain ⟨δ,hδ,hLo⟩:=A.chart.af.low _ hO
    refine ⟨δ,hδ,fun z hz hzi=>?_⟩
    have hzh:z∈S A.h:=S_mono (by rw[hA];linarith) hz
    have H:=hLo _ hzh hzi
    rcases H with H|H
    · exact False.elim (hOff z hzh H)
    · rw[hIm z hz,←Real.log_exp η]
      exact Real.log_lt_log (one_pos.trans (A.exteriorPair.theta_maps H.1)) H.2
  have hRatio:=actual_strip_low_ratio (show 0<h/4 by positivity) hk hg hgm hLow
  rintro z (H|⟨u,hu,rfl⟩)
  · exact Or.inl H
  · have hu':u∈S (h/4):=S_mono hsH.le hu
    have HH:=hRatio u hu'
    have H' := (div_le_iff₀ hk).1 HH
    have hS:s≤(h/4)*Real.log r/(2*k):=min_le_right _ _
    have huS:u.im<(h/4)*Real.log r/(2*k):=hu.2.trans_le hS
    have hCalc:(g u).im<Real.log r:=by
      have h₀:0<h/4:=by positivity
      have h₁:0<2*k:=by positivity
      have H₀:((g u).im)*(h/4)≤u.im*k:=by
        have H₁: (g u).im≤u.im/(h/4)*k:=H'
        calc _≤(u.im/(h/4)*k)*(h/4):=mul_le_mul_of_nonneg_right H₁ h₀.le
             _=u.im*k:=by field_simp
      have H₂:= (lt_div_iff₀ h₁).1 huS
      nlinarith [mul_pos h₀ (Real.log_pos hr)]
    have huOff:=hOff _ (S_mono (by rw[hA];linarith) hu')
    exact Or.inr ⟨huOff,(Real.log_lt_log_iff (one_pos.trans (A.exteriorPair.theta_maps huOff)) (zero_lt_one.trans hr)).1 (by rwa[←hIm u hu'])⟩

end GeneralMultibrot.ActualB10BoundedPathClass
