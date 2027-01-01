/-
Private degree-general physical satellite reflection. Complete
actual multiplier charts and all marked attachment data are
reflected together; normalized root 1 stays 1. This does not
identify any co-root with the designated root.
-/
module
public import GeneralMultibrot.ActualSatelliteConjugation
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.UnboundedParameterChart
public import GeneralMultibrot.UnboundedHardBarrierCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteConjugation GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedParameterChart (T)
open scoped ComplexConjugate
noncomputable section
namespace GeneralMultibrot.ActualSatelliteLinkConjugation
set_option maxHeartbeats 1500000

def reflectMap (F:ℂ→ℂ):ℂ→ℂ:=conj ∘ F ∘ conj

@[simp] theorem reflectMap_apply (F:ℂ→ℂ)(z:ℂ):reflectMap F z=conj (F (conj z)):=rfl

theorem reflectMap_derivative (F:ℂ→ℂ)(z:ℂ):deriv (reflectMap F) z=conj (deriv F (conj z)):=by
  rw [reflectMap,deriv_conj_conj]
  rfl

theorem conj_mem_ball_zero {z:ℂ}{r:ℝ}:conj z∈ball 0 r↔z∈ball 0 r:=by
  simp only [mem_ball_zero_iff,norm_conj]

theorem conj_mem_closedBall_zero {z:ℂ}{r:ℝ}:conj z∈closedBall 0 r↔z∈closedBall 0 r:=by
  simp only [mem_closedBall_zero_iff,norm_conj]

theorem conj_mem_ball_one {z:ℂ}{r:ℝ}:conj z∈ball 1 r↔z∈ball 1 r:=by
  change dist (conj z) 1<r↔dist z 1<r
  simpa only [map_one] using (show dist (conj z) (conj (1:ℂ))<r↔dist z 1<r by rw [isometry_conj.dist_eq])

theorem conj_mem_closedBall_one {z:ℂ}{r:ℝ}:conj z∈closedBall 1 r↔z∈closedBall 1 r:=by
  change dist (conj z) 1≤r↔dist z 1≤r
  simpa only [map_one] using (show dist (conj z) (conj (1:ℂ))≤r↔dist z 1≤r by rw [isometry_conj.dist_eq])

/-- Exact actual reflected chart, including the original normalized
coordinate branch and its chosen root: both inverse maps and the
multiplier power identity are genuine. -/
def reflectedMultiplierChart {d p:ℕ}(hd:2≤d){a:ℂ}(ha:a∈attractingPeriodLocus d p)
    (A:HyperbolicMultiplierChart d p a):HyperbolicMultiplierChart d p (conj a) := by
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let H':=connectedComponentIn (hyperbolicLocus d) (conj a)
  let ψ:=reflectMap A.ψ
  let χ:=reflectMap A.χ
  have hA:a∈hyperbolicLocus d:=⟨p,ha.choose,ha.choose_spec.1.periodic,ha.choose_spec.2⟩
  have hp:H⊆attractingPeriodLocus d p:=attractingPeriod_constant_on_preconnected hd
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn hA) ha
  have hH:conj '' H=H':=hyperbolic_component_reflect d a
  have hConj(y:ℂ)(hy:y∈H'):conj y∈H:=by
    rw [←hH] at hy
    obtain ⟨w,hw,rfl⟩:=hy
    simpa using hw
  have hConj'(y:ℂ)(hy:y∈H):conj y∈H':=hH ▸ mem_image_of_mem conj hy
  have hψmap:MapsTo ψ (ball 0 1) H':=fun ζ hζ=>hConj' _ (A.ψ_maps (conj_mem_ball_zero.2 hζ))
  have hχmap:MapsTo χ H' (ball 0 1):=fun y hy=>conj_mem_ball_zero.2 (A.χ_maps (hConj _ hy))
  refine ⟨conj A.center,hConj' _ A.center_mem,center_reflect A.center_exact,ψ,χ,by simp [ψ,A.ψ_zero],?_,?_,hψmap,?_,hχmap,?_,?_,?_⟩
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_conj_conj_iff.2 ((A.ψ_analytic _ (conj_mem_ball_zero.2 hz)).differentiableAt)
  · intro z hz
    rw [reflectMap_derivative]
    exact fun he=>A.ψ_deriv_ne _ (conj_mem_ball_zero.2 hz) (isometry_conj.injective (he.trans (map_zero (starRingEnd ℂ)).symm))
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_hyperbolicComponent _ _)
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_conj_conj_iff.2 ((A.χ_analytic _ (hConj _ hz)).differentiableAt)
  · intro z hz
    change reflectMap A.χ (reflectMap A.ψ z)=z
    simp only [reflectMap_apply,conj_conj,A.left_inverse (conj_mem_ball_zero.2 hz)]
  · intro z hz
    change reflectMap A.ψ (reflectMap A.χ z)=z
    simp only [reflectMap_apply,conj_conj,A.right_inverse (hConj _ hz)]
  · intro z hz
    change attractingMultiplier d p (conj (A.ψ (conj z)))=z^(d-1)
    rw [attracting_multiplier_reflect hd (hp (A.ψ_maps (conj_mem_ball_zero.2 hz))),
      A.normalize _ (conj_mem_ball_zero.2 hz),map_pow,conj_conj]

theorem reflected_chart_center_radius {d p:ℕ}(hd:2≤d){a:ℂ}(ha:a∈attractingPeriodLocus d p)
    (A:HyperbolicMultiplierChart d p a):
    ‖deriv (reflectedMultiplierChart hd ha A).ψ 0‖=‖deriv A.ψ 0‖ := by
  change ‖deriv (reflectMap A.ψ) 0‖=_
  rw [reflectMap_derivative,map_zero,norm_conj]

theorem reflect_closed_disk_continuity {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1)):
    ContinuousOn (reflectMap F) (closedBall 0 1):=
  continuous_conj.comp_continuousOn (hF.comp continuous_conj.continuousOn
    (fun _ hx=>conj_mem_closedBall_zero.2 hx))

theorem reflect_closed_disk_agreement {F G:ℂ→ℂ}(h:EqOn F G (ball 0 1)):
    EqOn (reflectMap F) (reflectMap G) (ball 0 1):=by
  intro z hz
  simp only [reflectMap_apply,h (conj_mem_ball_zero.2 hz)]

/-- Reflection preserves every actual marked satellite Link; both
charts, the physical endpoint, the actual old periodic point and
the normalized marked multiplier angle are reflected together. -/
theorem actual_link_reflect {d p k:ℕ}(hd:2≤d){a b:ℂ}(L:Link d p k a b):
    Link d p k (conj a) (conj b) := by
  refine ⟨center_reflect L.ha,center_reflect L.hb,L.hk,?_⟩
  obtain ⟨a₀,b₀,ha,hb,A,B,F,G,ξ,z,hA,hB,hF,hFE,hG,hGE,hξ,hPrim,hAtt,hCl,hPer,hMu⟩:=L.mark
  refine ⟨conj a₀,conj b₀,attracting_period_reflect ha,attracting_period_reflect hb,
    reflectedMultiplierChart hd ha A,reflectedMultiplierChart hd hb B,reflectMap F,reflectMap G,conj ξ,conj z,
    ?_,?_,reflect_closed_disk_continuity hF,reflect_closed_disk_agreement hFE,
    reflect_closed_disk_continuity hG,reflect_closed_disk_agreement hGE,by rwa [norm_conj],?_,?_,?_,?_,?_⟩
  · change conj A.center=conj a
    rw [hA]
  · change conj B.center=conj b
    rw [hB]
  · rw [←map_pow]
    exact primitive_root_reflect hPrim
  · simp [reflectMap_apply,hAtt]
  · rw [←hyperbolic_component_closure_reflect]
    exact ⟨G 1,hCl,by simp⟩
  · simpa using exact_period_reflect hPer
  · simp [reflectMap_apply,cycleMultiplier_reflect,hMu]

theorem actual_chain_reflect {d Q n:ℕ}(hd:2≤d){a:ℂ}(H:Chain d Q n a):
    Chain d Q n (conj a) := by
  induction H with
  | main h=>simpa using Chain.main (Q:=Q) h
  | sat _ L hk ih=>exact Chain.sat ih (actual_link_reflect hd L) hk

/-- The logarithmic coordinate's real direction exactly changes sign
when reflecting a near-root normalized point. No branch switch at
any co-root is being assumed. -/
theorem reciprocal_log_reflect {ξ:ℂ}(hξ:0<ξ.re):
    T (Complex.log (conj ξ))= -conj (T (Complex.log ξ)):=by
  rw [Complex.log_conj ξ (fun h=>not_lt_of_ge hξ.le (Complex.arg_eq_pi_iff.1 h).1)]
  unfold T
  rw [map_div₀,map_mul,map_mul,map_ofNat,conj_ofReal,conj_I]
  ring

theorem near_root_reciprocal_log_reflect {ξ:ℂ}{ρ:ℝ}(hρ:ρ<1)(hξ:ξ∈closedBall (1:ℂ) ρ):
    T (Complex.log (conj ξ))= -conj (T (Complex.log ξ)):=by
  apply reciprocal_log_reflect
  have hB:=mem_closedBall_iff_norm.1 hξ
  have he:=abs_re_le_norm (ξ-1)
  have he':|ξ.re-1|≤ρ:=by simpa using he.trans hB
  linarith [(abs_le.1 he').1]

/-- Analytic root-neighborhood chart reflection with EXACT derivative
norms and unchanged domains. -/
theorem reflected_root_chart_geometry {P:ℂ→ℂ}{R ρ D:ℝ}
    (hP:DifferentiableOn ℂ P (ball 1 R))(hPi:InjOn P (ball 1 R))
    (hD:∀w∈closedBall (1:ℂ) ρ,‖deriv P w‖≤D):
    DifferentiableOn ℂ (reflectMap P) (ball 1 R)∧InjOn (reflectMap P) (ball 1 R)∧
    ∀w∈closedBall (1:ℂ) ρ,‖deriv (reflectMap P) w‖≤D := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_conj_conj_iff.2
      ((hP _ (conj_mem_ball_one.2 hz)).differentiableAt (isOpen_ball.mem_nhds (conj_mem_ball_one.2 hz)))
  · intro z hz w hw he
    exact isometry_conj.injective (hPi (conj_mem_ball_one.2 hz) (conj_mem_ball_one.2 hw) (isometry_conj.injective he))
  · intro w hw
    rw [reflectMap_derivative,norm_conj]
    exact hD _ (conj_mem_closedBall_one.2 hw)

/-- Reflection reverses the real reciprocal-log coordinate while
preserving the imaginary direction; actual physical coordinates
match exactly, even before a modulus or distortion estimate. -/
theorem actual_hard_coordinate_reflect (P:ℂ→ℂ)(z:ℂ):
    GeneralMultibrot.UnboundedHardBarrierCore.coord (reflectMap P) (-conj z)=
      conj (GeneralMultibrot.UnboundedHardBarrierCore.coord P z) := by
  have he:T (-conj z)=conj (T z):=by
    unfold T
    rw [map_div₀,map_mul,map_mul,map_ofNat,conj_ofReal,conj_I,div_neg]
    ring
  unfold GeneralMultibrot.UnboundedHardBarrierCore.coord
  rw [he,exp_conj,reflectMap_apply,conj_conj]

/-- All OTHER normalized unit roots of the multiplier-power map
are uniformly separated from the marked root 1 at each fixed d.
Consequently a fixed-size neighborhood of any co-root is an
ordinary, not root-near, case for the hard-record estimate. -/
theorem other_normalized_roots_uniform_buffer {d:ℕ}(hd:2≤d):
    ∃ δ:ℝ,0<δ∧∀ ω:ℂ,ω^(d-1)=1→ω≠1→∀ ξ:ℂ,‖ξ-ω‖≤δ→δ≤‖ξ-1‖:=by
  let C:Set ℂ:={ω|ω^(d-1)=1∧ω≠1}
  have hC:C.Finite:=(GeneralMultibrot.PowerCovering.powerFiber_finite (d-1) (by omega) (1:ℂ) one_ne_zero).subset
    (fun ω hω=>hω.1)
  have hNo:(1:ℂ)∈Cᶜ:=fun h=>h.2 rfl
  obtain ⟨r,hr,hSub⟩:=Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds hNo)
  refine ⟨r/2,half_pos hr,?_⟩
  intro ω hω hωne ξ hξ
  have hw:ω∈C:=⟨hω,hωne⟩
  have hD:r≤‖ω-1‖:=le_of_not_gt (fun h=>hSub (mem_ball_iff_norm.2 h) hw)
  have ht:=norm_sub_le (ω-ξ) (1-ξ)
  rw [show ω-ξ-(1-ξ)=ω-1 by ring,norm_sub_rev ω ξ,norm_sub_rev (1:ℂ) ξ] at ht
  linarith

end GeneralMultibrot.ActualSatelliteLinkConjugation
