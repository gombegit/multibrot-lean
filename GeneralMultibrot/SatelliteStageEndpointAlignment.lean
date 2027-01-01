/- SPDX-License-Identifier: Apache-2.0
Exact endpoint matching for the physical stages at an actual satellite
root. Anchored half-plane charts and their Jordan closures are unique
under the true return model; all logarithms use the literal principal
branch, and positive-height equality of physical rays includes their
landing endpoint by continuity. -/
module
public import GeneralMultibrot.ActualPositiveStageE
public import GeneralMultibrot.ActualHyperbolicStageBFixed
public import GeneralMultibrot.ActualRootCommonLogMarks
public import GeneralMultibrot.SatelliteActualSingleReturn
public import GeneralMultibrot.SatelliteActualClosedSide

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteTwoMarkRootLimit GeneralMultibrot.SatelliteMovingJointChart
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.AttractingBasinImmediate
namespace GeneralMultibrot.SatelliteStageEndpointAlignment
noncomputable section
set_option maxHeartbeats 1800000

lemma actual_anchored_chart_unique {d n:ℕ}(hd:2≤d){c ξ:ℂ}(hξ:‖ξ‖=1)
    {t:ℝ}(ht:0<t)(ht':t<1){Φ Ψ:ℂ→ℂ}
    (hΦ:Conf Φ (fatouComponent d c 0))(hΦ0:Φ I=0)
    (hΨ:Conf Ψ (fatouComponent d c 0))(hΨ0:Ψ I=0)
    (hF:∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (normalizedReturn d ξ t z))
    (hG:∀ z∈Hp,(criticalIter d c)^[n] (Ψ z)=Ψ (normalizedReturn d ξ t z)):
    EqOn Φ Ψ Hp := by
  have hv:normalizedReturn d ξ t I∈Hp:=normalizedReturn_maps (by omega) hξ ht.le ht' SatelliteTwoCoords.I_mem
  have hne:normalizedReturn d ξ t I≠I:=by
    simpa using normalizedIter_I_nonfixed hd hξ ht ht' (j:=1) one_pos
  have hF':(criticalIter d c)^[n] 0=Φ (normalizedReturn d ξ t I):=by
    simpa only [hΦ0] using hF I SatelliteTwoCoords.I_mem
  have hG':(criticalIter d c)^[n] 0=Ψ (normalizedReturn d ξ t I):=by
    simpa only [hΨ0] using hG I SatelliteTwoCoords.I_mem
  exact halfplane_two_marks hΨ hΦ.diff (fun _ hz=>hΦ.mem hz) (hΦ0.trans hΨ0.symm) hv hne (hF'.symm.trans hG')

lemma actual_closed_chart_unique {t:ℝ}(ht:0≤t)(ht':t<1)
    {Φ Φ' B B':ℂ→ℂ}(hΦ:EqOn Φ Φ' Hp)
    (hB:JordanChart B)(hB':JordanChart B')
    (hEq:EqOn B (Φ∘toHalfPlane t) (ball 0 1))
    (hEq':EqOn B' (Φ'∘toHalfPlane t) (ball 0 1)):
    EqOn B B' (closedBall 0 1):=by
  have h:EqOn B B' (ball 0 1):=by
    intro w hw
    exact (hEq hw).trans ((hΦ (width_to_half_maps ht ht' hw)).trans (hEq' hw).symm)
  exact h.of_subset_closure hB.cont hB'.cont ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])

lemma parent_log_unique {d k:ℕ}{ξ:ℂ}{q:ℝ}(hq:0<q){L:ℂ}
    (hL:exp L=chi q (marks d ξ q k)) (hIm:|L.im|≤π/2):
    L=log (parentRootW d k ξ q):=by
  rw [parentRootW,if_neg (not_le.2 hq),←hL,Complex.log_exp]
  · exact (abs_le.1 hIm).1.trans_lt' (by linarith [Real.pi_pos])
  · linarith [(abs_le.1 hIm).2,Real.pi_pos]

lemma child_log_unique {d:ℕ}(hd:2≤d){L:ℂ}
    (hL:exp L=chi (1/3) ((1/2:ℂ)^d)) (hIm:L.im=0):
    L=log (rootW d (1/3)) := by
  have hr:radius (1/3)=(1/2:ℝ):=by norm_num [radius]
  have hW:=rootW_eq_actual_positive hd (q:=1/3) (by norm_num) (by norm_num)
  rw [first_mark (by omega:0<d) (by norm_num:0<(1/3:ℝ)) (by norm_num:(1/3:ℝ)<1),hr,one_mul] at hW
  have hCast:((1/2:ℝ):ℂ)=1/2:=by norm_num
  rw [hCast] at hW
  rw [hW,←hL,Complex.log_exp]
  · rw [hIm];linarith [Real.pi_pos]
  · rw [hIm];exact Real.pi_pos.le

lemma path_eq_of_positive {a b a' b':ℂ}{R:Path a b}{R':Path a' b'}
    (h:∀ t:unitInterval,0<t→R t=R' t):
    ∀ t:unitInterval,R t=R' t:=by
  have hEq:EqOn R.extend R'.extend (Ioo (0:ℝ) 1):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact h ⟨t,ht.1.le,ht.2.le⟩ ht.1
  have hAll:=hEq.of_subset_closure (R.continuous_extend.continuousOn)
    (R'.continuous_extend.continuousOn) Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  intro t
  have h' := hAll t.property
  rwa [Path.extend_apply,Path.extend_apply] at h'

lemma logRay_eq_rayPt {d:ℕ}(hd:2≤d)(c:ℂ){u:ℂ}(hu:‖u‖=1)(h:ℝ):
    logRay d hd c ((h:ℂ)+(arg u:ℂ)*I)=rayPt (fun p=>globalChi d hd p.1 p.2) c u h:=by
  have huExp:exp ((arg u:ℂ)*I)=u:=by simpa [hu] using norm_mul_exp_arg_mul_I u
  unfold logRay rayPt
  rw [Complex.exp_add,←Complex.ofReal_exp,huExp]

/-- The endpoint of the Stage B radial frame is the same actual
attracting fixed point as the arbitrarily chosen physical parent
half-plane chart. This removes any mismatch between normalized
Riemann charts used by stages B and C. -/
theorem actual_stage_B_frame_center_alignment {d n:ℕ}(hd:2≤d)
    {cp:ℂ}(A:HyperbolicMultiplierChart d n cp)
    {Z:ℂ→ℂ}(hZ:AnalyticOnNhd ℂ Z (ball 0 1))(hZ0:Z 0=0)
    (hPer:∀ μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n)
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1)
    {ξ:ℂ}(hξ:‖ξ‖=1){q:ℝ}(hq:0<q)(hQ:q<1)
    {Φ:ℂ→ℂ}(hΦ:Conf Φ (fatouComponent d (A.ψ μ) 0))(hΦ0:Φ I=0)
    (hRet:∀ z∈Hp,(criticalIter d (A.ψ μ))^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z)):
    let a:=Φ (toHalfPlane (radius q) 0)
    a=Z μ ∧ fatouComponent d (A.ψ μ) (Z μ)=criticalPhase d (A.ψ μ) 0 := by
  intro a
  obtain ⟨hAttr,hCrit⟩:=center_branch_contains_critical hd A Z hZ hZ0 hPer μ hμ
  have hEq:fatouComponent d (A.ψ μ) (Z μ)=criticalPhase d (A.ψ μ) 0:=connectedComponentIn_eq hCrit
  obtain ⟨_,hPB,hFix,_⟩:=physical_negative_open_chart hd hξ hq hQ hΦ hΦ0 hRet
  have ha:a∈criticalPhase d (A.ψ μ) 0:=hPB.mapsTo (mem_ball_self one_pos)
  have hac: a∈fatouComponent d (A.ψ μ) (Z μ):=hEq.symm ▸ ha
  exact ⟨actual_attracting_return_fixed_unique hd A.center_exact.1 (hPer μ hμ).periodic.2 hAttr hac hFix,hEq⟩

end
end GeneralMultibrot.SatelliteStageEndpointAlignment
