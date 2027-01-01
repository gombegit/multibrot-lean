/- Actual captured continuation on a connected-parameter dynamical plane is literally the ordinary external ray at every positive height. Finite interval lift uniqueness through the actual polynomial return proves this without local connectivity or any assumed landing theorem. -/
module
public import GeneralMultibrot.ActualContainMarking
public import GeneralMultibrot.ActualBasedRayTransfer
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.CanonicalIdeal (local_lift_eq)
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualBasedRayTransfer GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
set_option maxHeartbeats 1700000

lemma ordinary_depth_fixed_return {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {θ:ℝ}(hθ:(phaseAngle θ)^(d^n)=phaseAngle θ)(t:ℝ):
    (criticalIter d c)^[n] (dynamicalDepthPoint d hd c θ (t+n))=dynamicalDepthPoint d hd c θ t:=by
  have hG:greenPotential d c 0<(d:ℝ)^(-(t+(n:ℝ))):=by rw [greenPotential_zero_of_mem hd hc];positivity
  rw [depthPoint_iterate hd hG n,show t+(n:ℝ)-n=t by ring]
  rw [depth_eq_strip hd (θ:=(d:ℝ)^n*θ) (τ:=t) rfl,depth_eq_strip hd (θ:=θ) (τ:=t) rfl]
  apply (physicalStrip_fibers hd hc (q:=((d:ℝ)^(-t),(d:ℝ)^n*θ)) (q':=((d:ℝ)^(-t),θ)) (by positivity) (by positivity)).2
  have he:phaseAngle ((d:ℝ)^n*θ)=phaseAngle θ:=by rw [←Nat.cast_pow,phaseAngle_pow,hθ]
  exact ⟨rfl,phaseAngle_eq_iff.1 he.symm⟩

/-- A true captured ray with its exact first fundamental interval
and return relation is equal to the literal ambient ray for all depths. -/
theorem actual_captured_ray_eq_ordinary {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}(hc:c∈multibrotSet d)
    {θ:ℝ}(hθ:(phaseAngle θ)^(d^n)=phaseAngle θ){Y:ℝ → ℂ}
    (hYc:ContinuousOn Y (Ioi 0))
    (hYG:∀t:ℝ,0 < t  →  greenPotential d c (Y t)=(d:ℝ)^(-t))
    (hYb:∀t:ℝ,0 < t  →  (criticalIter d c)^[n] (Y (t+n))=Y t)
    (hInit:∀t:ℝ,0 < t  →  t≤n  →  Y t=dynamicalDepthPoint d hd c θ t):
    ∀t:ℝ,0 < t  →  Y t=dynamicalDepthPoint d hd c θ t:=by
  let F:ℂ → ℂ:=(criticalIter d c)^[n]
  let R:ℝ → ℂ:=dynamicalDepthPoint d hd c θ
  have hR:Continuous R:=depthPoint_continuous hd hc θ
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hLoc:∀t:ℝ,0 < t  →  ∃V:Set ℂ,IsOpen V∧Y t∈V∧InjOn F V:=by
    intro t ht
    apply local_iterate_inj_of_avoids_marks hd c n
    intro hm
    obtain ⟨i,hi⟩:=hm
    have hPos:0<greenPotential d c (F (Y t)):=by
      change 0<greenPotential d c ((criticalIter d c)^[n] (Y t))
      rw [greenPotential_iterate d hd,hYG t ht];positivity
    change criticalOrbit d c i=F (Y t) at hi
    rw [←hi,criticalOrbit,greenPotential_iterate d hd,greenPotential_zero_of_mem hd hc,mul_zero] at hPos
    exact (lt_irrefl 0) hPos
  have hFull:∀k:ℕ,∀t:ℝ,0 < t  →  t≤((k:ℝ)+1)*n  →  Y t=R t:=by
    intro k
    induction k with
    | zero=>intro t ht ht';exact hInit t ht (by simpa using ht')
    | succ k ih=>
      intro t ht ht'
      let a:=((k:ℝ)+1)*n
      let b:=((k:ℝ)+2)*n
      have ha:0<a:=by dsimp [a];positivity
      have han:(n:ℝ)≤a:=by dsimp [a];nlinarith [show (0:ℝ)≤(k:ℝ) by positivity]
      have hb:a≤b:=by dsimp [a,b];linarith
      have hEq:∀u∈Icc a b,F (Y u)=F (R u):=by
        intro u hu
        by_cases he:u=a
        · exact congrArg F (ih u (by rwa [he]) (by rw [he]))
        · have hu0:0 < u-(n:ℝ):=by have hua:=lt_of_le_of_ne hu.1 (Ne.symm he);linarith
          have hu1:u-(n:ℝ)≤a:=by dsimp [a,b] at hu ⊢;linarith [hu.2]
          have h₁:F (Y u)=Y (u-n):=by simpa only [sub_add_cancel] using hYb (u-n) hu0
          have h₂:F (R u)=R (u-n):=by simpa only [sub_add_cancel] using ordinary_depth_fixed_return hd hc hθ (u-n)
          exact h₁.trans ((ih _ hu0 hu1).trans h₂.symm)
      by_cases hta:t≤a
      · exact ih t ht hta
      · have htb:t≤b:=by dsimp [b];push_cast at ht';linarith
        have htc:ContinuousOn Y (Icc a b):=hYc.mono (fun u hu=>ha.trans_le hu.1)
        have hAll:=local_lift_eq (q:=F) isPreconnected_Icc htc hR.continuousOn
          (fun u hu=>hLoc u (ha.trans_le hu.1)) hEq (left_mem_Icc.2 hb) (ih a ha le_rfl)
        exact hAll t ⟨le_of_not_ge hta,htb⟩
  intro t ht
  obtain ⟨k,hk⟩:=exists_nat_gt (t/(n:ℝ))
  exact hFull k t ht (by have h₁: t<(k:ℝ)*n:=(div_lt_iff₀ hnR).1 hk;nlinarith)

/-- The true captured terminal access therefore supplies the actual
landing angle needed by the checked little-return noncut theorem. -/
theorem actual_captured_ray_landing_angle {d n:ℕ}(hd:2≤d)(hn:0<n){c α:ℂ}(hc:c∈multibrotSet d)
    {θ:ℝ}(hθ:(phaseAngle θ)^(d^n)=phaseAngle θ){Y:ℝ → ℂ}
    (hYc:ContinuousOn Y (Ioi 0))
    (hYG:∀t:ℝ,0 < t  →  greenPotential d c (Y t)=(d:ℝ)^(-t))
    (hYb:∀t:ℝ,0 < t  →  (criticalIter d c)^[n] (Y (t+n))=Y t)
    (hInit:∀t:ℝ,0 < t  →  t≤n  →  Y t=dynamicalDepthPoint d hd c θ t)
    (hLand:Tendsto Y atTop (𝓝 α)):θ∈landingAngles d hd c α:=by
  have he:=actual_captured_ray_eq_ordinary hd hn hc hθ hYc hYG hYb hInit
  have hLand':Tendsto (dynamicalDepthPoint d hd c θ) atTop (𝓝 α):=hLand.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using he t ht)
  have hdR:1 < (d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hlog:Tendsto (fun u:ℝ=> -Real.logb (d:ℝ) u) (𝓝[>]0) atTop:=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_logb_nhdsGT_zero hdR)
  have hT:=hLand'.comp hlog
  change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 α)
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hup:0 < u:=hu
  have hPow:(d:ℝ)^(-(-Real.logb (d:ℝ) u))=u:=by rw [neg_neg,Real.rpow_logb (by linarith) hdR.ne' hup]
  change dynamicalDepthPoint d hd c θ (-Real.logb (d:ℝ) u)=rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ) u
  rw [depth_eq_strip hd hPow,physicalStrip_eq_angle_ray]

end GeneralMultibrot.ActualContain
