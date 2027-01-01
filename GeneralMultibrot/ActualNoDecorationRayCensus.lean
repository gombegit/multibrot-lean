/- The precise periodic landing-ray census in Schleicher Thm4.1:
all low-period rays retain their repelling analytic landing branches
along the actual finite-cut chamber. The original center's attracting
exact-period branch cannot coincide with any such ray at the endpoint,
because fixed-root branch uniqueness on the actual path propagates
coincidence back to the center. No multiplier or root census assumed. -/
module
public import GeneralMultibrot.ActualNoDecorationPeriodicCover
public import GeneralMultibrot.ActualWakeRepellingGap
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.ActualPeriodicRayBranchLocus
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualRepellingColandingLocus
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationPeriodicCover
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.ActualPeriodicRayBranchLocus GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualNoDecorationRayCensus
set_option maxHeartbeats 3200000

/-- A lifted original periodic branch starting at an attracting mark
cannot end at the landing of any of the fixed periodic phases whose
finite forbidden set was missed throughout the original path. -/
theorem attracting_branch_excludes_low_ray_at_end
    {d n m:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(P:Path a b)(Z:unitInterval→ℂ)(hZ:Continuous Z)
    (hFix:∀t:unitInterval,orbitPoint d (P t) (Z t) n=Z t)
    (hAttract:‖cycleMultiplier d (P 0) (Z 0) n‖<1)
    {u:ℂ}(hu:‖u‖=1)(hPer:u^(d^m)=u)
    (hAvoid:∀t:unitInterval,P t∉forbiddenPeriodicPhaseSet d hd m u)
    (hb:b∈multibrotSet d):
    ¬Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) b u) (𝓝[>]0) (𝓝 (Z 1)):=by
  intro hLand
  let D:=LandingDomain d (fun q=>globalPhi d hd q.1 q.2) u m
  have hPD:MapsTo P univ D:=fun t _=>landingDomain_of_avoids_forbiddenPeriodicPhaseSet hd hm hPer (hAvoid t)
  obtain ⟨Y,hYa,hY⟩:=analytic_periodic_landing_actual hd E hE hu hm hPer
  have hEnd:= (hY (P 1) (hPD (mem_univ _))).2.2
  rw [P.target,unbroken_periodic_ray_eq_connected hd hb u] at hEnd
  have hEqEnd:Z 1=Y (P 1):=by rw[P.target];exact tendsto_nhds_unique hLand hEnd
  have hYY:Continuous (Y∘P):=continuousOn_univ.1
    (hYa.continuousOn.comp P.continuous.continuousOn hPD)
  have hZY(t:unitInterval):Z t=Y (P t):=by
    refine branch_agreement_of_preconnected (d:=d) (m:=n*m) (P:=P) (Z:=Z) (W:=Y∘P)
      P.continuous hZ hYY ?_ ?_ ?_ 1 hEqEnd t
    · intro t'
      exact (show IsPeriodicPt (criticalIter d (P t')) n (Z t') from hFix t').mul_const m
    · intro t'
      rw[Nat.mul_comm]
      exact (show IsPeriodicPt (criticalIter d (P t')) m (Y (P t')) from (hY (P t') (hPD (mem_univ _))).1.2).mul_const n
    · intro t' he
      have hRep:= (hY (P t') (hPD (mem_univ _))).2.1
      have hNorm:1<‖cycleMultiplier d (P t') (Y (P t')) (n*m)‖:=by
        rw[Nat.mul_comm,cycleMultiplier_period_mul (hY (P t') (hPD (mem_univ _))).1,norm_pow]
        exact one_lt_pow₀ hRep hn.ne'
      change cycleMultiplier d (P t') (Y (P t')) (n*m)=1 at he
      exact (ne_of_gt hNorm) (by rw[he,norm_one])
  have hEq0:=hZY 0
  have hAtt:‖cycleMultiplier d (P 0) (Z 0) (n*m)‖<1:=by
    rw[cycleMultiplier_period_mul (show PeriodicPointOfPeriod d (P 0) (Z 0) n from ⟨hn,hFix 0⟩),norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hAttract hm.ne'
  have hRep:1<‖cycleMultiplier d (P 0) (Y (P 0)) (n*m)‖:=by
    rw[Nat.mul_comm,cycleMultiplier_period_mul (hY (P 0) (hPD (mem_univ _))).1,norm_pow]
    exact one_lt_pow₀ (hY (P 0) (hPD (mem_univ _))).2.1 hn.ne'
  rw[hEq0] at hAtt
  exact (not_lt_of_gt hRep) hAtt

/-- The source mark is the actual exact-period p center orbit.
A repelling endpoint branch must have a landing external phase of
absolute period p*s, s≥2. This is the nontrivial satellite census,
obtained using the actual finite low-ray exclusion along the original
path and the genuine repelling access theorem. -/
theorem actual_low_cut_ray_census
    {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b z:ℂ}(P:Path a b)(ha:ExactPeriodicPoint d a z p)
    (haAttract:‖cycleMultiplier d a z p‖<1)(hb:b∈multibrotSet d)
    (hAvoid:∀u:ℂ,‖u‖=1→u^(d^p)=u→
       ∀t:unitInterval,P t∉forbiddenPeriodicPhaseSet d hd p u)
    (hRepEnd:∀w:ℂ,ExactPeriodicPoint d b w p→1<‖cycleMultiplier d b w p‖):
    ∃Z:unitInterval→ℂ,Continuous Z∧Z 0=z∧
      (∀t:unitInterval,ExactPeriodicPoint d (P t) (Z t) p)∧
      ∃s:ℕ,2≤s∧∃A:ℝ,A∈landingAngles d hd b (Z 1)∧
        (phaseAngle A)^(d^(p*s))=phaseAngle A∧
        (∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*s≤k):=by
  have hSimple(t:unitInterval):P t∉parabolicReturnParameters d p:=by
    intro h
    exact hAvoid 1 (by simp) (by simp) t (Or.inl h)
  obtain ⟨Z,hZ,hZ0,hTrack⟩:=actual_periodic_exact_branch_along_nonparabolic_path hd hp P hSimple ha
  have hEnd:ExactPeriodicPoint d b (Z 1) p:=P.target ▸ hTrack 1
  have hRep:=hRepEnd _ hEnd
  obtain ⟨u,hu,⟨m,hm,hPer⟩,hLand⟩:=repelling_periodic_ray_accessible hd hp (globalChart d hd) hb hEnd.periodic.2 hRep
  obtain ⟨A,hA⟩:=GeneralMultibrot.ActualCoLandingPeriod.exists_real_angle hu
  have hAland:A∈landingAngles d hd b (Z 1):=by
    change Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) b (phaseAngle A)) (𝓝[>]0) (𝓝 (Z 1))
    rwa[hA]
  let m₀:=Function.minimalPeriod (fun v:ℂ=>v^d) u
  have hUper:IsPeriodicPt (fun v:ℂ=>v^d) m u:=by
    change (fun v:ℂ=>v^d)^[m] u=u
    rwa[iterate_phase_power]
  have hm₀:0<m₀:=hUper.minimalPeriod_pos hm
  have hPer₀:u^(d^m₀)=u:=by
    have h:=Function.iterate_minimalPeriod (f:=fun v:ℂ=>v^d) (x:=u)
    simpa only[iterate_phase_power] using h
  have hDiv:p∣m₀:=point_period_dvd_phase_period hd hb hEnd hAland (by rwa[hA])
  obtain ⟨s,hs⟩:=hDiv
  have hs₂:2≤s:=by
    by_contra! h
    have hs1:s=1:=by
      have hs0:s≠0:=by intro he;rw[he,mul_zero] at hs;exact hm₀.ne' hs
      omega
    have hM:m₀=p:=by rw[hs,hs1,mul_one]
    have hP:u^(d^p)=u:=hM ▸ hPer₀
    have hAtt:‖cycleMultiplier d (P 0) (Z 0) p‖<1:=by rwa[P.source,hZ0]
    exact (attracting_branch_excludes_low_ray_at_end hd hp hp E hE P Z hZ
      (fun t=>(hTrack t).periodic.2) hAtt hu hP (hAvoid u hu hP) hb) hLand
  refine ⟨Z,hZ,hZ0,hTrack,s,hs₂,A,hAland,?_,?_⟩
  · rw[←hs,hA];exact hPer₀
  · intro k hk hP
    rw[←hs]
    have hK:IsPeriodicPt (fun v:ℂ=>v^d) k u:=by
      rw[hA] at hP
      change (fun v:ℂ=>v^d)^[k] u=u
      rwa[iterate_phase_power]
    exact hK.minimalPeriod_le hk

end GeneralMultibrot.ActualNoDecorationRayCensus
