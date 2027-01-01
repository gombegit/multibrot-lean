/-
Exact incidence facts of genuine full moving eventual ray profiles:
positive label injectivity and exclusion of any prescribed critical
orbit point when the physical forbidden bound is enlarged. These
are the direct ingredients of finite actual puzzle graph motion.
-/
module
public import GeneralMultibrot.ActualEventualMarkedProfiles
public import GeneralMultibrot.ActualPeriodicRayPositivePhase

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualEventualMarkedProfiles GeneralMultibrot.ActualPeriodicRayPositivePhase
namespace GeneralMultibrot.ActualEventualProfileIncidence
set_option maxHeartbeats 2500000

/-- Genuine distinct phases have disjoint positive portions of the
full marked inverse-ray profiles (the cutoff B is arbitrary ≥m). -/
theorem markedProfile_phase_eq_positive {d m n B:ℕ} (hd:2≤d) (hn:0<n) (hmB:m≤B)
    {u v:ℂ} (hu:u∈eventualPhaseSet d m n) (hv:v∈eventualPhaseSet d m n)
    {T:motionDomain d hd B n→ℝ} (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (P:MarkedProfile d m n B hd u T) (Q:MarkedProfile d m n B hd v T)
    {p : ℝ × motionDomain d hd B n}
    (hp:p∈Ico (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)))
    (hEq:P.X p=Q.X p):u=v:=by
  let U:=motionDomain d hd B n
  let c:=p.2
  let χ:=fun q : ℂ × ℂ=>globalChi d hd q.1 q.2
  let a:=u^(d^m)
  let b:=v^(d^m)
  let C:=globalChart d hd
  have hA:‖a‖=1:=by simp [a,norm_pow,hu.1]
  have hB:‖b‖=1:=by simp [b,norm_pow,hv.1]
  have hAP:a^(d^n)=a:=hu.2
  have hBP:b^(d^n)=b:=hv.2
  have hAllowA:PhaseAllowed d (fun q=>globalPhi d hd q.1 q.2) c a:=
    (periodicLandingDomain_of_eventualForbidden_avoid hd hA hAP c.2).1
  have hAllowB:PhaseAllowed d (fun q=>globalPhi d hd q.1 q.2) c b:=
    (periodicLandingDomain_of_eventualForbidden_avoid hd hB hBP c.2).1
  have hQ0:0<(d:ℝ)^m:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hT:0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  have hHeight:0<(d:ℝ)^m*T c*(1-p.1):=mul_pos (mul_pos hQ0 hT) (sub_pos.2 hp.1.2)
  have hP:=P.positive_target p hp
  have hQ:=Q.positive_target p hp
  rw [hEq,hQ] at hP
  have hTargets:a=b:=actualPeriodicRay_phase_eq_at_positive_height hd hn hA hB hAP hBP hAllowA hAllowB hHeight hP.symm
  let I:=Icc (0:ℝ) p.1
  let g:ℝ→ℂ:=fun t=>actualPeriodicRay d χ c a n ((d:ℝ)^m*T c*(1-t))
  let r:ℝ→ℂ:=fun t=>P.X (t,c)
  let r':ℝ→ℂ:=fun t=>Q.X (t,c)
  have hI(t:ℝ)(ht:t∈I):t∈Ico (0:ℝ) 1:=⟨ht.1,ht.2.trans_lt hp.1.2⟩
  have hCont:ContinuousOn r I:=P.cont.comp (by fun_prop)
    (fun t ht=>⟨⟨ht.1,(hI t ht).2.le⟩,mem_univ _⟩)
  have hCont':ContinuousOn r' I:=Q.cont.comp (by fun_prop)
    (fun t ht=>⟨⟨ht.1,(hI t ht).2.le⟩,mem_univ _⟩)
  have hr(t:ℝ)(ht:t∈I):(criticalIter d (c:ℂ))^[m] (r t)=g t:=
    P.positive_target (t,c) ⟨hI t ht,mem_univ _⟩
  have hr'(t:ℝ)(ht:t∈I):(criticalIter d (c:ℂ))^[m] (r' t)=g t:=by
    have he:=Q.positive_target (t,c) ⟨hI t ht,mem_univ _⟩
    change orbitPoint d c (r' t) m=actualPeriodicRay d χ c b n ((d:ℝ)^m*T c*(1-t)) at he
    rw [←hTargets] at he
    exact he
  have hAvoid(t:ℝ)(ht:t∈I):g t∉criticalValueSet d c m:=by
    exact fun h=>periodic_positive_ray_avoids_critical_values hd hn hA hAP c.2
      (mul_pos (mul_pos hQ0 hT) (sub_pos.2 (hI t ht).2)) (criticalValueSet_mono_bound hmB h)
  have hAgree:=moving_iterate_roots_eqOn (d:=d) (by omega:0<d) m
    (convex_Icc _ _).isPreconnected (c:=fun _=>c.val) (g:=g)
    continuousOn_const hCont hCont' hr hr' hAvoid ⟨hp.1.1,le_rfl⟩ hEq
  have he:=hAgree (show 0∈I from ⟨le_rfl,hp.1.1⟩)
  change P.X (0,c)=Q.X (0,c) at he
  rw [P.initial,Q.initial] at he
  have hΦ:=congrArg (fun z=>globalPhi d hd c z) he
  change globalPhi d hd c (rayPt χ c u (T c))=
    globalPhi d hd c (rayPt χ c v (T c)) at hΦ
  have huΦ:globalPhi d hd c (rayPt χ c u (T c))=(Real.exp (T c):ℂ)*u:=ray_phi_any C hu.1 (hTH c)
  have hvΦ:globalPhi d hd c (rayPt χ c v (T c))=(Real.exp (T c):ℂ)*v:=ray_phi_any C hv.1 (hTH c)
  rw [huΦ,hvΦ] at hΦ
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hΦ

/-- Every desired actual critical-orbit point is disjoint from a
complete marked ray profile when B≥j+m+n. The proof uses the already
verified genuine critical-value avoidance on the larger allowed cut
domain, including escaping parameters. -/
theorem markedProfile_avoids_criticalOrbit {d m n B j:ℕ} (hd:2≤d) (hn:0<n)
    (hBound:j+m+n≤B) {u:ℂ} (hu:u∈eventualPhaseSet d m n)
    {T:motionDomain d hd B n→ℝ} (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (P:MarkedProfile d m n B hd u T)
    {p : ℝ × motionDomain d hd B n}
    (hp:p∈Icc (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n))):
    P.X p≠criticalOrbit d p.2 j:=by
  intro hEq
  let c:=p.2
  let C:=globalChart d hd
  let v:=u^(d^m)
  let χ:=fun q : ℂ × ℂ=>globalChi d hd q.1 q.2
  have hv:‖v‖=1:=by simp [v,norm_pow,hu.1]
  have hvP:v^(d^n)=v:=hu.2
  have hT:0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  have hIt:orbitPoint d c (criticalOrbit d c j) m=criticalOrbit d c (m+j):=by
    change orbitPoint d c (orbitPoint d c 0 j) m=orbitPoint d c 0 (m+j)
    rw [orbitPoint_add]
  by_cases ht:p.1<1
  · have hPos:0<(d:ℝ)^m*T c*(1-p.1):=mul_pos
      (mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) hT) (sub_pos.2 ht)
    have he:=P.positive_target p ⟨⟨hp.1.1,ht⟩,hp.2⟩
    rw [hEq,hIt] at he
    change criticalOrbit d c (m+j)=actualPeriodicRay d χ c v n ((d:ℝ)^m*T c*(1-p.1)) at he
    by_cases hK:0<m+j
    · exact (not_mem_criticalValueSet_iff.mp (periodic_positive_ray_avoids_critical_values hd hn hv hvP c.2 hPos))
        (m+j) hK (by omega) he.symm
    · have hK0:m+j=0:=by omega
      have hAllow:PhaseAllowed d (fun q=>globalPhi d hd q.1 q.2) c v:=
        (periodicLandingDomain_of_eventualForbidden_avoid hd hv hvP c.2).1
      have hNext:=congrArg (fun z:ℂ=>(criticalIter d c)^[n] z) he
      rw [actualPeriodicRay_shift hd C hv hn hvP hAllow hPos,hK0,criticalOrbit_zero] at hNext
      change orbitPoint d c 0 n=actualPeriodicRay d χ c v n ((d:ℝ)^n*((d:ℝ)^m*T c*(1-p.1))) at hNext
      rw [orbitPoint_at_critical] at hNext
      have hNPos:0<(d:ℝ)^n*((d:ℝ)^m*T c*(1-p.1)):=mul_pos
        (pow_pos (by exact_mod_cast (show 0<d by omega)) _) hPos
      exact (not_mem_criticalValueSet_iff.mp (periodic_positive_ray_avoids_critical_values hd hn hv hvP c.2 hNPos))
        n hn (by omega) hNext.symm
  · have ht':p.1=1:=by linarith [hp.1.2]
    have he:p=(1,c):=Prod.ext ht' rfl
    rw [he] at hEq
    have hFix:orbitPoint d c (orbitPoint d c (P.X (1,c)) m) n=
        orbitPoint d c (P.X (1,c)) m:=(P.endpoint c).1.2
    rw [hEq,hIt] at hFix
    by_cases hK:0<m+j
    · exact (not_mem_criticalValueSet_iff.mp (periodic_endpoint_avoids_critical_values (m:=B) hd c.2 hFix))
        (m+j) hK (by omega) rfl
    · have hK0:m+j=0:=by omega
      rw [hK0,criticalOrbit_zero] at hFix
      exact (not_mem_criticalValueSet_iff.mp
        (periodic_endpoint_avoids_critical_values (m:=B) hd c.2 hFix))
        n hn (by omega) ((orbitPoint_at_critical d c n).symm.trans hFix).symm

end GeneralMultibrot.ActualEventualProfileIncidence
