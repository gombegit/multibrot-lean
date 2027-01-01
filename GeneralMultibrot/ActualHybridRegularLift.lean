/-
Regularity of all marked inverse ray fibers follows from the actual
critical orbit avoiding the marked dividing point. In particular
at every true superattracting center a genuine repelling divider
has this property, and it passes to the true little model by the
actual conjugacy. No separate model regularity hypothesis.
-/
module
public import GeneralMultibrot.ActualHybridMarkedPreimagePhases
public import GeneralMultibrot.HyperbolicComponents
public import GeneralMultibrot.LevinUniqueCycle
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
noncomputable section
namespace GeneralMultibrot.ActualHybridRegularLift
set_option maxHeartbeats 1200000

/-- Every genuine backward inverse fiber of a point outside the
forward critical orbit consists of regular points. -/
theorem regular_fiber_of_no_critical_orbit {d m:ℕ} (hd:2≤d) {c b:ℂ}
    (hAvoid:∀k:ℕ,0<k→(criticalIter d c)^[k] 0≠b) {z:ℂ}
    (hz:(criticalIter d c)^[m] z=b) :
    cycleMultiplier d c z m≠0 := by
  intro h
  obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd c z m).1 h
  change (criticalIter d c)^[i] z=0 at he
  have hEq:(criticalIter d c)^[m-i] 0=b := by
    rw [←he,←iterate_add_apply,Nat.sub_add_cancel hi.le,hz]
  exact hAvoid (m-i) (by omega) hEq

/-- A genuine center's critical orbit cannot reach a noncritical
periodic divider. Compare the period products at a common multiple,
not only the values of the two alleged periods. -/
theorem center_critical_orbit_avoids_regular_periodic {d N n:ℕ} (hd:2≤d)
    {c b:ℂ} (hCenter:IsCenter d c N) (hP:PeriodicPointOfPeriod d c b n)
    (hμ:cycleMultiplier d c b n≠0) :
    ∀ k:ℕ,orbitPoint d c 0 k≠b := by
  intro k h
  have hPerN:PeriodicPointOfPeriod d c b N := h ▸ (hCenter.periodic.iterate k)
  have hM0:cycleMultiplier d c b N=0 := by
    have he:=cycleMultiplier_periodic_shift hCenter.periodic k
    rw [h,hCenter.multiplier_zero hd] at he
    exact he
  have hMult0:cycleMultiplier d c b (N*n)=0 := by rw [cycleMultiplier_multiple hPerN,hM0,zero_pow hP.1.ne']
  rw [Nat.mul_comm,cycleMultiplier_multiple hP] at hMult0
  exact pow_ne_zero _ hμ hMult0

/-- The old exact return conjugacy transports avoidance of the
physical postcritical orbit to avoidance for the intrinsic model. -/
theorem actual_hybrid_model_critical_orbit_avoids {d n:ℕ} {c a b:ℂ} (L:LittleReturn d c n)
    (hn:0<n) (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0) (hJi:InjOn J L.V)
    (hKV:littleFill L⊆V0)
    (hConj:∀ z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hAvoid:∀k:ℕ,0<k→(criticalIter d c)^[k] 0≠b) :
    ∀ k:ℕ,0<k→(criticalIter d a)^[k] 0≠J b := by
  let F:=(criticalIter d c)^[n]
  let g:=criticalIter d a
  have hKV':littleFill L⊆L.V := (littleFill_subset_U L).trans (subset_closure.trans L.closureIn)
  have hKiter(i:ℕ):F^[i] 0∈littleFill L := by intro j;change F^[j] (F^[i] 0)∈L.U;rw [←iterate_add_apply];exact h0 _
  have hConjIter(i:ℕ):J (F^[i] 0)=g^[i] 0 := by
    induction i with
    | zero=>simpa using hJ0
    | succ i ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hConj _ (hKV (hKiter i)),ih]
  intro k hk he
  have he':F^[k] 0=b := hJi (hKV' (hKiter k)) (hKV' hb) ((hConjIter k).trans he)
  have he'':(criticalIter d c)^[n*k] 0=b := by rw [iterate_mul];exact he'
  exact hAvoid (n*k) (Nat.mul_pos hn hk) he''

/-- Complete exact old marked preimage phase bijection from one
postcritical avoidance condition only. -/
theorem actual_hybrid_marked_preimage_phase_bijection_of_avoids {d n m q:ℕ}
    (hd:2≤d) (hn:0<n) (hq:0<q) {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u v:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1) (huP:u^(d^(n*q))=u) (hv:‖v‖=1)
    (huRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (hAvoid:∀k:ℕ,0<k→(criticalIter d c)^[k] 0≠b) :
    ∃ H:ℂ→ℂ,BijOn H (physicalMarkedLiftPhases L hd m b u) {p:ℂ|p^(d^m)=v} ∧
      ∀w∈physicalMarkedLiftPhases L hd m b u,
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w)) ∧
        ∀z∈littleFill L,((criticalIter d c)^[n])^[m] z=b→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H w)) (𝓝[>] 0) (𝓝 (J z)) := by
  have hAvoidA:=actual_hybrid_model_critical_orbit_avoids L hn h0 hb hJ0 hJi hKV hConj hAvoid
  apply actual_hybrid_marked_preimage_phase_bijection hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hb hu huP hv huRay hvRay hvLim
  · intro z hz he
    apply regular_fiber_of_no_critical_orbit hd hAvoid
    rw [Function.iterate_mul]
    exact he
  · intro z he
    exact regular_fiber_of_no_critical_orbit hd hAvoidA he

/-- Complete regular marked inverse-ray phase correspondence at every
true finite superattracting center and genuine noncritical divider. -/
theorem actual_hybrid_marked_preimage_phase_bijection_at_center {d n m q N:ℕ}
    (hd:2≤d) (hn:0<n) (hq:0<q) {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u v:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1) (huP:u^(d^(n*q))=u) (hv:‖v‖=1)
    (huRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (hCenter:IsCenter d c N) (hP:PeriodicPointOfPeriod d c b n)
    (hμ:cycleMultiplier d c b n≠0) :
    ∃ H:ℂ→ℂ,BijOn H (physicalMarkedLiftPhases L hd m b u) {p:ℂ|p^(d^m)=v} ∧
      ∀w∈physicalMarkedLiftPhases L hd m b u,
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w)) ∧
        ∀z∈littleFill L,((criticalIter d c)^[n])^[m] z=b→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H w)) (𝓝[>] 0) (𝓝 (J z)) := by
  apply actual_hybrid_marked_preimage_phase_bijection_of_avoids hd hn hq hc ha L h0
    hJ0 hJc hJi hVo hKV hVU hConj hImg hb hu huP hv huRay hvRay hvLim
  intro k _
  exact center_critical_orbit_avoids_regular_periodic hd hCenter hP hμ k

end GeneralMultibrot.ActualHybridRegularLift
