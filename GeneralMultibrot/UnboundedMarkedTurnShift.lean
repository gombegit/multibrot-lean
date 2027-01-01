/-
Private GeneralMultibrot research development.
Exact local satellite marking: a primitive power turn of an actual analytic
ramified child graph is a fixed iterate of the same actual child cycle.
-/
module
public import GeneralMultibrot.UnboundedDirectedParabolicLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMarkedTurnShift
open UnboundedSatelliteDescent
set_option maxHeartbeats 1500000

private theorem mul_turn_tendsto {ω : ℂ} (hω : ω≠0) :
    Tendsto (fun s : ℂ=>ω*s) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,?_⟩
  · simpa only [mul_zero] using ((show ContinuousAt (fun s : ℂ=>ω*s) 0 by fun_prop).tendsto.mono_left (show 𝓝[≠] (0:ℂ)≤𝓝 0 from nhdsWithin_le_nhds))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero hω hs

private theorem frequently_positive_real_small_power {k : ℕ} (hk : 0<k) :
    ∃ᶠ s : ℂ in 𝓝[≠] (0:ℂ),∃ t : ℝ,0<t ∧ s=(t:ℂ) ∧ (k:ℝ)*t^k<1 := by
  by_contra hn
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (Filter.not_frequently.1 hn))
  have hc : Continuous (fun t : ℝ=>(k:ℝ)*t^k) := continuous_const.mul (continuous_id.pow _)
  have hs := (hc.continuousAt (x:=(0:ℝ))).eventually_lt
    (show ContinuousAt (fun _ : ℝ=>(1:ℝ)) 0 from continuousAt_const)
    (show (k:ℝ)*(0:ℝ)^k<1 by rw [zero_pow hk.ne',mul_zero];norm_num)
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hs
  let t := min r δ/2
  have ht : 0<t := by unfold t;positivity
  have htr : t<r := by have hh := min_le_left r δ;unfold t;linarith
  have htδ : t<δ := by have hh := min_le_right r δ;unfold t;linarith
  have hnorm : ‖(t:ℂ)‖=t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have ht0 : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  exact H (t:ℂ) (mem_ball_zero_iff.2 (show ‖(t:ℂ)‖<r from by rw [hnorm];exact htr)) ht0
    ⟨t,ht,rfl,Hδ t (mem_ball_zero_iff.2 (by simpa [Real.norm_eq_abs,abs_of_pos ht] using htδ))⟩

/-- True analytic child graph, fixed cyclic shift and exact order of a
primitive power turn. The single phase shift is obtained by analytic
identity from actual attraction and unicritical orbit uniqueness;
there is no assumption of a permutation of independently chosen labels. -/
theorem local_power_turn_cycle_shift {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    {C Z : ℂ→ℂ} (hC : AnalyticAt ℂ C 0) (hZ : AnalyticAt ℂ Z 0)
    (hC0 : C 0=c₀) (hZ0 : Z 0=z₀)
    (hExact : ∀ᶠ s in 𝓝[≠] (0:ℂ),ExactPeriodicPoint d (C s) (Z s) (p*k))
    (hFiber : ∃ r : ℝ,0<r ∧ ∀ x y : ℂ,‖x‖<r →‖y‖<r→x^k=y^k→
      C x=C y ∧ (x≠y→Z x≠Z y))
    (hRatio : Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*k)-1)/s^k)
      (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ)))) :
    ∃ h : ℕ,h<p*k ∧ p∣h ∧ p*k∣k*h ∧
      (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
      (∀ᶠ s in 𝓝 (0:ℂ),orbitPoint d (C s) (Z s) h=Z (ω*s)) := by
  have hk0 : 0<k := by omega
  have hn : 0<p*k := Nat.mul_pos hz.1 hk0
  have hω0 : ω≠0 := hω.ne_zero hk0.ne'
  have hωN : ‖ω‖=1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hk0.ne'
  let l := 𝓝[≠] (0:ℂ)
  obtain ⟨r,hr,HF⟩ := hFiber
  have hsmall : ∀ᶠ s in 𝓝 (0:ℂ),‖s‖<r :=
    (show ∀ᶠ s in 𝓝 (0:ℂ),s∈ball (0:ℂ) r from ball_mem_nhds _ hr).mono (fun _ h=>mem_ball_zero_iff.1 h)
  have hTurn : ∀ j : ℕ,Tendsto (fun s : ℂ=>ω^j*s) l l :=
    fun j=>mul_turn_tendsto (pow_ne_zero j hω0)
  have hF' : ∀ j : ℕ,∀ᶠ s in 𝓝 (0:ℂ),
      C (ω^j*s)=C s ∧ (ω^j*s≠s→Z (ω^j*s)≠Z s) := by
    intro j
    filter_upwards [hsmall] with s hs
    have hnorm : ‖ω^j*s‖=‖s‖ := by rw [norm_mul,norm_pow,hωN,one_pow,one_mul]
    have hpow : (ω^j*s)^k=s^k := by rw [mul_pow,← pow_mul,mul_comm j k,pow_mul,hω.pow_eq_one,one_pow,one_mul]
    exact HF _ _ (hnorm ▸ hs) hs hpow
  have hF1 : ∀ᶠ s in l,C (ω*s)=C s := ((hF' 1).mono (fun _ h=>by simpa only [pow_one] using h.1)).filter_mono nhdsWithin_le_nhds
  have hTw : Tendsto (fun s : ℂ=>ω*s) l l := mul_turn_tendsto hω0
  have hError : ∀ᶠ s in l,‖(cycleMultiplier d (C s) (Z s) (p*k)-1)/s^k+(k:ℂ)‖<(k:ℝ)/2 := by
    filter_upwards [Metric.tendsto_nhds.1 hRatio ((k:ℝ)/2) (by positivity)] with s hs
    rwa [dist_eq_norm,sub_neg_eq_add] at hs
  have hfreq : ∃ᶠ s in l,∃ i : Fin (p*k),orbitPoint d (C s) (Z s) (i:ℕ)=Z (ω*s) := by
    apply ((frequently_positive_real_small_power hk0).and_eventually
      (hExact.and ((hTw.eventually hExact).and (hF1.and (hError.and (hTw.eventually hError)))))).mono
    intro s hs
    obtain ⟨⟨t,ht,hst,htsm⟩,he,hew,hCeq,hm,hmw⟩ := hs
    have hpow : s^k=((t^k:ℝ):ℂ) := by rw [hst,Complex.ofReal_pow]
    have hwPow : (ω*s)^k=((t^k:ℝ):ℂ) := by rw [mul_pow,hω.pow_eq_one,one_mul,hpow]
    have ha := attracting_of_positive_power hk0 hpow (pow_pos ht _) htsm hm
    have haw := attracting_of_positive_power hk0 hwPow (pow_pos ht _) htsm hmw
    rw [hCeq] at hew haw
    obtain ⟨i,hi⟩ := attracting_cycles_same_orbit hd he.periodic hew.periodic ha haw
    refine ⟨⟨i%(p*k),Nat.mod_lt _ hn⟩,?_⟩
    exact ((show IsPeriodicPt (criticalIter d (C s)) (p*k) (Z s) from he.periodic.2).iterate_mod_apply i).trans hi
  obtain ⟨i,hi⟩ := Filter.frequently_exists.1 hfreq
  let X := fun s=>orbitPoint d (C s) (Z s) (i:ℕ)
  let Y := fun s=>Z (ω*s)
  have hX : AnalyticAt ℂ X 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>orbitPoint d v.1 v.2 (i:ℕ)) (analyticAt_orbitPoint_joint d i (C 0,Z 0)) (hC.prod hZ) rfl
  have hY : AnalyticAt ℂ Y 0 := hZ.comp_of_eq (analyticAt_const.fun_mul analyticAt_id) (by simp)
  obtain ⟨rX,hrX,HX⟩ := Metric.eventually_nhds_iff_ball.1 hX.eventually_analyticAt
  obtain ⟨rY,hrY,HY⟩ := Metric.eventually_nhds_iff_ball.1 hY.eventually_analyticAt
  let R := min rX rY
  have hR : 0<R := lt_min hrX hrY
  have hXb : AnalyticOnNhd ℂ X (ball 0 R) :=
    fun s hs=>HX s (ball_subset_ball (min_le_left _ _) hs)
  have hYb : AnalyticOnNhd ℂ Y (ball 0 R) :=
    fun s hs=>HY s (ball_subset_ball (min_le_right _ _) hs)
  have hEq := hXb.eqOn_of_preconnected_of_frequently_eq hYb isPreconnected_ball (mem_ball_self hR) hi
  have hlocal : ∀ᶠ s in 𝓝 (0:ℂ),orbitPoint d (C s) (Z s) (i:ℕ)=Z (ω*s) :=
    (show ∀ᶠ s in 𝓝 (0:ℂ),s∈ball (0:ℂ) R from ball_mem_nhds _ hR).mono hEq
  have hiOld : p∣(i:ℕ) := by
    have hh : orbitPoint d c₀ z₀ (i:ℕ)=z₀ := by
      have he := hEq (mem_ball_self hR)
      change orbitPoint d (C 0) (Z 0) (i:ℕ)=Z (ω*0) at he
      rwa [mul_zero,hC0,hZ0] at he
    have hh' := (show IsPeriodicPt (criticalIter d c₀) (i:ℕ) z₀ from hh).minimalPeriod_dvd
    rwa [hz.2] at hh'
  have hIter : ∀ j : ℕ,∀ᶠ s in l,
      orbitPoint d (C s) (Z s) (j*(i:ℕ))=Z (ω^j*s) := by
    intro j
    induction j with
    | zero=>exact Eventually.of_forall (fun s=>by simp)
    | succ j ih=>
      filter_upwards [ih,(hTurn j).eventually (hlocal.filter_mono nhdsWithin_le_nhds),
        (hF' j).filter_mono nhdsWithin_le_nhds] with s hs he hf
      rw [Nat.succ_mul,add_comm,orbitPoint_add,hs,← hf.1,he,pow_succ,mul_assoc]
      congr 1
      ring
  have horder : p*k∣k*(i:ℕ) := by
    obtain ⟨s,he,hi'⟩ := (hExact.and (hIter k)).exists
    rw [hω.pow_eq_one,one_mul] at hi'
    have hh := (show IsPeriodicPt (criticalIter d (C s)) (k*(i:ℕ)) (Z s) from hi').minimalPeriod_dvd
    rwa [he.2] at hh
  have hmin : ∀ j : ℕ,0<j→j<k→¬p*k∣j*(i:ℕ) := by
    intro j hj hjk hdiv
    have hωj : ω^j≠1 := fun he=> (not_le_of_gt hjk) (Nat.le_of_dvd hj (hω.dvd_of_pow_eq_one j he))
    obtain ⟨s,he,hi',hf,hs⟩ := (hExact.and ((hIter j).and
      (((hF' j).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    have hne : ω^j*s≠s := by intro he;exact hωj (mul_right_cancel₀ hs (by simpa only [one_mul] using he))
    have hper : orbitPoint d (C s) (Z s) (j*(i:ℕ))=Z s := by
      apply Function.isPeriodicPt_iff_minimalPeriod_dvd.2
      rwa [he.2]
    exact hf.2 hne (hi'.symm.trans hper)
  exact ⟨i,i.isLt,hiOld,horder,hmin,hlocal⟩

end GeneralMultibrot.UnboundedMarkedTurnShift
