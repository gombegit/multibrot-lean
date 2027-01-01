/-
Joint endpoint extension of the genuine unbroken periodic ray on the
allowed simple-return parameter domain. The uniform landing-tail
bound follows from the actual repelling expansion and actual compact
positive-height arc continuity, including escaping parameters.
-/
module
public import GeneralMultibrot.PeriodicLandingMotionAllParameters

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualPeriodicLandingJointEndpoint
set_option maxHeartbeats 2200000

/-- Genuine uniform small positive-height tail near any parameter of
the full allowed simple-return domain. No restriction to M. -/
theorem actual_periodic_ray_uniform_joint_tail {d n:ℕ} (hd:2≤d)
    {φ χ : (ℂ × ℂ) → ℂ} (C:GlobalChart d φ χ) {u:ℂ} (hu:‖u‖=1) (hn:0<n) (hP:u^(d^n)=u)
    {Y:LandingDomain d φ u n→ℂ}
    (hY:∀ c : LandingDomain d φ u n,PeriodicPointOfPeriod d c (Y c) n ∧ 1<‖cycleMultiplier d c (Y c) n‖∧
      Tendsto (actualPeriodicRay d χ c u n) (𝓝[>] 0) (𝓝 (Y c)))
    (c₀:LandingDomain d φ u n) {ε:ℝ} (hε:0<ε):
    ∃T>0,∀ᶠ c : LandingDomain d φ u n in 𝓝 c₀,∀t∈Ioc 0 T,dist (actualPeriodicRay d χ c u n t) (Y c₀)<ε:=by
  let U:=LandingDomain d φ u n
  let z₀:=Y c₀
  have hfix:orbitPoint d c₀ z₀ n=z₀:=(hY c₀).1.2
  have hrep:1<‖cycleMultiplier d c₀ z₀ n‖:=(hY c₀).2.1
  have hL:= (hY c₀).2.2
  have hne:cycleMultiplier d c₀ z₀ n≠1:=by
    intro he
    rw [he,norm_one] at hrep
    exact (lt_irrefl 1) hrep
  obtain ⟨ψ,hψ0,hψ,hperiod⟩:=exists_analytic_periodic_branch hfix hne
  obtain ⟨M,hM,η,hη,δ,hδ,hexp⟩:=uniform_repelling_expansion hrep hψ.continuousAt hψ0 hperiod
  let r:=min δ (ε/3)
  have hr:0<r:=lt_min hδ (by positivity)
  have hrδ:r≤δ:=min_le_left _ _
  have hrε:r≤ε/3:=min_le_right _ _
  let q:ℝ:=(d:ℝ)^n
  have hq:1<q:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hclose:∀ᶠ t in 𝓝[>] (0:ℝ),‖actualPeriodicRay d χ c₀ u n t-z₀‖<r/4:=by
    simpa only [dist_eq_norm] using hL.eventually (ball_mem_nhds _ (by positivity : 0<r/4))
  obtain ⟨s,hs,hsin⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp hclose
  change 0<s at hs
  let T:=s/(q+1)
  have hT:0<T:=div_pos hs (by linarith)
  have hTs:q*T≤s:=by
    dsimp [T]
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0<q+1)]
    nlinarith
  have hseg0:∀t∈Icc T (q*T),‖actualPeriodicRay d χ c₀ u n t-z₀‖<r/2:=by
    intro t ht
    have h:=hsin ⟨hT.trans_le ht.1,ht.2.trans hTs⟩
    change ‖actualPeriodicRay d χ c₀ u n t-z₀‖<r/4 at h
    linarith
  have hU(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=hc.1
  have hseg:∀ᶠ c:U in 𝓝 c₀,∀t∈Icc T (q*T),‖actualPeriodicRay d χ c u n t-z₀‖<r/2:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont:=actualPeriodicRay_joint_continuousAt_subtype hd C hu hn hP hU (c₀:=c₀)
      (t₀:=t) (hT.trans_le ht.1)
    exact (hcont.sub (continuousAt_const (y:=z₀))).norm.eventually (Iio_mem_nhds (hseg0 t ht))
  have hψlim:Tendsto ψ (𝓝 (c₀:ℂ)) (𝓝 z₀):=by rw [←hψ0];exact hψ.continuousAt.tendsto
  have hψlimU:Tendsto (fun c:U=>ψ c) (𝓝 c₀) (𝓝 z₀):=hψlim.comp continuous_subtype_val.continuousAt.tendsto
  have hψnear:∀ᶠ c:U in 𝓝 c₀,‖ψ c-z₀‖<r/2:=by
    simpa only [dist_eq_norm] using hψlimU.eventually (ball_mem_nhds _ (half_pos hr))
  have hηnear:∀ᶠ c:U in 𝓝 c₀,(c:ℂ)∈ball (c₀:ℂ) η:=
    continuous_subtype_val.continuousAt.tendsto.eventually (ball_mem_nhds _ hη)
  refine ⟨T,hT,?_⟩
  filter_upwards [hseg,hψnear,hηnear] with c hseg' hψ' hc
  change ‖ψ c-z₀‖<r/2 at hψ'
  have hseg'':∀ t∈Icc T (q*T),‖actualPeriodicRay d χ c u n t-ψ c‖<r:=by
    intro t ht
    have h:=hseg' t ht
    have hn:=norm_sub_le (actualPeriodicRay d χ c u n t-z₀) (ψ c-z₀)
    rw [sub_sub_sub_cancel_right] at hn
    linarith
  have hC:ContinuousOn (actualPeriodicRay d χ c u n) (Ioi 0):=
    actualPeriodicRay_continuousOn hd C hu hn hP c.2.1
  have htrap:∀t∈Ioc 0 T,‖actualPeriodicRay d χ c u n t-ψ c‖<r:=by
    refine lower_ray_tail_trapped hq (by norm_num) hT hr hC hseg'' ?_
    intro t ht he
    have hh:=hexp c hc (actualPeriodicRay d χ c u n t) (mem_closedBall_iff_norm.2 (he.le.trans hrδ))
    rw [show orbitPoint d c (actualPeriodicRay d χ c u n t) n=actualPeriodicRay d χ c u n (q*t)
      from actualPeriodicRay_shift hd C hu hn hP c.2.1 ht.1,he] at hh
    nlinarith
  intro t ht
  have he:=htrap t ht
  have htr:=norm_add_le (actualPeriodicRay d χ c u n t-ψ c) (ψ c-z₀)
  rw [sub_add_sub_cancel] at htr
  rw [dist_eq_norm]
  change ‖actualPeriodicRay d χ c u n t-z₀‖<ε
  linarith

/-- The actual ray with its actual landing point adjoined is jointly
continuous all the way down to zero height on the full allowed
simple-return domain. The chosen extension is constant at negative
height, which is only used to state ordinary joint continuity. -/
theorem exists_actual_periodic_ray_joint_closed {d n:ℕ} (hd:2≤d)
    {φ χ : (ℂ × ℂ) → ℂ} (C:GlobalChart d φ χ) {u:ℂ} (hu:‖u‖=1) (hn:0<n) (hP:u^(d^n)=u):
    ∃ Y : LandingDomain d φ u n → ℂ, ∃ R : (LandingDomain d φ u n × ℝ) → ℂ,
      Continuous R ∧
      (∀c : LandingDomain d φ u n,PeriodicPointOfPeriod d c (Y c) n ∧ 1<‖cycleMultiplier d c (Y c) n‖∧
        Tendsto (actualPeriodicRay d χ c u n) (𝓝[>] 0) (𝓝 (Y c))) ∧
      (∀c,R (c,0)=Y c) ∧
      ∀c t,0<t→R (c,t)=actualPeriodicRay d χ c u n t:=by
  classical
  let U:=LandingDomain d φ u n
  obtain ⟨Y,hYc,hY⟩:=exists_continuous_periodic_landing_all_parameters hd C hu hn hP
  let R:U×ℝ→ℂ:=fun p=>if 0<p.2 then actualPeriodicRay d χ p.1 u n p.2 else Y p.1
  refine ⟨Y,R,?_,hY,fun c=>by simp [R],fun c t ht=>by simp [R,ht]⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨c,t⟩
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have h:= (hYc.comp continuous_fst).continuousAt (x:=(c,t))
    have he:(fun p:U×ℝ=>Y p.1)=ᶠ[𝓝 (c,t)] R:=by
      have hLt:∀ᶠ p:U×ℝ in 𝓝 (c,t),p.2<0:=
        continuous_snd.continuousAt.tendsto.eventually (Iio_mem_nhds ht)
      filter_upwards [hLt] with p hp
      change p.2<0 at hp
      simp [R,not_lt_of_ge hp.le]
    exact h.congr he
  · rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T,hT,hTail⟩:=actual_periodic_ray_uniform_joint_tail hd C hu hn hP hY c hε
    have hYnear:∀ᶠ a:U in 𝓝 c,dist (Y a) (Y c)<ε:=
      (Metric.tendsto_nhds.mp hYc.continuousAt.tendsto) ε hε
    have hTail' := continuous_fst.continuousAt (x:=(c,(0:ℝ))) |>.tendsto.eventually hTail
    have hYnear' := continuous_fst.continuousAt (x:=(c,(0:ℝ))) |>.tendsto.eventually hYnear
    have hTnear:∀ᶠ p:U×ℝ in 𝓝 (c,(0:ℝ)),p.2<T:=
      continuous_snd.continuousAt.tendsto.eventually (Iio_mem_nhds hT)
    filter_upwards [hTail',hYnear',hTnear] with p hp hp' hp''
    simp only [R,lt_self_iff_false,ite_false]
    by_cases ht:0<p.2
    · rw [if_pos ht]
      exact hp _ ⟨ht,hp''.le⟩
    · rw [if_neg ht]
      exact hp'
  · have hU(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=hc.1
    have h:=actualPeriodicRay_joint_continuousAt_subtype hd C hu hn hP hU (c₀:=c) ht
    have he:(fun p:U×ℝ=>actualPeriodicRay d χ p.1 u n p.2)=ᶠ[𝓝 (c,t)] R:=by
      have hGt:∀ᶠ p:U×ℝ in 𝓝 (c,t),0<p.2:=
        continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds ht)
      filter_upwards [hGt] with p hp
      change 0<p.2 at hp
      simp [R,hp]
    exact h.congr he

end GeneralMultibrot.ActualPeriodicLandingJointEndpoint
