module

public import GeneralMultibrot.RepellingMovingInverse

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RepellingMovingInverse GeneralMultibrot.RepellingRayContinuation
open GeneralMultibrot.PeriodicParameterExclusion

namespace GeneralMultibrot.MovingPeriodicRayProfiles

set_option maxHeartbeats 1000000

/-- At a genuine repelling periodic dynamical landing, ray points of
geometrically decreasing heights extend continuously to a fixed parameter
neighborhood, including parameters where the ordinary ray is not yet
defined at that height. Their Green heights are exact everywhere. They
converge uniformly to the analytic continuation of the periodic landing,
and agree with the actual ray whenever above its true critical height. -/
theorem exists_moving_periodic_profiles {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c₀ z₀ u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hu : ‖u‖=1) (hphase : u^(d^n)=u)
    (hfix : orbitPoint d c₀ z₀ n=z₀) (hrep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀))
    {ε : ℝ} (hε : 0<ε) :
    ∃ V∈𝓝 c₀,∃ ψ : ℂ→ℂ,∃ A : ℕ→ℂ→ℂ,∃ T>0,
      IsOpen V ∧ ψ c₀=z₀ ∧ AnalyticAt ℂ ψ c₀ ∧
      (∀ c∈V,orbitPoint d c (ψ c) n=ψ c) ∧
      (∀ k,ContinuousOn (A k) V) ∧ TendstoUniformlyOn A ψ atTop V ∧
      (∀ k c,c∈V→‖A k c-z₀‖<ε) ∧
      (∀ k c,c∈V→greenPotential d c (A k c)=T/((d:ℝ)^n)^k) ∧
      (∀ k c,c∈V→greenPotential d c 0<T/((d:ℝ)^n)^k→
        A k c=rayPt χ c u (T/((d:ℝ)^n)^k)) := by
  obtain ⟨ψ,g,η,hη,r,hr,L,hL,hrε,hψ0,hψ,hψc,hψfix,hgc,hg,hI⟩ :=
    exists_repelling_moving_inverse hfix hrep (half_pos hε)
  obtain ⟨T,hT,hnear⟩ := periodic_ray_persistent_tail hd C hc₀ hu hn hphase hfix hrep hland
    (r/2) (half_pos hr)
  have hψlim : Tendsto ψ (𝓝 c₀) (𝓝 z₀) := hψ0 ▸ hψ.continuousAt.tendsto
  have hψnear : ∀ᶠ c in 𝓝 c₀,‖ψ c-z₀‖<r/2 := by
    simpa only [dist_eq_norm] using hψlim.eventually (ball_mem_nhds _ (half_pos hr))
  have hGc : Continuous (fun c : ℂ=>greenPotential d c 0) :=
    (continuous_greenPotential d hd).comp (by fun_prop : Continuous (fun c : ℂ=>(c,(0:ℂ))))
  have hGnear : ∀ᶠ c in 𝓝 c₀,greenPotential d c 0<T :=
    hGc.continuousAt.eventually (gt_mem_nhds (show greenPotential d c₀ 0<T by
      rw [greenPotential_zero_of_mem hd hc₀]; exact hT))
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.1
    (hnear.and (hψnear.and hGnear))
  let V := ball c₀ (min η ρ)
  have hV : V∈𝓝 c₀ := ball_mem_nhds _ (lt_min hη hρ)
  have hVη : V⊆ball c₀ η := ball_subset_ball (min_le_left _ _)
  have hVρ : V⊆ball c₀ ρ := ball_subset_ball (min_le_right _ _)
  have hψr : ∀ c∈V,‖ψ c-z₀‖<r/2 := fun c hc=>(hρB (hVρ hc)).2.1
  have hcrit : ∀ c∈V,greenPotential d c 0<T := fun c hc=>(hρB (hVρ hc)).2.2
  have htail : ∀ c∈V,∀ t∈Ioc (greenPotential d c 0) T,
      rayPt χ c u t∈closedBall (ψ c) r := by
    intro c hc t ht
    rw [mem_closedBall_iff_norm]
    have hh := (hρB (hVρ hc)).1 t ht
    have hi := hψr c hc
    have htri := norm_sub_le (rayPt χ c u t-z₀) (ψ c-z₀)
    rw [sub_sub_sub_cancel_right] at htri
    exact htri.trans (by linarith)
  let A : ℕ→ℂ→ℂ := fun k c=>(fun z : ℂ=>g (c,z))^[k] (rayPt χ c u T)
  let q : ℝ := (d:ℝ)^n
  have hq : 1<q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hq0 : 0<q := zero_lt_one.trans hq
  have htprev : ∀ k,T/q^(k+1)≤T/q^k := by
    intro k
    rw [pow_succ,← div_div]
    exact div_le_self (div_nonneg hT.le (pow_nonneg hq0.le _)) hq.le
  have htT : ∀ k,T/q^k≤T := by
    intro k
    exact div_le_self hT.le (one_le_pow₀ hq.le)
  have htstep : ∀ k,q*(T/q^(k+1))=T/q^k := by
    intro k
    rw [pow_succ]
    field_simp
  have hAstep : ∀ k c,A (k+1) c=g (c,A k c) := by simp [A,iterate_succ_apply']
  have hb : ∀ k c,c∈V→A k c∈closedBall (ψ c) r ∧ ‖A k c-ψ c‖≤r/L^k := by
    intro k
    induction k with
    | zero=>
      intro c hc
      have hi := htail c hc T ⟨hcrit c hc,le_rfl⟩
      change rayPt χ c u T∈closedBall (ψ c) r ∧ ‖rayPt χ c u T-ψ c‖≤r/L^0
      exact ⟨hi,by simpa using mem_closedBall_iff_norm.1 hi⟩
    | succ k ih=>
      intro c hc
      have hprev := ih c hc
      have hcontract := (hg c (hVη hc) _ hprev.1).2
      rw [← hAstep] at hcontract
      have hbound : ‖A (k+1) c-ψ c‖≤r/L^(k+1) := by
        rw [pow_succ,← div_div]
        exact hcontract.trans (div_le_div_of_nonneg_right hprev.2 (zero_lt_one.trans hL).le)
      exact ⟨mem_closedBall_iff_norm.2 (hbound.trans (div_le_self hr.le (one_le_pow₀ hL.le))),hbound⟩
  have hAc : ∀ k,ContinuousOn (A k) V := by
    intro k
    induction k with
    | zero=>
      change ContinuousOn (fun c=>χ (c,(Real.exp T:ℂ)*u)) V
      exact C.chi_cont.comp (by fun_prop : Continuous (fun c : ℂ=>(c,(Real.exp T:ℂ)*u))).continuousOn
        (fun c hc=>target_any hu (hcrit c hc))
    | succ k ih=>
      have h := hgc.comp (continuousOn_id.prodMk ih)
        (fun c hc=>show (c,A k c)∈{p : ℂ × ℂ | p.1∈ball c₀ η ∧ p.2∈closedBall (ψ p.1) r} from
          ⟨hVη hc,(hb k c hc).1⟩)
      have he : A (k+1)=fun c=>g (c,A k c) := funext (hAstep k)
      rw [he]
      exact h
  have hAG : ∀ k c,c∈V→greenPotential d c (A k c)=T/q^k := by
    intro k
    induction k with
    | zero=>intro c hc; simpa [A] using ray_green_any C hu (hcrit c hc)
    | succ k ih=>
      intro c hc
      have h := greenPotential_iterate d hd c (A (k+1) c) n
      rw [show (criticalIter d c)^[n] (A (k+1) c)=A k c from
        by rw [hAstep]; exact (hg c (hVη hc) _ (hb k c hc).1).1,ih c hc] at h
      change T/q^k=q*greenPotential d c (A (k+1) c) at h
      rw [← htstep k] at h
      exact mul_left_cancel₀ hq0.ne' h.symm
  have hmatch : ∀ k c,c∈V→greenPotential d c 0<T/q^k→A k c=rayPt χ c u (T/q^k) := by
    intro k
    induction k with
    | zero=>intro c hc ht; simp [A]
    | succ k ih=>
      intro c hc ht
      apply hI c (hVη hc) (hb (k+1) c hc).1 (htail c hc _ ⟨ht,htT _⟩)
      change orbitPoint d c (A (k+1) c) n=orbitPoint d c (rayPt χ c u (T/q^(k+1))) n
      rw [hAstep, (hg c (hVη hc) _ (hb k c hc).1).1,ih c hc (ht.trans_le (htprev k)),
        map_iterate_ray_any hd C hu ht n,hphase]
      change rayPt χ c u (T/q^k)=rayPt χ c u (q*(T/q^(k+1)))
      rw [htstep]
  have hlim : TendstoUniformlyOn A ψ atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro b hb0
    have ht0 : Tendsto (fun k : ℕ=>r/L^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hL)
    filter_upwards [ht0.eventually_lt_const hb0] with k hk c hc
    rw [dist_comm,dist_eq_norm]
    exact (hb k c hc).2.trans_lt hk
  refine ⟨V,hV,ψ,A,T,hT,isOpen_ball,hψ0,hψ,fun c hc=>hψfix c (hVη hc),
    hAc,hlim,fun k c hc=>?_,hAG,hmatch⟩
  have htri := norm_add_le (A k c-ψ c) (ψ c-z₀)
  rw [sub_add_sub_cancel] at htri
  have hp := div_le_self hr.le (one_le_pow₀ hL.le : 1≤L^k)
  have hh := (hb k c hc).2
  linarith [hψr c hc]

end GeneralMultibrot.MovingPeriodicRayProfiles
