module

public import GeneralMultibrot.MovingPeriodicRayProfiles

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RepellingRayContinuation GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.MovingOrbitInverse GeneralMultibrot.MovingPeriodicRayProfiles

namespace GeneralMultibrot.MovingPreperiodicRayProfiles

set_option maxHeartbeats 1200000

/-- A noncritical actual preperiodic landing over a repelling cycle
has continuous moving ray profiles on a fixed parameter neighborhood,
with exact heights and uniform convergence to the analytic preperiodic
point continuation. As for the periodic profiles, they equal the true
dynamic ray whenever the prescribed height is above the critical height. -/
theorem exists_moving_preperiodic_profiles {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c₀ z₀ w₀ u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hu : ‖u‖=1) (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hw : orbitPoint d c₀ z₀ m=w₀) (hm : cycleMultiplier d c₀ z₀ m≠0)
    (hfix : orbitPoint d c₀ w₀ n=w₀) (hrep : 1<‖cycleMultiplier d c₀ w₀ n‖)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀))
    (hwland : Tendsto (rayPt χ c₀ (u^(d^m))) (𝓝[>] 0) (𝓝 w₀)) :
    ∃ V∈𝓝 c₀,∃ ψ : ℂ→ℂ,∃ A : ℕ→ℂ→ℂ,∃ T>0,
      IsOpen V ∧ ψ c₀=z₀ ∧ AnalyticAt ℂ ψ c₀ ∧
      (∀ c∈V,orbitPoint d c (orbitPoint d c (ψ c) m) n=orbitPoint d c (ψ c) m) ∧
      (∀ k,ContinuousOn (A k) V) ∧ TendstoUniformlyOn A ψ atTop V ∧
      (∀ k c,c∈V→ greenPotential d c (A k c)=T/((d:ℝ)^n)^k) ∧
      (∀ k c,c∈V→ greenPotential d c 0<T/((d:ℝ)^n)^k→
        A k c=rayPt χ c u (T/((d:ℝ)^n)^k)) := by
  obtain ⟨g,hg0,hg,hgEq⟩ := exists_analytic_moving_inverse hm
  rw [hw] at hg0 hg hgEq
  obtain ⟨η,hη,r,hr,hI⟩ := moving_orbit_locally_injective hm
  have hgnear : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀,w₀),g p∈ball z₀ (r/2) := by
    have ht := hg.continuousAt.tendsto
    rw [hg0] at ht
    exact ht.eventually (ball_mem_nhds _ (half_pos hr))
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.1
    (hg.eventually_analyticAt.and (hgEq.and hgnear))
  have hgc : ContinuousOn g (ball (c₀,w₀) ρ) :=
    (show DifferentiableOn ℂ g (ball (c₀,w₀) ρ) from
      fun p hp=>(hρB hp).1.differentiableAt.differentiableWithinAt).continuousOn
  let K := closedBall (c₀,w₀) (ρ/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKsub : K⊆ball (c₀,w₀) ρ := closedBall_subset_ball (by linarith)
  have hgunif := hK.uniformContinuousOn_of_continuous (hgc.mono hKsub)
  have hVnorm : ‖u^(d^m)‖=1 := by rw [norm_pow,hu,one_pow]
  obtain ⟨V₀,hV₀,ψ₀,A₀,T₀,hT₀,hV₀open,hψ₀0,hψ₀,hψ₀fix,hA₀c,hA₀lim,hA₀near,hA₀G,hA₀match⟩ :=
    exists_moving_periodic_profiles hd hn C hc₀ hVnorm hphase hfix hrep hwland (show 0<ρ/4 by positivity)
  have hψnear : ∀ᶠ c in 𝓝 c₀,ψ₀ c∈ball w₀ (ρ/4) := by
    have ht := hψ₀.continuousAt.tendsto
    rw [hψ₀0] at ht
    exact ht.eventually (ball_mem_nhds _ (by positivity))
  have htperiodic := periodic_ray_persistent_tail hd C hc₀ hVnorm hn hphase hfix hrep hwland
  obtain ⟨S,hS,hnear⟩ := noncritical_pullback_persistent_tail hd C hc₀ hu hw hm hland htperiodic
    (r/2) (half_pos hr)
  let q : ℝ := (d:ℝ)^n
  let D : ℝ := (d:ℝ)^m
  have hq : 1<q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hq0 : 0<q := zero_lt_one.trans hq
  have hD : 0<D := by dsimp [D]; positivity
  have hlimT : Tendsto (fun k : ℕ=>T₀/q^k/D) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>T₀) atTop (𝓝 T₀)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt hq)).div_const D
  obtain ⟨j,hj⟩ := (hlimT.eventually_le_const hS).exists
  let T := T₀/q^j/D
  have hT : 0<T := by dsimp [T]; positivity
  have hTS : T≤S := hj
  obtain ⟨σ,hσ,hσB⟩ := Metric.mem_nhds_iff.1 (hψnear.and hnear)
  let V := V₀∩ball c₀ (min η (min (ρ/4) σ))
  have hV : V∈𝓝 c₀ := inter_mem hV₀ (ball_mem_nhds _ (lt_min hη (lt_min (by positivity) hσ)))
  have hVopen : IsOpen V := hV₀open.inter isOpen_ball
  have hVη : V⊆ball c₀ η := inter_subset_right.trans (ball_subset_ball (min_le_left _ _))
  have hVρ : V⊆ball c₀ (ρ/4) :=
    inter_subset_right.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hVσ : V⊆ball c₀ σ :=
    inter_subset_right.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  let ψ : ℂ→ℂ := fun c=>g (c,ψ₀ c)
  let A : ℕ→ℂ→ℂ := fun k c=>g (c,A₀ (j+k) c)
  have hpairA : ∀ k c,c∈V→(c,A₀ (j+k) c)∈K := by
    intro k c hc
    change (c,A₀ (j+k) c)∈closedBall (c₀,w₀) (ρ/2)
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    refine ⟨(mem_ball.1 (hVρ hc)).le.trans (by linarith),?_⟩
    rw [dist_eq_norm]
    exact (hA₀near (j+k) c hc.1).le.trans (by linarith)
  have hpairψ : ∀ c∈V,(c,ψ₀ c)∈K := by
    intro c hc
    change (c,ψ₀ c)∈closedBall (c₀,w₀) (ρ/2)
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨(mem_ball.1 (hVρ hc)).le.trans (by linarith),
      (mem_ball.1 (hσB (hVσ hc)).1).le.trans (by linarith)⟩
  have hψ0 : ψ c₀=z₀ := by dsimp [ψ]; rw [hψ₀0,hg0]
  have hψ : AnalyticAt ℂ ψ c₀ := by
    have hpair : AnalyticAt ℂ (fun c=>(c,ψ₀ c)) c₀ := analyticAt_id.prod hψ₀
    have h := AnalyticAt.comp (f:=fun c=>(c,ψ₀ c))
      (show AnalyticAt ℂ g (c₀,ψ₀ c₀) by rwa [hψ₀0]) hpair
    exact h
  have hψret : ∀ c∈V,orbitPoint d c (ψ c) m=ψ₀ c :=
    fun c hc=>(hρB (hKsub (hpairψ c hc))).2.1
  have hAret : ∀ k c,c∈V→ orbitPoint d c (A k c) m=A₀ (j+k) c :=
    fun k c hc=>(hρB (hKsub (hpairA k c hc))).2.1
  have hAc : ∀ k,ContinuousOn (A k) V := by
    intro k
    exact hgc.comp (continuousOn_id.prodMk ((hA₀c (j+k)).mono inter_subset_left))
      (fun c hc=>hKsub (hpairA k c hc))
  have hAlim : TendstoUniformlyOn A ψ atTop V := by
    rw [Metric.tendstoUniformlyOn_iff] at hA₀lim ⊢
    intro b hb
    obtain ⟨δ,hδ,hδunif⟩ := Metric.uniformContinuousOn_iff.1 hgunif b hb
    have hshift : Tendsto (fun k : ℕ=>j+k) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ=>Nat.le_add_left k j) tendsto_id
    filter_upwards [hshift.eventually (hA₀lim δ hδ)] with k hk c hc
    apply hδunif (c,ψ₀ c) (hpairψ c hc) (c,A₀ (j+k) c) (hpairA k c hc)
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hδ,hk c hc.1⟩
  have hheight : ∀ k,D*(T/q^k)=T₀/q^(j+k) := by
    intro k
    dsimp [T]
    rw [pow_add]
    field_simp
  have hG : ∀ k c,c∈V→ greenPotential d c (A k c)=T/q^k := by
    intro k c hc
    have h := greenPotential_iterate d hd c (A k c) m
    rw [show (criticalIter d c)^[m] (A k c)=A₀ (j+k) c from hAret k c hc,hA₀G _ _ hc.1] at h
    change T₀/q^(j+k)=D*greenPotential d c (A k c) at h
    rw [← hheight k] at h
    exact mul_left_cancel₀ hD.ne' h.symm
  have hmatch : ∀ k c,c∈V→ greenPotential d c 0<T/q^k→
      A k c=rayPt χ c u (T/q^k) := by
    intro k c hc ht
    have hAnear : A k c∈closedBall z₀ r :=
      ball_subset_closedBall (ball_subset_ball (by linarith : r/2≤r)
        (hρB (hKsub (hpairA k c hc))).2.2)
    have htS : T/q^k≤S := (div_le_self hT.le (one_le_pow₀ hq.le)).trans hTS
    have hRnear : rayPt χ c u (T/q^k)∈closedBall z₀ r :=
      mem_closedBall_iff_norm.2 (((hσB (hVσ hc)).2 _ ⟨ht,htS⟩).le.trans (by linarith))
    have hheight' : greenPotential d c 0<T₀/q^(j+k) := by
      rw [← hheight k]
      have h1 : 1≤D := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      exact ht.trans_le (le_mul_of_one_le_left (div_nonneg hT.le (pow_nonneg hq0.le _)) h1)
    apply hI c (hVη hc) hAnear hRnear
    change orbitPoint d c (A k c) m=orbitPoint d c (rayPt χ c u (T/q^k)) m
    rw [hAret k c hc,hA₀match _ _ hc.1 hheight',map_iterate_ray_any hd C hu ht m]
    change rayPt χ c (u^(d^m)) (T₀/q^(j+k))=rayPt χ c (u^(d^m)) (D*(T/q^k))
    rw [hheight]
  exact ⟨V,hV,ψ,A,T,hT,hVopen,hψ0,hψ,fun c hc=>by rw [hψret c hc]; exact hψ₀fix c hc.1,
    hAc,hAlim,hG,hmatch⟩

end GeneralMultibrot.MovingPreperiodicRayProfiles
