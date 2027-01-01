module

public import GeneralMultibrot.RepellingRayStability

@[expose] public section

/-! A periodic parameter phase cannot accumulate at a parameter whose
same-phase dynamical ray lands at a repelling periodic point. This is
the actual persistence and first-exit argument, rather than a claim that
periodic parameter rays have already been shown to land. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.PeriodicParameterExclusion
open DynamicalBoettcherGlobal DynamicalRays RepellingRayStability

set_option maxHeartbeats 1200000

variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)

theorem target_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : greenPotential d c 0<t) :
    (c,(Real.exp t:ℂ)*u)∈dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖(Real.exp t:ℂ)*u‖
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos t).le,hu,mul_one,Real.exp_lt_exp]
  exact ht

include C

theorem ray_domain_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : greenPotential d c 0<t) :
    (c,rayPt χ c u t)∈dynamicalDomain d :=
  C.chi_maps (c,(Real.exp t:ℂ)*u) (target_any hu ht)

theorem ray_phi_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : greenPotential d c 0<t) :
    φ (c,rayPt χ c u t)=(Real.exp t:ℂ)*u :=
  C.phi_chi (c,(Real.exp t:ℂ)*u) (target_any hu ht)

theorem ray_green_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : greenPotential d c 0<t) :
    greenPotential d c (rayPt χ c u t)=t := by
  have h := C.phi_norm (c,rayPt χ c u t) (ray_domain_any C hu ht)
  rw [ray_phi_any C hu ht,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos t).le,
    hu,mul_one,Real.exp_eq_exp] at h
  exact h.symm

theorem continuousOn_ray_any {c u : ℂ} (hu : ‖u‖=1) :
    ContinuousOn (rayPt χ c u) (Ioi (greenPotential d c 0)) := by
  have h : Continuous (fun t : ℝ => (c,(Real.exp t:ℂ)*u)) := by fun_prop
  exact C.chi_cont.comp h.continuousOn (fun t ht=>target_any hu ht)

include hd in theorem map_ray_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ}
    (ht : greenPotential d c 0<t) :
    criticalIter d c (rayPt χ c u t) = rayPt χ c (u^d) ((d:ℝ)*t) := by
  let z := rayPt χ c u t
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hg := greenPotential_nonneg d hd c 0
  have ht0 : 0<t := hg.trans_lt ht
  have ht' : greenPotential d c 0 < (d:ℝ)*t := ht.trans (by nlinarith)
  have hz := ray_domain_any C hu ht
  have hz' : (c,criticalIter d c z)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c (criticalIter d c z)
    rw [greenPotential_step d hd,show greenPotential d c z=t from ray_green_any C hu ht]
    exact ht'
  have he := C.conjugacy (c,z) hz
  change φ (c,criticalIter d c z)=φ (c,z)^d at he
  rw [show φ (c,z)=(Real.exp t:ℂ)*u from ray_phi_any C hu ht,mul_pow,← ofReal_pow,← Real.exp_nat_mul] at he
  have hr := C.chi_phi (c,criticalIter d c z) hz'
  change χ (c,φ (c,criticalIter d c z))=criticalIter d c z at hr
  rw [he] at hr
  exact hr.symm

include hd in theorem map_iterate_ray_any {c u : ℂ} (hu : ‖u‖=1) {t : ℝ}
    (ht : greenPotential d c 0<t) (n : ℕ) :
    orbitPoint d c (rayPt χ c u t) n = rayPt χ c (u^(d^n)) ((d:ℝ)^n*t) := by
  have hdR : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have ht0 := (greenPotential_nonneg d hd c 0).trans_lt ht
  have htn : ∀ k,greenPotential d c 0<(d:ℝ)^k*t := fun k=>ht.trans_le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hdR) ht0.le)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitPoint_succ,ih,← show criticalIter d c (rayPt χ c (u^(d^n)) ((d:ℝ)^n*t)) =
      (rayPt χ c (u^(d^n)) ((d:ℝ)^n*t))^d+c from rfl,map_ray_any hd C (by simp [norm_pow,hu]) (htn n)]
    rw [pow_succ (d:ℕ),pow_mul,pow_succ (d:ℝ)]
    congr 1
    ring

/-- Actual parameter phase: c itself is at Green height d G_c(0) on the
same-phase dynamical ray. The finite-stage parameter Böttcher chart is
not being confused with φ at another iterate. -/
def phaseParameters (d : ℕ) (φ : ℂ × ℂ→ℂ) (u : ℂ) : Set ℂ :=
  {c | c∉multibrotSet d ∧ φ (c,c)=(Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u}

include hd C in theorem phase_parameter_on_ray {c u : ℂ}
    (_hu : ‖u‖=1) (hc : c∈phaseParameters d φ u) :
    c = rayPt χ c u ((d:ℝ)*greenPotential d c 0) := by
  have hzD : (c,c) ∈ dynamicalDomain d := ActualDynamicalBoettcher.diagonal_mem_dynamicalDomain hd hc.1
  have h := C.chi_phi (c,c) hzD
  rw [hc.2] at h
  exact h.symm

include hd

/-- Uniform trapping of the same-phase ray above critical height, under
a persistent repelling branch and a finite segment captured near it. -/
theorem trap_actual_periodic_ray {c u p : ℂ} (hu : ‖u‖=1)
    {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u)
    {T r L : ℝ} (hT : greenPotential d c 0<T) (hr : 0<r) (hL : 1<L)
    (hexp : ∀ z∈closedBall p r,L*‖z-p‖≤‖orbitPoint d c z n-p‖)
    (hsegment : ∀ t∈Icc T ((d:ℝ)^n*T),‖rayPt χ c u t-p‖<r) :
    ∀ t∈Ioc (greenPotential d c 0) T,‖rayPt χ c u t-p‖<r := by
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdq : 1<(d:ℝ)^n := one_lt_pow₀ hdR hn.ne'
  apply lower_ray_tail_trapped hdq (greenPotential_nonneg d hd c 0) hT hr
    (continuousOn_ray_any C hu) hsegment
  intro t ht he
  have h := hexp (rayPt χ c u t) (mem_closedBall_iff_norm.2 he.le)
  rw [map_iterate_ray_any hd C hu ht.1,hphase,he] at h
  nlinarith

/-- A periodic parameter phase cannot accumulate at c₀ if its actual
same-phase dynamical ray lands at a repelling point fixed by the period
iterate. The proof works for all degrees and uses actual moving charts. -/
theorem periodic_phase_cannot_accumulate_at_repelling_landing
    {c₀ z₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u)
    (hfix : orbitPoint d c₀ z₀ n=z₀) (hrep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀)) :
    c₀∉closure (phaseParameters d φ u) := by
  intro hcl
  have hne : cycleMultiplier d c₀ z₀ n≠1 := by
    intro he
    rw [he,norm_one] at hrep
    exact lt_irrefl _ hrep
  obtain ⟨ψ,hψ0,hψ,hperiod⟩ := exists_analytic_periodic_branch hfix hne
  obtain ⟨L,hL,η,hη,δ,hδ,hexp⟩ := uniform_repelling_expansion hrep hψ.continuousAt hψ0 hperiod
  have hgcont : Continuous (fun c : ℂ=>greenPotential d c 0) :=
    continuous_parameterPotential d hd
  have hg0 : greenPotential d c₀ 0=0 := greenPotential_zero_of_mem hd hc₀
  let A := phaseParameters d φ u
  have hfilter : (𝓝[A] c₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  let q : ℝ := (d:ℝ)^n
  have hq : 1<q := one_lt_pow₀ hdR hn.ne'
  have hconv : Tendsto (id : ℂ→ℂ) (𝓝[A] c₀) (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := min δ (ε/2)
    have hr : 0<r := lt_min hδ (half_pos hε)
    have hrδ : r≤δ := min_le_left _ _
    have hrε : r≤ε/2 := min_le_right _ _
    have hψlim : Tendsto ψ (𝓝 c₀) (𝓝 z₀) := hψ0 ▸ hψ.continuousAt.tendsto
    have hψnear : ∀ᶠ c in 𝓝 c₀,‖ψ c-z₀‖<ε/2 := by simpa only [dist_eq_norm] using hψlim.eventually (ball_mem_nhds _ (half_pos hε))
    have hnear0 : ∀ᶠ t in 𝓝[>] (0:ℝ),‖rayPt χ c₀ u t-z₀‖<r/2 :=
      by simpa only [dist_eq_norm] using hland.eventually (ball_mem_nhds _ (half_pos hr))
    obtain ⟨s,hs,hsin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hnear0
    let T := s/(q+1)
    have hT : 0<T := div_pos (show 0<s from hs) (by linarith)
    have hTs : q*T≤s := by
      dsimp [T]
      have hq1 : 0<q+1 := by linarith
      rw [← mul_div_assoc,div_le_iff₀ hq1]
      have hsp : 0<s := hs
      nlinarith
    have hseg0 : ∀ t∈Icc T (q*T),‖rayPt χ c₀ u t-ψ c₀‖<r := by
      intro t ht
      have h := hsin ⟨hT.trans_le ht.1,ht.2.trans hTs⟩
      rw [hψ0]
      exact h.trans (by linarith)
    have hseg : ∀ᶠ c in 𝓝 c₀,∀ t∈Icc T (q*T),‖rayPt χ c u t-ψ c‖<r := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have ht0 := hT.trans_le ht.1
      have hD : (c₀,(Real.exp t:ℂ)*u)∈dynamicalRound d := target_any hu (by rw [hg0]; exact ht0)
      have hDopen : IsOpen (dynamicalRound d) := by
        change IsOpen {p : ℂ × ℂ | Real.exp (greenPotential d p.1 0)<‖p.2‖}
        exact isOpen_lt (Real.continuous_exp.comp (hgcont.comp continuous_fst)) continuous_snd.norm
      have hinput : Continuous (fun p : ℂ × ℝ=>(p.1,(Real.exp p.2:ℂ)*u)) := by fun_prop
      have hχ : ContinuousAt χ (c₀,(Real.exp t:ℂ)*u) := C.chi_cont.continuousAt (hDopen.mem_nhds hD)
      have hchi : ContinuousAt (fun p : ℂ × ℝ=>rayPt χ p.1 u p.2) (c₀,t) := by
        change ContinuousAt (χ ∘ fun p : ℂ × ℝ => (p.1,(Real.exp p.2:ℂ)*u)) (c₀,t)
        exact ContinuousAt.comp_of_eq (f:=fun p : ℂ × ℝ => (p.1,(Real.exp p.2:ℂ)*u)) (x:=(c₀,t)) hχ hinput.continuousAt rfl
      have hψp : ContinuousAt (fun p : ℂ × ℝ=>ψ p.1) (c₀,t) := hψ.continuousAt.comp (continuous_fst.continuousAt (x:=(c₀,t)))
      have hnorm : ContinuousAt (fun p : ℂ × ℝ=>‖rayPt χ p.1 u p.2-ψ p.1‖) (c₀,t) := (hchi.sub hψp).norm
      have hv : (fun p : ℂ × ℝ=>‖rayPt χ p.1 u p.2-ψ p.1‖) (c₀,t)<r := hseg0 t ht
      exact hnorm.eventually (Iio_mem_nhds hv)
    have hG : ∀ᶠ c in 𝓝 c₀,(d:ℝ)*greenPotential d c 0<T := by
      have hC : Continuous (fun c : ℂ => (d:ℝ)*greenPotential d c 0) := continuous_const.mul hgcont
      have h := hC.continuousAt (x:=c₀)
      have hv : (d:ℝ)*greenPotential d c₀ 0<T := by simpa [hg0] using hT
      exact h.eventually (Iio_mem_nhds hv)
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ c in 𝓝 c₀,c∈ball c₀ η from ball_mem_nhds c₀ hη).filter_mono nhdsWithin_le_nhds,
      hseg.filter_mono nhdsWithin_le_nhds,hG.filter_mono nhdsWithin_le_nhds,
      hψnear.filter_mono nhdsWithin_le_nhds] with c hc hnear hse hG' hψ'
    have hgpos := greenPotential_pos_of_not_mem hd hc.1
    have hcrit : greenPotential d c 0 < (d:ℝ)*greenPotential d c 0 := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hdR hgpos
    have hT' : greenPotential d c 0<T := hcrit.trans hG'
    have htrap := trap_actual_periodic_ray hd C hu hn hphase hT' hr hL
      (fun z hz=>hexp c hnear z (mem_closedBall.2 ((mem_closedBall.1 hz).trans hrδ))) hse
    have hcc : ‖c-ψ c‖<r := by
      calc ‖c-ψ c‖ = ‖rayPt χ c u ((d:ℝ)*greenPotential d c 0)-ψ c‖ := congrArg (fun z=>‖z-ψ c‖) (phase_parameter_on_ray hd C hu hc)
           _ < r := htrap _ ⟨hcrit,hG'.le⟩
    change dist c z₀<ε
    rw [dist_eq_norm]
    calc
      ‖c-z₀‖ = ‖(c-ψ c)+(ψ c-z₀)‖ := by ring_nf
      _ ≤ ‖c-ψ c‖+‖ψ c-z₀‖ := norm_add_le _ _
      _ < ε := by linarith
  have hcz : c₀=z₀ := tendsto_nhds_unique (show Tendsto (id:ℂ→ℂ) (𝓝[A] c₀) (𝓝 c₀) from nhdsWithin_le_nhds) hconv
  rw [← hcz] at hfix hrep
  have hp : orbitPoint d c₀ c₀ (n-1)=0 := by
    have h := hfix
    rw [show n=n-1+1 by omega,orbitPoint_succ] at h
    have h0 : orbitPoint d c₀ c₀ (n-1)^d=0 := add_right_cancel (h.trans (zero_add c₀).symm)
    exact eq_zero_of_pow_eq_zero h0
  have hm0 := (cycleMultiplier_eq_zero_iff hd c₀ c₀ n).2 ⟨n-1,by omega,hp⟩
  rw [hm0,norm_zero] at hrep
  norm_num at hrep

end GeneralMultibrot.PeriodicParameterExclusion
