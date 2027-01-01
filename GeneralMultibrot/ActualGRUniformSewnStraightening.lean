/- Genuine bounded-dilatation hybrid straightening on an actual
normalized moving source, with an explicit model Green<1 collar
inside that source. The exterior map is sewn to an exact power. -/
module
public import GeneralMultibrot.ActualUniformGRDiskExtension
public import GeneralMultibrot.ActualGRExteriorGreenCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.ActualUniformGRDiskExtension GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.ActualGRExteriorGreenCollar
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualPolynomialLikeExtension
namespace GeneralMultibrot.ActualGRUniformSewnStraightening
set_option maxHeartbeats 1800000

/-- The auxiliary inner tube radius can be chosen small enough for
uniform collar height one; it is not the dynamical critical radius. -/
theorem actual_choose_tube_radius {d:ℕ}(hd:2≤d){s ρ:ℝ}
    (hs:s∈Ioo (0:ℝ) 1)(hρ:0<ρ)(hρs:ρ<s^d) {η:ℝ}(hη:0<η):
    ∃ a∈Ioo (0:ℝ) ρ,
      (1<(s/a)^d*ρ^(d-1)) ∧
      (d:ℝ)*η≤Real.log (s^d)+ Real.log ((s/a)^d)/((d:ℝ)-1):=by
  have hρ1:ρ<1:=hρs.trans (pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0))
  have hdR:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
  let a:=min (s*ρ/2) (s^d*Real.exp (-η*((d:ℝ)-1)))
  have ha:0<a:=lt_min (div_pos (mul_pos hs.1 hρ) (by norm_num)) (mul_pos (pow_pos hs.1 _) (Real.exp_pos _))
  have ha1:a≤s*ρ/2:=min_le_left _ _
  have ha2:a≤s^d*Real.exp (-η*((d:ℝ)-1)):=min_le_right _ _
  have haρ:a<ρ:=ha1.trans_lt (by
    have h:=mul_lt_mul_of_pos_right hs.2 hρ
    nlinarith)
  have hA:2/ρ≤s/a:=by
    apply (le_div_iff₀ ha).2
    have h: (2/ρ)*a ≤ (2/ρ)*(s*ρ/2) := mul_le_mul_of_nonneg_left ha1 (div_nonneg (by norm_num) hρ.le)
    have he:(2/ρ)*(s*ρ/2)=s:=by field_simp
    exact h.trans (le_of_eq he)
  have hB:1< (2/ρ)^d*ρ^(d-1):=by
    have hh:1< (2:ℝ)^d:=one_lt_pow₀ (by norm_num) (by omega:d≠0)
    rw [div_pow,show ρ^d=ρ^(d-1)*ρ from by rw [←pow_succ,show d-1+1=d by omega]]
    rw [div_mul_eq_mul_div,mul_comm ((2:ℝ)^d),mul_div_mul_left _ _ (pow_pos hρ _).ne']
    exact (lt_div_iff₀ hρ).2 (by nlinarith)
  have hLog:=Real.log_le_log ha ha2
  rw [Real.log_mul (pow_pos hs.1 _).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at hLog
  have hRatio:0<s/a:=div_pos hs.1 ha
  refine ⟨a,⟨ha,haρ⟩,hB.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (by norm_num) hρ.le) hA _) (by positivity)),?_⟩
  rw [Real.log_pow,Real.log_pow,Real.log_div hs.1.ne' ha.ne']
  have hD:0<(d:ℝ)-1:=sub_pos.2 hdR
  have hLog' : Real.log a≤(d:ℝ)*Real.log s-η*((d:ℝ)-1):=by linarith
  have hDiv : (d:ℝ)*η-(d:ℝ)*Real.log s≤(d:ℝ)*(Real.log s-Real.log a)/((d:ℝ)-1):=by
    apply (le_div_iff₀ hD).2
    nlinarith [mul_le_mul_of_nonneg_left hLog' (show 0≤(d:ℝ) by positivity)]
  linarith

/-- Fixing one genuine reference embedding supplies one distortion
bound for all sufficiently close true moving embeddings and gives
an exact global normalized unicritical model. -/
theorem actual_uniform_sewn_straightening {d:ℕ}(hd:2≤d)
    {m₀:ℂ→ℂ}{s r ρ η:ℝ}(hηO:0<η)(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hρ:0<ρ)(hρs:ρ<s^d)
    (hm₀:DifferentiableOn ℂ m₀ (ball (0:ℂ) r))
    (hi₀:InjOn m₀ (ball (0:ℂ) r))
    (hmap₀:MapsTo m₀ (ball (0:ℂ) r) (ball 0 ρ)):
    ∃ r₁∈Ioo (1:ℝ) r,∃ ε>0,∃ Δ≥1,
      ∀ (m:ℂ→ℂ), DifferentiableOn ℂ m (ball 0 r) → InjOn m (ball 0 r) →
      MapsTo m (ball 0 r) (ball 0 ρ) →
      (∀ w∈closedBall (0:ℂ) r₁,‖m w-m₀ w‖≤ε ∧ ‖deriv m w-deriv m₀ w‖≤ε) →
      ∀ ω:ℂ,‖ω‖=1 →
      ∃ H E S:ℂ≃ₜℂ,∃ bE:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
        NoWanderingDomains.IsQCAnalytic E bE ∧ bE.K≤Δ ∧ α≠0 ∧
        (∀z:ℂ,S z=α*(E z-E (m 0))) ∧ S (m 0)=0 ∧
        (∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d) ∧
        (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) ∧
        (∀z:ℂ,(∀j:ℕ,(qcPower d H)^[j] z∈m '' ball 0 1)→bE.μ z=0) ∧
        {w|greenPotential d c w<η}⊆S '' (m '' ball 0 1):=by
  obtain ⟨a,ha,hL,hη⟩:=actual_choose_tube_radius hd hs hρ hρs hηO
  obtain ⟨r₁,hr₁,ε,hε,Δ,hΔ,hT⟩:=actual_local_uniform_analytic_disk_tubing hr ha.1 ha.2 hm₀ hi₀ hmap₀
  refine ⟨r₁,hr₁,ε,hε,Δ,hΔ,?_⟩
  intro m hm hi hmap hClose ω hω
  obtain ⟨Ω,bΩ,hΩ,hbΩ,hΩL,hΩO⟩:=hT m hm hClose
  obtain ⟨H,bH,hH,hHK,hH0,hQin,hQout,hExit,hQhol⟩:=
    actual_polynomialLike_global_extension_with_controlled_tubing hd hr ha.1 ha.2 hs.1 hρs hω hm hi hmap hΩ hΩL hΩO
  let A:Set ℂ:=m '' ball 0 1
  let lam:ℂ:=ω*((s/a:ℝ):ℂ)^d
  have hlamN:‖lam‖=(s/a)^d:=by
    rw [show lam=ω*((s/a:ℝ):ℂ)^d from rfl,norm_mul,hω,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hs.1.le ha.1.le)]
  have hlam:lam≠0:=norm_ne_zero_iff.1 (by rw [hlamN];exact (pow_pos (div_pos hs.1 ha.1) _).ne')
  have hA:IsOpen A:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hm.mono (ball_subset_ball hr.le)) (hi.mono (ball_subset_ball hr.le))
  have hAin:A⊆ball (0:ℂ) ρ:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hmap (ball_subset_ball hr.le hz)
  have hExit':∀z∉A,ρ<‖qcPower d H z‖:=fun z hz=>hρs.trans_le (hExit z hz)
  obtain ⟨E,S,b,c,α,hE,hK,hStay,hO,hS,hα,hS0,hConj,hEN,hαPow⟩:=
    actual_principal_straightening_bounded_normalized hd hH hA.measurableSet hlam hAin hExit' hQhol hQout
  have hS' : ∀z:ℂ,S z=α*(E z-E (m 0)):=by simpa only [hH0] using hS
  have hRatio:=actual_straightened_slope hEN hS'
  have hCollar := actual_sewn_source_green_collar (lam:=lam) (Q:=qcPower d H) (S:=S) hd hρ hρs
    (by rwa [hlamN]) hηO (by rwa [hlamN]) hQout hExit hConj S.surjective hRatio hα
  exact ⟨H,E,S,b,c,α,hE,hK.trans (hHK.trans hbΩ),hα,hS',by simpa only [hH0] using hS0,
    hQin,hConj,hStay,hCollar⟩
end GeneralMultibrot.ActualGRUniformSewnStraightening
