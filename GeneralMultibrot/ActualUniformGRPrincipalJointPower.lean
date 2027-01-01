/- Quantitative first-exit and principal straightening for the physical
GR tubing. This refines the previously verified ExactExitInvariant,
PolynomialLikeExtension, and PrincipalStraightening proofs by retaining
the actual essential coefficient norm at every step. -/
module
public import GeneralMultibrot.ActualUniformGRPrincipal
public import GeneralMultibrot.ActualUniformGRDiskTubingJoint
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.ActualPrincipalStraightening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.FirstExitBeltrami
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualPrincipalStraightening
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
open GeneralMultibrot.EntireUnicriticalShape GeneralMultibrot.ActualPolynomialLikeExtension
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualUniformGRPrincipalJointPower
set_option maxHeartbeats 3000000
theorem actual_polynomialLike_global_extension_literal_tubing
    {d:ℕ} (hd:2≤d) {m:ℂ→ℂ} {r ρ c s:ℝ} (hr:1<r) (hc:0<c) (hcρ:c<ρ) (hs:0<s) (hρs:ρ<s^d)
    {ω:ℂ} (hω:‖ω‖=1)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ))
    {Ω:ℂ→ℂ}{bΩ:NoWanderingDomains.BeltramiCoeff}
    (hΩ:NoWanderingDomains.IsQCAnalytic Ω bΩ)
    (hΩL:∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ)))
    (hΩO:∀z:ℂ,ρ≤‖z‖→Ω z=z):
    ∃ H:ℂ≃ₜℂ,∃ bH:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H bH ∧ bH.K≤bΩ.K ∧
      H.symm 0=m 0 ∧
      (∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d) ∧
      (∀z:ℂ,ρ≤‖z‖→qcPower d H z=(ω*((s/c:ℝ):ℂ)^d)*z^d) ∧
      (∀z∉m '' ball (0:ℂ) 1,s^d≤‖qcPower d H z‖) ∧
      (∀z∈m '' ball (0:ℂ) 1,DifferentiableAt ℂ (qcPower d H) z) ∧
      (∀z:ℂ,H (Ω z)=(ω^((d:ℂ)⁻¹)*((s/c:ℝ):ℂ))*z) := by
  have hdpos : 0<d := by omega
  have hc0 : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  let A := m '' ball (0:ℂ) 1
  let E := hΩ.1.1.homeomorph Ω
  have hE : (⇑E:ℂ→ℂ)=Ω := funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hEqc : NoWanderingDomains.IsQCAnalytic E bΩ := by rwa [hE]
  obtain ⟨bI,hINorm,hI⟩ := hΩ.inverse_isQCAnalytic'
  have hI' : NoWanderingDomains.IsQCAnalytic E.symm bI := hI
  let ζ : ℂ := ω^((d:ℂ)⁻¹)
  have hζ : ζ^d=ω := Complex.cpow_nat_inv_pow _ hdpos.ne'
  have hω0 : ω≠0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
  have hζ0 : ζ≠0 := fun he=>hω0 (by rw [←hζ,he,zero_pow hdpos.ne'])
  let α : ℂ := ζ*((s/c:ℝ):ℂ)
  have hα : α≠0 := mul_ne_zero hζ0 (by exact_mod_cast (div_pos hs hc).ne')
  let J := Homeomorph.mulLeft₀ α hα
  let H := E.symm.trans J
  obtain ⟨bJ,hJ,hJK⟩ := actual_affine_K_one hα 0
  have hJ' : NoWanderingDomains.IsQCAnalytic J bJ := by simpa [J] using hJ
  obtain ⟨bH,hH,hHK⟩ := actual_qc_comp_bound hJ' hI'
  have hH' : NoWanderingDomains.IsQCAnalytic H bH := hH
  have hHform : ∀ z:ℂ,H z=α*E.symm z := by intro z; rfl
  have hEinside : ∀z∈closedBall (0:ℂ) 1,E ((c:ℂ)*z)=m z := by
    intro z hz
    rw [hE,hΩL _ (by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
      nlinarith [mem_closedBall_zero_iff.mp hz])]
    rw [mul_comm,mul_div_cancel_right₀ _ hc0]
  have hQinside : ∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d := by
    intro z hz
    rw [←hEinside z hz]
    change (H (E ((c:ℂ)*z)))^d=_
    rw [hHform,E.symm_apply_apply]
    have hαc : α*((c:ℂ)*z)=ζ*((s:ℂ)*z) := by
      unfold α
      push_cast
      field_simp
    rw [hαc,mul_pow,hζ]
  have hQoutside : ∀z:ℂ,ρ≤‖z‖→qcPower d H z=(ω*((s/c:ℝ):ℂ)^d)*z^d := by
    intro z hz
    have he : E z=z := by rw [hE,hΩO z hz]
    have he' : E.symm z=z := E.injective (by simp [he])
    change (H z)^d=_
    rw [hHform,he']
    simp [α,mul_pow,hζ,mul_assoc]
  have hQexit : ∀z∉A,s^d≤‖qcPower d H z‖ := by
    intro z hz
    have hinv : c≤‖E.symm z‖ := by
      by_contra! hn
      have he : z=m (E.symm z/(c:ℂ)) := by
        calc z=E (E.symm z) := (E.apply_symm_apply z).symm
          _=Ω (E.symm z) := congrFun hE _
          _=_ := hΩL _ hn.le
      have hz' : E.symm z/(c:ℂ)∈ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le,div_lt_one hc]
        exact hn
      exact hz ⟨_,hz',he.symm⟩
    have hζnorm : ‖ζ‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hdpos.ne').mp
      (by rw [←norm_pow,hζ,hω])
    have hαnorm : ‖α‖=s/c := by simp [α,hζnorm,abs_of_pos hs,abs_of_pos hc]
    change s^d≤‖(H z)^d‖
    rw [norm_pow,hHform,norm_mul,hαnorm]
    apply pow_le_pow_left₀ hs.le
    calc s=(s/c)*c := by field_simp
      _≤(s/c)*‖E.symm z‖ := mul_le_mul_of_nonneg_left hinv (div_nonneg hs.le hc.le)
  have hQhol : ∀z∈A,DifferentiableAt ℂ (qcPower d H) z := by
    have hm' : DifferentiableOn ℂ m (ball (0:ℂ) 1) := hm.mono (ball_subset_ball hr.le)
    have hi' : InjOn m (ball (0:ℂ) 1) := hi.mono (ball_subset_ball hr.le)
    have hAo : IsOpen A := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hm' hi'
    let inv := invFunOn m (ball (0:ℂ) 1)
    have hinv : DifferentiableOn ℂ inv A := DifferentiableOn.invFunOn hm' isOpen_ball hi'
    have hform : EqOn (qcPower d H) (fun w=>ω*((s:ℂ)*inv w)^d) A := by
      rintro _ ⟨z,hz,rfl⟩
      change qcPower d H (m z)=ω*((s:ℂ)*inv (m z))^d
      rw [show inv (m z)=z from hi'.leftInvOn_invFunOn hz]
      exact hQinside z (ball_subset_closedBall hz)
    have hdiff : DifferentiableOn ℂ (fun w=>ω*((s:ℂ)*inv w)^d) A :=
      (differentiableOn_const ω).mul (((differentiableOn_const (s:ℂ)).mul hinv).pow d)
    exact fun z hz=>(hdiff.congr hform).differentiableAt (hAo.mem_nhds hz)
  have hH0 : H.symm 0=m 0 := by
    apply H.injective
    rw [H.apply_symm_apply,hHform,←hEinside 0 (by simp)]
    simp
  have hHK' : bH.K≤bΩ.K:=by rw [hJK,one_mul] at hHK;exact hHK.trans (coeffK_mono hINorm)
  refine ⟨H,bH,hH',hHK',hH0,hQinside,hQoutside,hQexit,hQhol,?_⟩
  intro z
  rw[←hE,hHform,E.symm_apply_apply]


/-- Uniform convergence of the deterministic tubing maps gives joint
convergence of their actual inverse-scaled power charts. The factor α
is literally the same, fixed by the outer power normalization. -/
theorem actual_literal_power_chart_joint {Ω:ℕ→ℂ→ℂ}{Ω₀:ℂ→ℂ}
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}{α:ℂ}(hα:α≠0)
    (hOmega:TendstoUniformly Ω Ω₀ atTop)
    (hH:∀j z,H j (Ω j z)=α*z)(hH₀:∀z,H₀ (Ω₀ z)=α*z):
    ∀z,Joint (fun j=>(H j:ℂ→ℂ)) H₀ z:=by
  intro z
  let X:(ℕ × ℂ) → ℂ:=fun q=>H q.1 q.2/α
  have hX(q:ℕ × ℂ):Ω q.1 (X q)=q.2:=by
    apply (H q.1).injective
    rw[hH]
    dsimp[X]
    field_simp[hα]
  have hErr:Tendsto (fun q:ℕ × ℂ=>Ω₀ (X q)-q.2) (atTop×ˢ𝓝 z) (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hE:∀ᶠ j in atTop,∀w:ℂ,dist (Ω₀ w) (Ω j w)<ε:=Metric.tendstoUniformly_iff.1 hOmega ε hε
    filter_upwards[tendsto_fst.eventually hE] with q hq
    have he:=hq (X q)
    rw[hX,dist_eq_norm] at he
    simpa only[dist_zero_right] using he
  have hLim:Tendsto (fun q:ℕ × ℂ=>Ω₀ (X q)) (atTop×ˢ𝓝 z) (𝓝 z):=by
    have hh:=hErr.add (show Tendsto (Prod.snd:(ℕ × ℂ) → ℂ) (atTop×ˢ𝓝 z) (𝓝 z) from tendsto_snd)
    simpa only[sub_add_cancel,zero_add] using hh
  have hComp:=H₀.continuous.continuousAt.tendsto.comp hLim
  apply hComp.congr
  intro q
  rw[Function.comp_apply,hH₀]
  dsimp[X]
  field_simp[hα]

end GeneralMultibrot.ActualUniformGRPrincipalJointPower
