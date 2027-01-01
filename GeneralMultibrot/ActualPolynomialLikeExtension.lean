/-
The analytic disk embedding obtained from actual source/target Riemann
charts is extended to a global degree-d QC branched map. All nonconformal
orbits pass through the annular region at most once before entering the
invariant holomorphic exterior.
-/
module
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualExitInvariantCoefficient
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ComplexConjugate
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAnalyticDiskQCExtension
noncomputable section
namespace GeneralMultibrot.ActualPolynomialLikeExtension
set_option maxHeartbeats 1000000

/-- A real orbit map which is holomorphic on the embedded disk, maps
its exterior across a round outer circle in one step, and is exactly a
degree-d affine-normalized power thereafter. -/
theorem actual_polynomialLike_global_extension
    {d:ℕ} (hd:2≤d) {m:ℂ→ℂ} {r ρ c s:ℝ} (hr:1<r) (hc:0<c) (hcρ:c<ρ) (hs:0<s) (hρs:ρ<s^d)
    {ω:ℂ} (hω:‖ω‖=1)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ)) :
    ∃ H:ℂ≃ₜℂ,∃ bH:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H bH ∧
      H.symm 0=m 0 ∧
      (∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d) ∧
      (∀z:ℂ,ρ≤‖z‖→qcPower d H z=(ω*((s/c:ℝ):ℂ)^d)*z^d) ∧
      (∀z∉m '' ball (0:ℂ) 1,s^d≤‖qcPower d H z‖) ∧
      (∀z∈m '' ball (0:ℂ) 1,DifferentiableAt ℂ (qcPower d H) z) := by
  have hdpos : 0<d := by omega
  have hc0 : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  let A := m '' ball (0:ℂ) 1
  obtain ⟨Ω,bΩ,hΩ,hΩL,hΩO⟩ := actual_qc_analytic_disk_extension hr hc hcρ hm hi hmap
  let E := hΩ.1.1.homeomorph Ω
  have hE : (⇑E:ℂ→ℂ)=Ω := funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hEqc : NoWanderingDomains.IsQCAnalytic E bΩ := by rwa [hE]
  obtain ⟨bI,hI⟩ := hΩ.inverse_isQCAnalytic
  have hI' : NoWanderingDomains.IsQCAnalytic E.symm bI := hI
  let ζ : ℂ := ω^((d:ℂ)⁻¹)
  have hζ : ζ^d=ω := Complex.cpow_nat_inv_pow _ hdpos.ne'
  have hω0 : ω≠0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
  have hζ0 : ζ≠0 := fun he=>hω0 (by rw [←hζ,he,zero_pow hdpos.ne'])
  let α : ℂ := ζ*((s/c:ℝ):ℂ)
  have hα : α≠0 := mul_ne_zero hζ0 (by exact_mod_cast (div_pos hs hc).ne')
  let J := Homeomorph.mulLeft₀ α hα
  let H := E.symm.trans J
  obtain ⟨bJ,hJ⟩ := qc_affine hα 0
  have hJ' : NoWanderingDomains.IsQCAnalytic J bJ := by simpa [J] using hJ
  obtain ⟨bH,hH⟩ := qc_comp hJ' hI'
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
  exact ⟨H,bH,hH',hH0,hQinside,hQoutside,hQexit,hQhol⟩

end GeneralMultibrot.ActualPolynomialLikeExtension
