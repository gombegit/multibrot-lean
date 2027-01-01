/- Quantitative first-exit and principal straightening for the physical
GR tubing. This refines the previously verified ExactExitInvariant,
PolynomialLikeExtension, and PrincipalStraightening proofs by retaining
the actual essential coefficient norm at every step. -/
module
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
namespace GeneralMultibrot.ActualUniformGRPrincipal
set_option maxHeartbeats 2200000

lemma coeffK_mono {b1 b2:NoWanderingDomains.BeltramiCoeff}(h:b1.normInf≤b2.normInf):b1.K≤b2.K:=by
  rw [NoWanderingDomains.BeltramiCoeff.K,NoWanderingDomains.BeltramiCoeff.K,
    div_le_div_iff₀ (sub_pos.mpr b1.normInf_lt_one) (sub_pos.mpr b2.normInf_lt_one)]
  nlinarith

lemma actual_affine_K_one {a:ℂ}(ha:a≠0)(c:ℂ):∃ b:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>a*z+c) b∧b.K=1:=by
  obtain ⟨b,hb⟩:=qc_affine ha c
  have hd(z:ℂ):HasDerivAt (fun w:ℂ=>a*w+c) a z:=by
    simpa using ((hasDerivAt_id z).const_mul a).add_const c
  have hB:∀ᵐ z ∂volume,‖b.μ z‖≤(0:ℝ):=by
    filter_upwards [hb.2.2] with z hz
    change dzbar (fun w:ℂ=>a*w+c) z=b.μ z*dz (fun w:ℂ=>a*w+c) z at hz
    rw [dzbar_eq_zero_of_differentiableAt_complex (hd z).differentiableAt,
      dz_eq_deriv_of_differentiableAt_complex (hd z).differentiableAt,(hd z).deriv] at hz
    have h0:b.μ z=0:=(mul_eq_zero.mp hz.symm).resolve_right ha
    simp [h0]
  have hN:b.normInf=0:=le_antisymm (normInf_le_of_ae le_rfl hB) b.normInf_nonneg
  exact ⟨b,hb,by simp [NoWanderingDomains.BeltramiCoeff.K,hN]⟩

theorem actual_exit_invariant_bounded {Q:ℂ→ℂ} {A O:Set ℂ}
    (hQ:Measurable Q) (hA:MeasurableSet A) (hO:MeasurableSet O)
    (hAO:O⊆Aᶜ) (hExit:∀z∉A,Q z∈O)
    (hAhol:∀z∈A,DifferentiableAt ℂ Q z)
    (hOhol:∀ᵐ z∂volume,z∈O→dzbar Q z=0)
    {k:ℝ} (hk:0≤k) (hk1:k<1)
    (hDiff:∀ᵐ z∂volume,dz Q z≠0 ∧ ‖dzbar Q z‖≤k*‖dz Q z‖) :
    ∃ b:NoWanderingDomains.BeltramiCoeff,
      b.normInf≤k ∧ (∀z∈O,b.μ z=0) ∧ (∀z:ℂ,(∀n,Q^[n] z∈A)→b.μ z=0) ∧
      ∀ᵐ z∂volume,
        dzbar Q z+b.μ (Q z)*conj (dz Q z)=
        b.μ z*(dz Q z+b.μ (Q z)*conj (dzbar Q z)) := by
  classical
  let ratio : ℂ→ℂ := fun z=>dzbar Q z/dz Q z
  have hratio : Measurable ratio := (measurable_dzbar Q).div (measurable_dz Q)
  let initial : ℂ→ℂ := fun z=>if z∈O then 0 else if ‖ratio z‖≤k then ratio z else 0
  let rotation : ℂ→ℂ := fun z=>conj (dz Q z)/dz Q z
  have hi : Measurable initial := Measurable.ite hO measurable_const
    (Measurable.ite (measurableSet_le hratio.norm measurable_const) hratio measurable_const)
  have hr : Measurable rotation := (Complex.continuous_conj.measurable.comp (measurable_dz Q)).div (measurable_dz Q)
  have hrb : ∀z:ℂ,‖rotation z‖≤1 := by
    intro z
    unfold rotation
    by_cases hn:dz Q z=0
    · simp [hn]
    · rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hn)]
  have hib : ∀z:ℂ,‖initial z‖≤k := by
    intro z
    unfold initial
    split_ifs with hz hr
    · simpa using hk
    · exact hr
    · simpa using hk
  obtain ⟨μ,hμm,hμb,hμout,hμin,hμstay⟩ :=
    exists_firstExit_coefficient hQ hA hr hi hk hrb hib
  have hμO : ∀z∈O,μ z=0 := by
    intro z hz
    rw [hμout z (hAO hz)]
    simp [initial,hz]
  obtain ⟨b,hb⟩ := GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμm hk1 (Filter.Eventually.of_forall hμb)
  refine ⟨b,?_,?_,?_,?_⟩
  · apply normInf_le_of_ae hk
    rw [hb]
    exact Eventually.of_forall hμb
  · rw [hb]
    exact hμO
  · rw [hb]
    exact hμstay
  filter_upwards [hOhol,hDiff] with z ho hd
  rw [hb]
  by_cases hzA:z∈A
  · have hbar := dzbar_eq_zero_of_differentiableAt_complex (hAhol z hzA)
    rw [hbar,hμin z hzA]
    change 0+μ (Q z)*conj (dz Q z)=
      (conj (dz Q z)/dz Q z*μ (Q z))*(dz Q z+μ (Q z)*conj 0)
    simp only [map_zero,mul_zero,add_zero,zero_add]
    field_simp [hd.1]
  · rw [hμO _ (hExit z hzA),hμout z hzA]
    simp only [zero_mul,add_zero]
    by_cases hzO:z∈O
    · rw [ho hzO]
      simp [initial,hzO]
    · have hrad : ‖ratio z‖≤k := by
        change ‖dzbar Q z/dz Q z‖≤k
        rw [norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr hd.1)).mpr hd.2
      simp only [initial,if_neg hzO,if_pos hrad,ratio]
      exact (div_mul_cancel₀ _ hd.1).symm


theorem actual_polynomialLike_global_extension_with_controlled_tubing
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
      (∀z∈m '' ball (0:ℂ) 1,DifferentiableAt ℂ (qcPower d H) z) := by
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
  exact ⟨H,bH,hH',hHK',hH0,hQinside,hQoutside,hQexit,hQhol⟩


theorem actual_principal_straightening_bounded_normalized {d:ℕ} (hd:2≤d)
    {H:ℂ≃ₜℂ} {bH:NoWanderingDomains.BeltramiCoeff} (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {A:Set ℂ} (hA:MeasurableSet A) {ρ:ℝ} {lam:ℂ} (hlam:lam≠0)
    (hAin:A⊆ball (0:ℂ) ρ)
    (hExit:∀z∉A,ρ<‖qcPower d H z‖)
    (hAhol:∀z∈A,DifferentiableAt ℂ (qcPower d H) z)
    (hOutside:∀z:ℂ,ρ≤‖z‖→qcPower d H z=lam*z^d) :
    ∃ E S:ℂ≃ₜℂ,∃ b:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
      NoWanderingDomains.IsQCAnalytic E b ∧ b.K≤bH.K ∧
      (∀z:ℂ,(∀n,(qcPower d H)^[n] z∈A)→b.μ z=0) ∧
      (∀z:ℂ,ρ<‖z‖→b.μ z=0) ∧
      (∀z:ℂ,S z=α*(E z-E (H.symm 0))) ∧ α≠0 ∧
      S (H.symm 0)=0 ∧
      (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) ∧
      Tendsto (fun z : ℂ => E z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧ α^(d-1)=lam := by
  let Q := qcPower d H
  let O : Set ℂ := {z:ℂ|ρ<‖z‖}
  have hOo : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hAO : O⊆Aᶜ := by
    intro z hzO hzA
    exact (not_lt_of_ge hzO.le) (mem_ball_zero_iff.mp (hAin hzA))
  have hExit' : ∀z∉A,Q z∈O := hExit
  have hOhol : ∀ᵐ z∂volume,z∈O→dzbar Q z=0 := by
    filter_upwards with z hz
    have he : Q=ᶠ[𝓝 z] (fun w:ℂ=>lam*w^d) := by
      filter_upwards [hOo.mem_nhds hz] with w hw
      exact hOutside w (show ρ<‖w‖ from hw).le
    have hdiff : DifferentiableAt ℂ Q z :=
      (((differentiableAt_const lam).mul (differentiableAt_id.pow d) :
        DifferentiableAt ℂ (fun w:ℂ=>lam*w^d) z)).congr_of_eventuallyEq he
    exact dzbar_eq_zero_of_differentiableAt_complex hdiff
  have hQDiff := ae_qcPower_differential d (by omega) hH
  have hbound : ∀ᵐ z∂volume,dz Q z≠0 ∧ ‖dzbar Q z‖≤bH.normInf*‖dz Q z‖ := by
    filter_upwards [hQDiff,GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf bH] with z hz hn
    have he : dzbar Q z=bH.μ z*dz Q z := hz.2.2
    refine ⟨hz.2.1,?_⟩
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  obtain ⟨b,hNorm,hbO,hbstay,hInv⟩ := actual_exit_invariant_bounded (qcPower_continuous d H).measurable
    hA hOo.measurableSet hAO hExit' hAhol hOhol bH.normInf_nonneg bH.normInf_lt_one hbound
  obtain ⟨e,he⟩ := NoWanderingDomains.exists_isPrincipalSolution b (fun z hz=>hbO z hz)
  let E := he.isQCAnalytic.1.1.homeomorph e
  have hEeq : (⇑E:ℂ→ℂ)=e := funext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hEqc : NoWanderingDomains.IsQCAnalytic E b := by rw [hEeq]; exact he.isQCAnalytic
  have hEn : Tendsto (fun z:ℂ=>E z-z) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [hEeq]
    simpa only [Metric.cobounded_eq_cocompact] using he.tendsto_sub_id_cocompact
  let G : ℂ→ℂ := fun w=>E (Q (E.symm w))
  have hGd : Differentiable ℂ G := qcPower_invariant_conjugate_entire hd hH hEqc hInv
  have hQr : Tendsto (fun z:ℂ=>Q z/z^d) (Bornology.cobounded ℂ) (𝓝 lam) := by
    refine (tendsto_const_nhds (x:=lam)).congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,tendsto_norm_cobounded_atTop.eventually_ge_atTop ρ] with z hz hzr
    change lam=Q z/z^d
    rw [show Q z=lam*z^d from hOutside z hzr,mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  have hGr := qcPower_ratio_conjugate (by omega : 0<d) hQr (principal_ratio_one hEn)
  let u := E (H.symm 0)
  let v := E 0
  let y := E 1
  have hy : y≠v := E.injective.ne one_ne_zero
  have hfiber : ∀z:ℂ,G z=v↔z=u := by
    intro z
    change E ((H (E.symm z))^d)=E 0↔z=E (H.symm 0)
    constructor
    · intro hz
      have h0 := (pow_eq_zero_iff (by omega:d≠0)).mp (E.injective hz)
      have hn : E.symm z=H.symm 0 := by rw [←H.symm_apply_apply (E.symm z),h0]
      exact E.symm.injective (by simpa using hn)
    · rintro rfl
      simp [zero_pow (by omega:d≠0)]
  let fEquiv : {w:ℂ// w^d=1} ≃ {w:ℂ//G w=y} :=
    { toFun := fun z=>⟨E (H.symm z.val),by change E ((H (E.symm (E (H.symm z.val))))^d)=E 1; simp [z.property]⟩
      invFun := fun w=>⟨H (E.symm w.val),E.injective w.property⟩
      left_inv := fun z=>Subtype.ext (by simp)
      right_inv := fun w=>Subtype.ext (by simp) }
  have hcard := Nat.card_congr fEquiv
  rw [powerFiber_natCard d (by omega : 0<d) 1 one_ne_zero] at hcard
  have hshape := entire_unicritical_shape (by omega : 0<d) hGd hlam hGr hfiber hy hcard.symm
  let α : ℂ := lam^(((d-1:ℕ):ℂ)⁻¹)
  have hα : α^(d-1)=lam := Complex.cpow_nat_inv_pow _ (by omega:d-1≠0)
  have hα0 : α≠0 := fun h=>hlam (by rw [←hα,h,zero_pow (by omega:d-1≠0)])
  let S := E.trans ((Homeomorph.subRight u).trans (Homeomorph.mulLeft₀ α hα0))
  let c := α*(v-u)
  have hS : ∀z:ℂ,S z=α*(E z-u) := by intro z; rfl
  have hS0 : S (H.symm 0)=0 := by rw [hS]; simp [u]
  have hαd : α^d=α*lam := by
    rw [show d=d-1+1 by omega,pow_succ,hα,mul_comm]
  refine ⟨E,S,b,c,α,hEqc,coeffK_mono hNorm,hbstay,(fun z hz=>hbO z hz),hS,hα0,hS0,?_,hEn,hα⟩
  intro z
  have he : E (Q z)=G (E z) := by unfold G; simp
  change S (Q z)=criticalIter d c (S z)
  rw [hS,he,hshape,hS,criticalIter]
  simp [c,mul_pow,hαd]
  ring


theorem actual_principal_straightening_bounded {d:ℕ} (hd:2≤d)
    {H:ℂ≃ₜℂ} {bH:NoWanderingDomains.BeltramiCoeff} (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {A:Set ℂ} (hA:MeasurableSet A) {ρ:ℝ} {lam:ℂ} (hlam:lam≠0)
    (hAin:A⊆ball (0:ℂ) ρ)
    (hExit:∀z∉A,ρ<‖qcPower d H z‖)
    (hAhol:∀z∈A,DifferentiableAt ℂ (qcPower d H) z)
    (hOutside:∀z:ℂ,ρ≤‖z‖→qcPower d H z=lam*z^d) :
    ∃ E S:ℂ≃ₜℂ,∃ b:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
      NoWanderingDomains.IsQCAnalytic E b ∧ b.K≤bH.K ∧
      (∀z:ℂ,(∀n,(qcPower d H)^[n] z∈A)→b.μ z=0) ∧
      (∀z:ℂ,ρ<‖z‖→b.μ z=0) ∧
      (∀z:ℂ,S z=α*(E z-E (H.symm 0))) ∧ α≠0 ∧
      S (H.symm 0)=0 ∧
      (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) := by
  obtain ⟨E,S,b,c,α,hEqc,hK,hStay,hO,hS,hα,hS0,hConj,_,_⟩ :=
    actual_principal_straightening_bounded_normalized hd hH hA hlam hAin hExit hAhol hOutside
  exact ⟨E,S,b,c,α,hEqc,hK,hStay,hO,hS,hα,hS0,hConj⟩

end GeneralMultibrot.ActualUniformGRPrincipal
