/-
Actual principal straightening of a once-nonconformal degree-d return.
Uses explicit invariant coefficient (zero on trapped set), genuine
principal MRMT, actual entire quotient, and exact unicritical algebra.
-/
module
public import GeneralMultibrot.ActualPolynomialLikeExtension
public import GeneralMultibrot.EntireUnicriticalShape

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualExitInvariantCoefficient
open GeneralMultibrot.EntireUnicriticalShape GeneralMultibrot.PowerCovering
noncomputable section
namespace GeneralMultibrot.ActualPrincipalStraightening
set_option maxHeartbeats 1000000

/-- Principal additive normalization implies the multiplicative ratio one. -/
theorem principal_ratio_one {E:ℂ→ℂ}
    (hE:Tendsto (fun z:ℂ=>E z-z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z:ℂ=>E z/z) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h := hE.mul (tendsto_inv₀_cobounded (α:=ℂ))
  have hlim : Tendsto (fun z:ℂ=>1+(E z-z)*z⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using h.const_add (1:ℂ)
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  field_simp <;> ring

theorem qcPower_ratio_conjugate {d:ℕ} (hd:0<d) {H E:ℂ≃ₜℂ} {lam:ℂ}
    (hQ:Tendsto (fun z:ℂ=>qcPower d H z/z^d) (Bornology.cobounded ℂ) (𝓝 lam))
    (hE:Tendsto (fun z:ℂ=>E z/z) (Bornology.cobounded ℂ) (𝓝 1)) :
    Tendsto (fun w:ℂ=>E (qcPower d H (E.symm w))/w^d) (Bornology.cobounded ℂ) (𝓝 lam) := by
  let Q := qcPower d H
  have hQcob : Tendsto Q (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    (tendsto_pow_cobounded_cobounded (α:=ℂ) hd.ne').comp (tendsto_homeomorph_cobounded H)
  have h1 : Tendsto (fun z=>E (Q z)/Q z) (Bornology.cobounded ℂ) (𝓝 1) :=
    (hE.comp hQcob).congr fun _=>rfl
  have hQ' : Tendsto (fun z:ℂ=>Q z/z^d) (Bornology.cobounded ℂ) (𝓝 lam) := hQ
  have h3 := (h1.mul hQ').div (hE.pow d) (by simp)
  rw [one_mul,one_pow,div_one] at h3
  have h3' : Tendsto (fun z:ℂ=>(E (Q z)/Q z)*(Q z/z^d)/(E z/z)^d) (Bornology.cobounded ℂ) (𝓝 lam) :=
    h3.congr (fun _=>rfl)
  have hlim : Tendsto (fun z:ℂ=>E (Q z)/(E z)^d) (Bornology.cobounded ℂ) (𝓝 lam) := by
    refine h3'.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,hQcob.eventually eventually_ne_zero_cobounded,
      (tendsto_homeomorph_cobounded E).eventually eventually_ne_zero_cobounded] with z hz hq he
    rw [div_pow]
    field_simp [Q]
  have hresult := hlim.comp (tendsto_homeomorph_cobounded E.symm)
  exact hresult.congr (fun z=>by simp [Q])

/-- Fully verified analytic straightening of the global extension. The
principal coefficient is zero on the actual trapped set, the resulting
polynomial is precisely degree d and unicritical, and the final affine
normalization fixes the marked critical point. -/
theorem actual_principal_straightening {d:ℕ} (hd:2≤d)
    {H:ℂ≃ₜℂ} {bH:NoWanderingDomains.BeltramiCoeff} (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {A:Set ℂ} (hA:MeasurableSet A) {ρ:ℝ} {lam:ℂ} (hlam:lam≠0)
    (hAin:A⊆ball (0:ℂ) ρ)
    (hExit:∀z∉A,ρ<‖qcPower d H z‖)
    (hAhol:∀z∈A,DifferentiableAt ℂ (qcPower d H) z)
    (hOutside:∀z:ℂ,ρ≤‖z‖→qcPower d H z=lam*z^d) :
    ∃ E S:ℂ≃ₜℂ,∃ b:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
      NoWanderingDomains.IsQCAnalytic E b ∧
      (∀z:ℂ,(∀n,(qcPower d H)^[n] z∈A)→b.μ z=0) ∧
      (∀z:ℂ,ρ<‖z‖→b.μ z=0) ∧
      (∀z:ℂ,S z=α*(E z-E (H.symm 0))) ∧ α≠0 ∧
      S (H.symm 0)=0 ∧
      (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) := by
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
  obtain ⟨b,hbO,hbstay,hInv⟩ := actual_exit_invariant (qcPower_continuous d H).measurable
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
  refine ⟨E,S,b,c,α,hEqc,hbstay,(fun z hz=>hbO z hz),hS,hα0,hS0,?_⟩
  intro z
  have he : E (Q z)=G (E z) := by unfold G; simp
  change S (Q z)=criticalIter d c (S z)
  rw [hS,he,hshape,hS,criticalIter]
  simp [c,mul_pow,hαd]
  ring

end GeneralMultibrot.ActualPrincipalStraightening
