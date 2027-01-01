/- The actual finite smooth derivatives of the corrected polynomial
are invertible away from the literal critical preimages, with true
QR bound coming from the finite support-visit count. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQRFiniteHorizon
public import GeneralMultibrot.ActualPrimitivePseudoDerivative
public import GeneralMultibrot.ActualPrimitiveSmoothLocalLift
public import Mathlib.Analysis.Normed.Operator.Banach
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoDerivative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option autoImplicit false

-- The first two helper bodies are reconstructed (not byte-exact).
theorem actual_injective_real_plane_equiv (A:ℂ→L[ℝ]ℂ)(hI:Injective A):
    ∃E:ℂ≃L[ℝ]ℂ,(E:ℂ→L[ℝ]ℂ)=A:=by
  let E:=ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hI) (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hI))
  exact ⟨E,rfl⟩

theorem actual_holomorphic_real_QR_equiv {g:ℂ→ℂ}{z:ℂ}(hD:DifferentiableAt ℂ g z)(hN:deriv g z≠0):
    ∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt g (E:ℂ→L[ℝ]ℂ) z∧QR 1 (E:ℂ→L[ℝ]ℂ):=by
  let A:ℂ→L[ℝ]ℂ:=(ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have he:HasFDerivAt g A z:=hD.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hA(v:ℂ):A v=deriv g z*v:=by simp[A,mul_comm]
  obtain ⟨E,hE⟩:=actual_injective_real_plane_equiv A (fun v w h=>by rw[hA v,hA w] at h;exact mul_left_cancel₀ hN h)
  refine ⟨E,?_,?_⟩
  · rw[hE];exact he
  · rw[hE];exact QR_holo hA

theorem actual_pseudo_smooth_noncritical_derivatives {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hφ0:φ 0=0)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (n:ℕ)(hn:n≤p):
    let F:=criticalIter d c∘φ
    ContDiff ℝ 1 (F^[n])∧
      ∀z:ℂ,(∀i<n,F^[i] z≠0)→∃E:ℂ≃L[ℝ]ℂ,
        HasFDerivAt (F^[n]) (E:ℂ→L[ℝ]ℂ) z∧QR ((1+e)^2/(1-2*e)) (E:ℂ→L[ℝ]ℂ):=by
  let F:=criticalIter d c∘φ
  have hφE:(φ:ℂ→ℂ)=id+q:=funext hφ
  have hφC:ContDiff ℝ 1 φ:=by rw[hφE];exact contDiff_id.add hq
  have hfC:ContDiff ℝ 1 (criticalIter d c):=by unfold criticalIter;fun_prop
  have hFC:ContDiff ℝ 1 F:=hfC.comp hφC
  have hFD:Differentiable ℝ F:=hFC.differentiable (by norm_num)
  have hStep:=actual_pseudo_one_step_distortion (d:=d) (c:=c) hC hq hφ hOff he (by linarith) hSmall
  have hI(z:ℂ)(hz:z≠0):Injective (fderiv ℝ F z):=by
    have hφz:φ z≠0:=fun he=>hz (φ.injective (he.trans hφ0.symm))
    have hNz:deriv (criticalIter d c) (φ z)≠0:=by
      rw[(hasDerivAt_criticalIter d c (φ z)).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hφz)
    let b:=‖deriv (criticalIter d c) (φ z)‖*(if z∈C then 1-e else 1)
    have hb:0<b:=mul_pos (norm_pos_iff.2 hNz) (by split_ifs <;> linarith)
    intro u v huv
    have heq:fderiv ℝ F z (u-v)=0:=by rw[map_sub,huv,sub_self]
    have hL:b*‖u-v‖≤‖fderiv ℝ F z (u-v)‖:=(hStep.2 z (u-v)).1
    rw[heq,norm_zero] at hL
    have h0:‖u-v‖=0:=le_antisymm (nonpos_of_mul_nonpos_right hL hb) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hIter:∀k:ℕ,∀z:ℂ,(∀i<k,F^[i] z≠0)→Injective (fderiv ℝ (F^[k]) z):=by
    intro k
    induction k with
    |zero=>intro z h;simpa[fderiv_id] using (injective_id : Injective (id:ℂ→ℂ))
    |succ k ih=>
      intro z h
      have hEq:fderiv ℝ (F^[k+1]) z=(fderiv ℝ F (F^[k] z)).comp (fderiv ℝ (F^[k]) z):=by
        rw[iterate_succ'];exact ((hFD _).hasFDerivAt.comp z ((hFD.iterate k z).hasFDerivAt)).fderiv
      rw[hEq]
      exact (hI _ (h k (by omega))).comp (ih z (fun i hi=>h i (by omega)))
  have hIterC:∀k:ℕ,ContDiff ℝ 1 (F^[k]):=by
    intro k
    induction k with
    |zero=>exact contDiff_id
    |succ k ih=>rw[iterate_succ'];exact hFC.comp ih
  refine ⟨hIterC _,?_⟩
  intro z hz
  obtain ⟨E,hE⟩:=actual_injective_real_plane_equiv (fderiv ℝ (F^[n]) z) (hIter n z hz)
  have hQR:= (actual_pseudo_qr_up_to hp D hC hCE hq hφ hOff he he2 hSmall 1 n (by simpa using hn) z).2
  refine ⟨E,?_,?_⟩
  · rw[hE];exact (hFD.iterate n z).hasFDerivAt
  · rw[hE];simpa using hQR

end GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
