/- Reconstructed true lower and upper real derivative bounds for
each finite-time pseudo return. Only actual visits to the compact
perturbation support accumulate a nonconformal factor. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open scoped Classical
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoDerivative
set_option maxHeartbeats 3800000

theorem actual_pseudo_one_step_distortion {d:ℕ}{c:ℂ}{φ:ℂ→ℂ}{q:ℂ→ℂ}{C:Set ℂ}
    (hC:IsClosed C)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he1:e<1)(hSmall:∀z,‖fderiv ℝ q z‖≤e):
    let F:=criticalIter d c∘φ
    Differentiable ℝ F∧∀z v:ℂ,
      (‖deriv (criticalIter d c) (φ z)‖*(if z∈C then 1-e else 1))*‖v‖≤‖fderiv ℝ F z v‖∧
      ‖fderiv ℝ F z v‖≤(‖deriv (criticalIter d c) (φ z)‖*(if z∈C then 1+e else 1))*‖v‖:=by
  classical
  let f:=criticalIter d c
  let F:=f∘φ
  have hqD:Differentiable ℝ q:=hq.differentiable (by norm_num)
  have hφEq:φ=id+q:=funext hφ
  have hφD:Differentiable ℝ φ:=by rw[hφEq];exact differentiable_id.add hqD
  have hf:Differentiable ℂ f:=by unfold f criticalIter;fun_prop
  refine ⟨(hf.restrictScalars ℝ).comp hφD,?_⟩
  intro z v
  have hF:fderiv ℝ F z=(fderiv ℝ f (φ z)).comp (fderiv ℝ φ z):=
    ((hf.restrictScalars ℝ (φ z)).hasFDerivAt.comp z (hφD z).hasFDerivAt).fderiv
  have hfEq:∀w:ℂ,fderiv ℝ f (φ z) w=deriv f (φ z)*w:=by
    intro w
    rw[((hf (φ z)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp[mul_comm]
  have hNorm:‖fderiv ℝ F z v‖=‖deriv f (φ z)‖*‖fderiv ℝ φ z v‖:=by
    rw[hF,ContinuousLinearMap.comp_apply,hfEq,norm_mul]
  rw[hNorm]
  by_cases hz:z∈C
  · rw[if_pos hz,if_pos hz]
    have hD:fderiv ℝ φ z=ContinuousLinearMap.id ℝ ℂ+fderiv ℝ q z:=by
      rw[hφEq]
      exact ((hasFDerivAt_id (𝕜:=ℝ) z).add (hqD z).hasFDerivAt).fderiv
    have hBound:‖fderiv ℝ q z v‖≤e*‖v‖:=
      ((fderiv ℝ q z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hSmall z) (norm_nonneg _))
    have hUpper:‖fderiv ℝ φ z v‖≤(1+e)*‖v‖:=by
      rw [hD]
      change ‖v + fderiv ℝ q z v‖ ≤ (1+e)*‖v‖
      exact (norm_add_le _ _).trans (by linarith)
    have hLower:(1-e)*‖v‖≤‖fderiv ℝ φ z v‖:=by
      rw [hD]
      change (1-e)*‖v‖ ≤ ‖v + fderiv ℝ q z v‖
      have hh:=norm_sub_le (v+fderiv ℝ q z v) (fderiv ℝ q z v)
      rw[add_sub_cancel_right] at hh
      linarith
    exact ⟨by rw[mul_assoc];exact mul_le_mul_of_nonneg_left hLower (norm_nonneg _),
      by rw[mul_assoc];exact mul_le_mul_of_nonneg_left hUpper (norm_nonneg _)⟩
  · rw[if_neg hz,if_neg hz]
    have hId:φ=ᶠ[𝓝 z]id:=Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hz) (fun w hw=>hOff w hw)
    rw[hId.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply]
    simp only[mul_one]
    exact ⟨le_rfl,le_rfl⟩

theorem actual_pseudo_finite_visit_distortion {d:ℕ}{c:ℂ}{φ:ℂ→ℂ}{q:ℂ→ℂ}{C:Set ℂ}
    (hC:IsClosed C)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he1:e<1)(hSmall:∀z,‖fderiv ℝ q z‖≤e)(z:ℂ)(n:ℕ):
    let F:=criticalIter d c∘φ
    let m:ℕ:= ((Finset.range n).filter (fun i=>F^[i] z∈C)).card
    ∃A:ℝ,0≤A∧∀v:ℂ,A*(1-e)^m*‖v‖≤‖fderiv ℝ (F^[n]) z v‖∧
      ‖fderiv ℝ (F^[n]) z v‖≤A*(1+e)^m*‖v‖:=by
  classical
  let F:=criticalIter d c∘φ
  obtain ⟨hFD,hStep⟩:=actual_pseudo_one_step_distortion (d:=d) (c:=c) hC hq hφ hOff he he1 hSmall
  let m:ℕ→ℕ:=fun k=>((Finset.range k).filter (fun i=>F^[i] z∈C)).card
  have hCount (k:ℕ) : m (k+1)=if F^[k] z∈C then m k+1 else m k:=by
    dsimp[m]
    rw[Finset.range_add_one,Finset.filter_insert]
    split_ifs with h
    · rw[Finset.card_insert_of_notMem];simp
    · rfl
  change ∃A:ℝ,0≤A∧∀v:ℂ,A*(1-e)^(m n)*‖v‖≤‖fderiv ℝ (F^[n]) z v‖∧
      ‖fderiv ℝ (F^[n]) z v‖≤A*(1+e)^(m n)*‖v‖
  induction n with
  |zero=>refine ⟨1,zero_le_one,fun v=>?_⟩;simp[m,fderiv_id]
  |succ k ih=>
    obtain ⟨A,hA,hOld⟩:=ih
    let b:=‖deriv (criticalIter d c) (φ (F^[k] z))‖
    have hb:0≤b:=norm_nonneg _
    refine ⟨b*A,mul_nonneg hb hA,fun v=>?_⟩
    have hD:fderiv ℝ (F^[k+1]) z=(fderiv ℝ F (F^[k] z)).comp (fderiv ℝ (F^[k]) z):=by
      rw[iterate_succ']
      exact ((hFD _).hasFDerivAt.comp z ((hFD.iterate k z).hasFDerivAt)).fderiv
    rw[hD,ContinuousLinearMap.comp_apply,hCount]
    have hNew:=hStep (F^[k] z) (fderiv ℝ (F^[k]) z v)
    change (b*(if F^[k] z∈C then 1-e else 1))*‖fderiv ℝ (F^[k]) z v‖≤
       ‖fderiv ℝ F (F^[k] z) (fderiv ℝ (F^[k]) z v)‖∧
       ‖fderiv ℝ F (F^[k] z) (fderiv ℝ (F^[k]) z v)‖≤
       (b*(if F^[k] z∈C then 1+e else 1))*‖fderiv ℝ (F^[k]) z v‖ at hNew
    have hOld' := hOld v
    split_ifs at hNew ⊢ with hz
    · constructor
      · calc
          _=(b*(1-e))*(A*(1-e)^(m k)*‖v‖):=by rw[pow_succ];ring
          _≤_ := (mul_le_mul_of_nonneg_left hOld'.1 (mul_nonneg hb (by linarith))).trans hNew.1
      · calc
          _≤_ := hNew.2
          _≤(b*(1+e))*(A*(1+e)^(m k)*‖v‖):=mul_le_mul_of_nonneg_left hOld'.2 (mul_nonneg hb (by linarith))
          _=_:=by rw[pow_succ];ring
    · constructor
      · calc
          _=(b*1)*(A*(1-e)^(m k)*‖v‖):=by ring
          _≤_ := (mul_le_mul_of_nonneg_left hOld'.1 (mul_nonneg hb zero_le_one)).trans hNew.1
      · calc
          _≤_:=hNew.2
          _≤(b*1)*(A*(1+e)^(m k)*‖v‖):=mul_le_mul_of_nonneg_left hOld'.2 (mul_nonneg hb zero_le_one)
          _=_:=by ring

theorem actual_pseudo_distortion_up_to {d p:ℕ}(hp:0<p){c:ℂ}(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}(hC:IsClosed C)(hCE:C⊆D.E)
    (hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he1:e<1)(hSmall:∀z,‖fderiv ℝ q z‖≤e)(z:ℂ)(L n:ℕ)(hn:n≤L*p):
    ∃A:ℝ,0≤A∧∀v:ℂ,A*(1-e)^L*‖v‖≤‖fderiv ℝ ((criticalIter d c∘φ)^[n]) z v‖∧
      ‖fderiv ℝ ((criticalIter d c∘φ)^[n]) z v‖≤A*(1+e)^L*‖v‖:=by
  classical
  obtain ⟨A,hA,hD⟩:=actual_pseudo_finite_visit_distortion (d:=d) (c:=c) hC hq hφ hOff he he1 hSmall z n
  have hM:=actual_pseudo_support_visit_bound hp D hCE hOff z L n hn
  refine ⟨A,hA,fun v=>?_⟩
  obtain ⟨hLo,hHi⟩:=hD v
  have h1:0≤1-e:=by linarith
  have h2:1-e≤1:=by linarith
  have h3:1≤1+e:=by linarith
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h1 h2 hM) hA) (norm_nonneg _)).trans hLo,
    hHi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h3 hM) hA) (norm_nonneg _))⟩
end GeneralMultibrot.ActualPrimitivePseudoDerivative
