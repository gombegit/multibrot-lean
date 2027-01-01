/- The actual outer projector residual is a nontrivial analytic germ
if genuine nearby distinct connected labels approach the fixed
boundary label and both marked cores live in one smaller fixed
bounded return cap. Equality of Tan runs gives the same return
and hence same exact survivor; finite label rotation contradicts
the distinct sequence. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameMarkedReturnLabel
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveSameMarkedReturnLabel
open GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
namespace GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_outer_residual_materiality
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {X W:Set ℂ}(hW:IsOpen W)(hWb:Bornology.IsBounded W)(hWX:W⊆X)
    {q₀:Tan d X}{P:Tan d X→Tan d W}
    {q:ℕ→Tan d X}(hT:Tendsto q atTop (𝓝 q₀))
    {c:ℕ→ℂ}(hc:∀j,c j∈multibrotSet d)
    (hcNe:∀j,c j≠y)(hcT:Tendsto c atTop (𝓝 y))
    {J A:ℕ→ℂ≃ₜℂ}{βJ βA:ℕ→BeltramiCoeff}
    (hJ:∀ᶠ j in atTop,IsQCAnalytic (J j) (βJ j)∧J j 0=0∧
      J j ''filledJuliaSet d y⊆W∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j) z)∧
      (∀z,J j z∈W→fn (P (q j)) (J j z)=J j (criticalIter d y z)))
    (hA:∀ᶠ j in atTop,IsQCAnalytic (A j) (βA j)∧A j 0=0∧
      A j ''filledJuliaSet d (c j)⊆W∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (c j)→DifferentiableAt ℂ (A j) z)∧
      (∀z,A j z∈W→fn (q j) (A j z)=A j (criticalIter d (c j) z))):
    ¬∀ᶠ p in 𝓝 q₀,tanRestrict hWX p-P p=0:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  have hy0:y≠0:=actual_boundary_model_parameter_nonzero hd hy
  let R:Set ℂ:={«λ»:ℂ|«λ»^(d-1)=1}
  have hR:R.Finite:=by
    have hP:((Polynomial.X^(d-1)-Polynomial.C (1:ℂ)):Polynomial ℂ)≠0:=
      Polynomial.X_pow_sub_C_ne_zero (by omega:d-1>0) _
    have hEq:R={z:ℂ|Polynomial.IsRoot (Polynomial.X^(d-1)-Polynomial.C 1) z}:=by
      ext z
      simp [R,Polynomial.IsRoot.def,sub_eq_zero]
    rw[hEq]
    exact Polynomial.finite_setOfPred_isRoot hP
  have hOrbit:((fun «λ»:ℂ=>«λ»*y) ''R\{y}).Finite:=(hR.image _).sdiff
  have hN:y∈((fun «λ»:ℂ=>«λ»*y) ''R\{y})ᶜ:=by simp
  have hNoRot:∀ᶠ j in atTop,¬∃«λ»:ℂ,«λ»^(d-1)=1∧c j=«λ»*y:=by
    filter_upwards[hcT.eventually_mem (hOrbit.isClosed.isOpen_compl.mem_nhds hN)] with j hj
    rintro ⟨«λ»,hLambdaArg,he⟩
    exact hj ⟨⟨«λ»,hLambdaArg,he.symm⟩,hcNe j⟩
  intro hEv
  have hEq:=hT.eventually hEv
  have hBad:∀ᶠ j : ℕ in atTop,False:=by
    filter_upwards[hEq,hNoRot,hJ,hA] with j hj hNo hjJ hjA
    obtain ⟨hQJ,hJ0,hJK,hJhy,hJR⟩:=hjJ
    obtain ⟨hQA,hA0,hAK,hAhy,hAR⟩:=hjA
    have hEqTan:tanRestrict hWX (q j)=P (q j):=sub_eq_zero.1 hj
    have hAR':∀z,A j z∈W→fn (P (q j)) (A j z)=A j (criticalIter d (c j) z):=by
      intro z hz
      rw[←hEqTan,fn_tanRestrict_eq hWX (q j) (subset_closure hz)]
      exact hAR z hz
    exact hNo (actual_same_marked_return_label_rotation hd hyM (hc j) hy0
      hQJ hQA hJ0 hA0 hJhy hAhy hW hWb hJK hAK hJR hAR')
  exact hBad.exists.elim (fun _ h=>h)
end GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
