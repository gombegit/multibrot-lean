/- Once the actual marked pullback gluing yields a GLOBAL QC
homeomorphism equal to the hybrid map on the same connected fill
and conformal outside, it is globally affine. Agreement on a
possibly positive-area fill is converted to derivative agreement
a.e. by actual Lebesgue density, not interior-only reasoning.
SOURCE ONLY. -/
module
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.RigidityBeltrami
public import GeneralMultibrot.EntireInjectiveAffine
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory Asymptotics
open scoped Pointwise
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityWeyl GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.RigidityBeltrami
namespace GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- The derivative of a real-differentiable map which vanishes on a
measurable set is zero at every actual Lebesgue density-one point
belonging to that set. This includes positive-area Julia boundaries. -/
theorem actual_density_zero_derivative {K:Set ℂ}{f:ℂ→ℂ}{x:ℂ}
    (hx:x∈K)(hzero:∀z∈K,f z=0)
    (hDensity:Tendsto (fun r:ℝ=>volume (K∩closedBall x r)/volume (closedBall x r))
      (𝓝[>] (0:ℝ)) (𝓝 1))
    {L:ℂ→L[ℝ]ℂ}(hf:HasFDerivAt f L x):L=0:=by
  ext v
  change L v=0
  apply norm_eq_zero.1
  have hB:∀ε:ℝ,0<ε→‖L v‖≤ε*(‖v‖+ε)+‖L‖*ε:=by
    intro ε hε
    have B₁:∀ᶠ r in 𝓝[>] (0:ℝ),(K∩({x}+r•closedBall v ε)).Nonempty:=
      Measure.eventually_nonempty_inter_smul_of_density_one (volume:Measure ℂ)
        K x hDensity _ measurableSet_closedBall (Metric.measure_closedBall_pos (volume:Measure ℂ) v hε).ne'
    obtain ⟨ρ,hρ,hR⟩:=Metric.mem_nhds_iff.1 (hf.isLittleO.def hε)
    have B₂:∀ᶠ r in 𝓝[>] (0:ℝ),{x}+r•closedBall v ε⊆ball x ρ:=by
      apply nhdsWithin_le_nhds
      exact eventually_singleton_add_smul_subset Metric.isBounded_closedBall (ball_mem_nhds x hρ)
    obtain ⟨r,⟨y,hyK,hy⟩,hrB,hr⟩:=
      (B₁.and (B₂.and self_mem_nhdsWithin)).exists
    obtain ⟨w,hw,hEq⟩:∃w,w∈closedBall v ε∧y=x+r•w:=by
      simp only[mem_smul_set,image_add_left,mem_preimage,singleton_add] at hy
      rcases hy with ⟨w,hw,hy⟩
      exact ⟨w,hw,by simp only[hy,add_neg_cancel_left]⟩
    have hY:y∈ball x ρ:=hrB (by rw[hEq];exact add_mem_add (mem_singleton x) ⟨w,hw,rfl⟩)
    have hError:=hR hY
    change ‖f y-f x-L (y-x)‖≤ε*‖y-x‖ at hError
    rw[hzero y hyK,hzero x hx,sub_self,zero_sub,norm_neg,hEq,add_sub_cancel_left,
      map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hError
    have hLw:‖L w‖≤ε*‖w‖:=by
      apply (mul_le_mul_iff_right₀ hr).1
      calc r*‖L w‖≤ε*(r*‖w‖):=hError
        _=r*(ε*‖w‖):=by ring
    have hwB:‖w-v‖≤ε:=mem_closedBall_iff_norm.1 hw
    have hwN:‖w‖≤‖v‖+ε:=by
      have he:=norm_add_le v (w-v)
      rw[show v+(w-v)=w by ring] at he
      linarith
    calc
      ‖L v‖ = ‖L w+L (v-w)‖:=by rw[←map_add,show w+(v-w)=v by ring]
      _≤‖L w‖+‖L (v-w)‖:=norm_add_le _ _
      _≤ε*(‖v‖+ε)+‖L‖*ε:=by
        apply add_le_add
        · exact hLw.trans (mul_le_mul_of_nonneg_left hwN hε.le)
        · have he:=L.le_opNorm (v-w)
          exact he.trans (mul_le_mul_of_nonneg_left (by simpa[norm_sub_rev] using hwB) (norm_nonneg _))
  have ht:Tendsto (fun ε:ℝ=>ε*(‖v‖+ε)+‖L‖*ε) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h:Continuous (fun ε:ℝ=>ε*(‖v‖+ε)+‖L‖*ε):=by fun_prop
    simpa using (h.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hB ε hε)) (norm_nonneg _)

/-- Equality on the actual measurable fill implies equality of
the two real derivatives a.e. on that same fill. -/
theorem actual_fill_derivative_agree_ae {K:Set ℂ}(hK:MeasurableSet K)
    {F H:ℂ→ℂ}(hEq:EqOn F H K)
    (hF:∀ᵐ z:ℂ,DifferentiableAt ℝ F z)(hH:∀ᵐ z:ℂ,DifferentiableAt ℝ H z):
    ∀ᵐ z:ℂ,z∈K→fderiv ℝ F z=fderiv ℝ H z:=by
  have hFD:∀ᵐ z∂volume.restrict K,DifferentiableAt ℝ F z:=
    ae_restrict_of_ae hF
  have hHD:∀ᵐ z∂volume.restrict K,DifferentiableAt ℝ H z:=
    ae_restrict_of_ae hH
  have hA:∀ᵐ z∂volume.restrict K,fderiv ℝ F z=fderiv ℝ H z:=by
    filter_upwards[Besicovitch.ae_tendsto_measure_inter_div (volume:Measure ℂ) K,
      ae_restrict_mem hK,hFD,hHD] with z hz hzk hf hh
    have he: fderiv ℝ F z-fderiv ℝ H z=0:=
      actual_density_zero_derivative hzk (fun w hw=>sub_eq_zero.2 (hEq hw)) hz
        (hf.hasFDerivAt.sub hh.hasFDerivAt)
    exact sub_eq_zero.1 he
  exact (ae_restrict_iff' hK).1 hA

/-- Global QC gluing equal to the actual hybrid map on K and
conformal on the whole external complement is globally affine.
A merely local normalized conformal conjugacy is insufficient. -/
theorem actual_hybrid_external_glued_affine
    {K:Set ℂ}(hK:IsCompact K){F H:ℂ≃ₜℂ}{β γ:BeltramiCoeff}
    (hF:IsQCAnalytic F β)(hH:IsQCAnalytic H γ)
    (hEq:EqOn F H K)
    (hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hExterior:DifferentiableOn ℂ F Kᶜ):
    ∃lam:ℂ,lam≠0∧∀z,F z=lam*z+F 0:=by
  have hDer:=actual_fill_derivative_agree_ae hK.isClosed.measurableSet hEq
    hF.ae_differentiableAt hH.ae_differentiableAt
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℂ F z:=by
    filter_upwards[hDer,hHybrid,hF.ae_differentiableAt] with z he hh hf
    by_cases hz:z∈K
    · have h0:RigidityBeltrami.dzbar F z=0:=by
        unfold RigidityBeltrami.dzbar
        rw[he hz]
        exact dzbar_eq_zero_of_differentiableAt_complex (hh hz)
      exact differentiableAt_complex_of_dzbar_zero hf h0
    · exact hExterior.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds hz)
  have hHol:Differentiable ℂ F:=by
    intro z
    exact (holomorphicOn_of_weakGradient_ae_complex isOpen_univ F.continuous.continuousOn
      (qc_weakActualGradient hF) (hAE.mono fun z hz _=>hz)).differentiableAt (by simp)
  have hAff:=GeneralMultibrot.EntireInjectiveAffine.entire_injective_affine hHol F.injective
  have hLam:deriv F 0≠0:=fun he=>one_ne_zero (F.injective (by rw [hAff 1, he, zero_mul, zero_add]))
  exact ⟨deriv F 0,hLam,hAff⟩

/-- If the global glued conformal map fixes the critical origin
and a second actual nonzero marked point, it is literally identity,
and conjugacy becomes literal equality of return germs. -/
theorem actual_marked_glued_identity {K:Set ℂ}(hK:IsCompact K)
    {F H:ℂ≃ₜℂ}{β γ:BeltramiCoeff}
    (hF:IsQCAnalytic F β)(hH:IsQCAnalytic H γ)
    (hEq:EqOn F H K)
    (hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hExterior:DifferentiableOn ℂ F Kᶜ)(hF0:F 0=0)
    {m:ℂ}(hm:m≠0)(hMark:F m=m):∀z,F z=z:=by
  obtain ⟨lam,hLam,hA⟩:=actual_hybrid_external_glued_affine hK hF hH hEq hHybrid hExterior
  have he:lam*m=1*m:=by
    simpa only [hF0, add_zero, one_mul] using (hA m).symm.trans hMark
  have hOne:lam=1:=mul_right_cancel₀ hm he
  intro z;rw[hA,hF0,hOne,one_mul,add_zero]

end GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
