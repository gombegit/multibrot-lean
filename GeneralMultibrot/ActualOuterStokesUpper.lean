/- Actual outer boundary contribution to the puncture-area Stokes
identity. Only nonnegative log density ratio and its uniform vanishing
are needed. The negative inner step is discarded, avoiding any boundary
gradient assumption. -/
module
public import GeneralMultibrot.ActualCompactGradientStokes

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.ActualOuterStokesUpper
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.ActualRadialOuterCutoff
open GeneralMultibrot.ActualCompactGradientStokes
set_option maxHeartbeats 3000000

theorem compact_gradient_pair_integrable {Y:Set ℂ}(hY:IsOpen Y){v:ℂ→ℝ}
    (hv:ContDiff ℝ 1 v)(hC:HasCompactSupport v)
    {F:ℂ→ℂ}(hF:ContinuousOn F Y)
    (hS:tsupport (fun z=>conj (W v z))⊆Y):
    Integrable (fun z=>conj (W v z)*F z):=
  int_mul hY (Complex.continuous_conj.comp (cont_W hv)) hF
    (hC.mono' (subset_closure.trans (gradient_conj_tsupport_subset v))) hS

/-- Outer gradient pairing bounded by the actual small log-density
ratio on the outer step. No cusp or area theorem is assumed. -/
theorem actual_outer_stokes_upper (Q:Finset ℂ)(S:Shell)
    (hQ:∀q∈Q,‖q‖<S.a) {ε:ℝ}(he:0≤ε)
    (hSmall:∀z:ℂ,S.c≤‖z‖→‖z‖≤S.c+S.e→u Q z≤ε):
    Integrable (fun z=>conj (W S.physical z)*W (u Q) z)∧
    -(∫z,conj (W S.physical z)*W (u Q) z).re≤ε*2*Real.pi/S.mass:=by
  obtain ⟨A,hA,hAC,hAS,hAr,hAo⟩:=actual_shell_seal Q S hQ
  let v:ℂ→ℝ:=fun z=>A z*u Q z
  have hv:ContDiff ℝ 1 v:=sealed_u_cd Q (hA.of_le one_le_two) hAS
  have hC:HasCompactSupport v:=hAC.mul_right
  have hWS:tsupport (fun z=>conj (W S.physical z))⊆X Q:=by
    intro z hz
    obtain ⟨h1,h2⟩:=outer_gradient_support S hz
    exact ⟨mem_ball_zero_iff.2 (h2.trans_lt S.outer),
      fun h=>not_lt_of_ge h1 (hQ z h)⟩
  have hF:ContinuousOn (W (u Q)) (X Q):=fun z hz=>
    (W_u_cd Q hz).continuousAt.continuousWithinAt
  have hPC:HasCompactSupport S.physical:=(isCompact_closedBall (0:ℂ) (S.c+S.e)).of_isClosed_subset
    (isClosed_tsupport _) S.physical_supp
  have hIO:=compact_gradient_pair_integrable (X_open Q) (S.physical_cd.of_le one_le_two) hPC hF hWS
  refine ⟨hIO,?_⟩
  have hGrad:ContDiff ℝ 1 (W S.physical):=gradient_cd_of_cdTwo S.physical_cd
  have hSt:=by_parts isOpen_univ hv hC (subset_univ _) (fun z _=>hGrad.contDiffAt)
  have hEq:∀z,(v z:ℂ)*(fderiv ℝ (W S.physical) z 1+
      I*fderiv ℝ (W S.physical) z I)=
      ((v z*((kernel S.c S.e z-kernel S.a S.b z)/S.mass):ℝ):ℂ):=by
    intro z
    rw [S.laplacian_physical]
    exact (Complex.ofReal_mul _ _).symm
  simp_rw [hEq] at hSt
  rw [integral_complex_ofReal] at hSt
  have hIAdj:Integrable (fun z=>conj (W v z)*W S.physical z):=
    compact_gradient_pair_integrable isOpen_univ hv hC hGrad.continuous.continuousOn (subset_univ _)
  have hRe:=congrArg Complex.re hSt
  rw [Complex.ofReal_re,Complex.neg_re] at hRe
  have hAdjRe:(∫z,conj (W v z)*W S.physical z).re=∫z,(conj (W v z)*W S.physical z).re:=(integral_re hIAdj).symm
  rw [hAdjRe] at hRe
  have hSwap:∀z,(conj (W v z)*W S.physical z).re=
      (conj (W S.physical z)*W (u Q) z).re:=by
    intro z
    by_cases hz:S.a≤‖z‖∧‖z‖≤S.c+S.e
    · have heq:v=ᶠ[𝓝 z] u Q:=by
        filter_upwards [hAo z hz.1 hz.2] with y hy
        simp [v,hy]
      rw [W_congr heq]
      simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    · rw [outer_gradient_zero_outside S hz,map_zero,zero_mul,mul_zero]
  simp_rw [hSwap] at hRe
  have hIoRe:(∫z,(conj (W S.physical z)*W (u Q) z).re)=(∫z,conj (W S.physical z)*W (u Q) z).re:=integral_re hIO
  rw [hIoRe] at hRe
  rw [←hRe]
  have hvNonneg:∀z,0≤v z:=by
    intro z
    by_cases hz:z∈tsupport A
    · exact mul_nonneg (hAr z).1 (u_nonneg Q (hAS hz))
    · dsimp [v];rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hIntL:Integrable (fun z=>v z*((kernel S.c S.e z-kernel S.a S.b z)/S.mass)):=by
    have hK:Continuous (fun z=>(kernel S.c S.e z-kernel S.a S.b z)/S.mass):=
      ((kernel_continuous S.c_pos S.e_pos).sub (kernel_continuous S.a_pos S.b_pos)).div_const S.mass
    exact (hv.continuous.mul hK).integrable_of_hasCompactSupport hC.mul_right
  obtain ⟨hIK,hMass⟩:=kernel_integral S.c_pos S.e_pos
  have hLe:∀z,v z*((kernel S.c S.e z-kernel S.a S.b z)/S.mass)≤
      (ε/S.mass)*kernel S.c S.e z:=by
    intro z
    have h1:0≤kernel S.c S.e z:=kernel_nonneg S.e_pos _
    have h2:0≤kernel S.a S.b z:=kernel_nonneg S.b_pos _
    have h3: v z*(kernel S.c S.e z-kernel S.a S.b z)≤v z*kernel S.c S.e z:=
      mul_le_mul_of_nonneg_left (sub_le_self _ h2) (hvNonneg z)
    have h4:v z*kernel S.c S.e z≤ε*kernel S.c S.e z:=by
      by_cases hZ:kernel S.c S.e z=0
      · simp [hZ]
      · have hz1:S.c≤‖z‖:=by
          by_contra! h;exact hZ (kernel_vanish S.e_pos (Or.inl h))
        have hz2:‖z‖≤S.c+S.e:=by
          by_contra! h;exact hZ (kernel_vanish S.e_pos (Or.inr h))
        have ha:A z=1:=(hAo z (by linarith [S.gap,S.b_pos,hz1]) hz2).self_of_nhds
        have hvu:v z=u Q z:=by simp [v,ha]
        rw [hvu]
        exact mul_le_mul_of_nonneg_right (hSmall z hz1 hz2) h1
    have h5:=div_le_div_of_nonneg_right (h3.trans h4) S.mass_pos.le
    convert h5 using 1 <;> ring
  have hI:=integral_mono hIntL (hIK.const_mul (ε/S.mass)) hLe
  rw [integral_const_mul,hMass] at hI
  convert hI using 1 <;> ring

end GeneralMultibrot.ActualOuterStokesUpper
