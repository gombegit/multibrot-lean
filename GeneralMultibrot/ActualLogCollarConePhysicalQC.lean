/-
Private general-degree Multibrot. Genuine quasiconformal
physical plane map filling an actually injective normalized
analytic annular collar by the explicit logarithmic cones.
The real norm derivative bound of the log-cone descends
through actual noncritical exponential/log maps. The precise
Wirtinger ratio is retained under holomorphic pre- and
post-composition. Finite seam ACL supplies the analytic QC
map, including the filled origin. No abstract welding
axiom or globally injective physical projection assumed.
-/
module
public import GeneralMultibrot.ActualLogCollarConeUniform
public import GeneralMultibrot.ActualFiniteCircularSeams
public import GeneralMultibrot.ActualFiniteCircularLipschitz

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
noncomputable section
namespace GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
open GeneralMultibrot.ActualFiniteCircularSeams
set_option maxHeartbeats 2000000

lemma real_deriv_norm_complex {f:ℂ→ℂ}{z:ℂ}(h:DifferentiableAt ℂ f z):
    ‖fderiv ℝ f z‖=‖deriv f z‖:=by
  rw [h.hasFDerivAt.restrictScalars ℝ |>.fderiv,ContinuousLinearMap.norm_restrictScalars,
    ←norm_deriv_eq_norm_fderiv]

/-- The true physical descent of the log-cone is a globally
analytic QC homeomorphism matching the entire given closed
annular collar, with no exceptional nonzero seam hidden. -/
theorem LogCollar.actual_physical_log_cone_QC {A a b B:ℝ}{F:ℂ→ℂ}
    (C:LogCollar a b F)(hA:A<a)(hB:b<B)
    (hf:DifferentiableOn ℂ F {z:ℂ|z.re∈Ioo A B})
    (hp:∀z,z.re∈Ioo A B→F (z+I)=F z+I)
    (hPos:∀z,z.re∈Icc a b→0<(deriv F z).re) :
    ∃ Ω:ℂ≃ₜℂ,∃ μ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω μ∧Ω 0=0∧
      (∀z,z.re∈Icc a b→Ω (annularExp z)=annularExp (F z)) := by
  let H:=extend a b F
  obtain ⟨E,hE⟩:=C.actual_global_log_collar_homeomorph
  obtain ⟨D,hD,hde⟩:=C.extend_real_displacement_bounded
  have hEper(z:ℂ):E (z+I)=E z+I:=by simp only [hE,C.extend_period]
  obtain ⟨Ω,hΩ,hΩ0⟩:=actual_global_annular_homeomorph E hEper (fun z=>by rw [hE];exact hde z)
  have hExp(z:ℂ):Ω (annularExp z)=annularExp (H z):=by rw [hΩ,hE]
  obtain ⟨M,hM,k,hk,hDiff⟩:=C.actual_logCone_uniform_derivative hA hB hf hp hPos
  let S:Finset ℝ:={0,Real.exp (2*Real.pi*a),Real.exp (2*Real.pi*b)}
  let K:NNReal:=⟨M*Real.exp (2*Real.pi*D),by positivity⟩
  have hPhysical (w:ℂ) (hw:‖w‖∉S):DifferentiableAt ℝ Ω w∧
      ‖fderiv ℝ Ω w‖≤(K:ℝ)∧dz Ω w≠0∧‖dzbar Ω w‖≤k*‖dz Ω w‖ := by
    have hw0:w≠0:=by intro he;apply hw;rw [he,norm_zero];simp [S]
    let z:=normalizedLog w
    have hzExp:annularExp z=w:=annularExp_normalizedLog hw0
    have hza:z.re≠a:=by
      intro he;apply hw
      rw [←hzExp,annular_exp_norm,he]
      simp [S]
    have hzb:z.re≠b:=by
      intro he;apply hw
      rw [←hzExp,annular_exp_norm,he]
      simp [S]
    obtain ⟨hHz,hHM,hHn,hHK⟩:=hDiff z hza hzb
    have hPA:AnalyticAt ℂ annularExp z:=by unfold annularExp;fun_prop
    have hPd:HasDerivAt annularExp (deriv annularExp z) z:=(annularExp_deriv z).differentiableAt.hasDerivAt
    obtain ⟨L,hL,hL0,hLder,_,hLright⟩:=exists_local_inverse hPA hzExp hPd (annularExp_deriv_ne z)
    let qLoc : ℂ→ℂ := fun u => annularExp (H (L u))
    have hGeq : qLoc =ᶠ[𝓝 w] Ω := by
      filter_upwards [hLright] with u hu
      change annularExp (H (L u))=Ω u
      exact (hExp (L u)).symm.trans (congrArg Ω hu)
    have hP':DifferentiableAt ℂ annularExp (H (L w)):=(annularExp_deriv _).differentiableAt
    have hL':DifferentiableAt ℂ L w:=hL.differentiableAt
    have hH':DifferentiableAt ℝ H (L w):=hL0.symm ▸ hHz
    have hComp:DifferentiableAt ℝ (annularExp ∘ (H ∘ L)) w:=(hP'.restrictScalars ℝ).comp w (hH'.comp w (hL'.restrictScalars ℝ))
    have hGd:DifferentiableAt ℝ qLoc w:=hComp
    have hEqD:fderiv ℝ Ω w=fderiv ℝ qLoc w:=hGeq.fderiv_eq.symm
    have hEqR:dz Ω w=dz qLoc w:=by unfold dz;rw [hEqD]
    have hEqL:dzbar Ω w=dzbar qLoc w:=by unfold dzbar;rw [hEqD]

    have hHL1 : dz (fun u=>H (L u)) w=dz H (L w)*deriv L w := by
      have hh:=wirtinger_comp (F:=H) (G:=L) hH' (hL'.restrictScalars ℝ)
      simpa only [dz_eq_deriv_of_differentiableAt_complex hL',
        dzbar_eq_zero_of_differentiableAt_complex hL',map_zero,mul_zero,zero_mul,add_zero,zero_add] using hh.1
    have hHL2 : dzbar (fun u=>H (L u)) w=dzbar H (L w)*conj (deriv L w) := by
      have hh:=wirtinger_comp (F:=H) (G:=L) hH' (hL'.restrictScalars ℝ)
      simpa only [dz_eq_deriv_of_differentiableAt_complex hL',
        dzbar_eq_zero_of_differentiableAt_complex hL',map_zero,mul_zero,zero_mul,add_zero,zero_add] using hh.2
    have hPH1 : dz qLoc w=deriv annularExp (H (L w))*(dz H (L w)*deriv L w) := by
      have hh:=wirtinger_comp (F:=annularExp) (G:=fun u=>H (L u)) (hP'.restrictScalars ℝ) (hH'.comp w (hL'.restrictScalars ℝ))
      simpa only [qLoc,Function.comp_apply,dz_eq_deriv_of_differentiableAt_complex hP',
        dzbar_eq_zero_of_differentiableAt_complex hP',hHL1,hHL2,zero_mul,add_zero,zero_add] using hh.1
    have hPH2 : dzbar qLoc w=deriv annularExp (H (L w))*(dzbar H (L w)*conj (deriv L w)) := by
      have hh:=wirtinger_comp (F:=annularExp) (G:=fun u=>H (L u)) (hP'.restrictScalars ℝ) (hH'.comp w (hL'.restrictScalars ℝ))
      simpa only [qLoc,Function.comp_apply,dz_eq_deriv_of_differentiableAt_complex hP',
        dzbar_eq_zero_of_differentiableAt_complex hP',hHL1,hHL2,zero_mul,add_zero,zero_add] using hh.2
    have hGnorm:‖fderiv ℝ qLoc w‖≤‖deriv annularExp (H (L w))‖*
        (‖fderiv ℝ H (L w)‖*‖deriv L w‖):=by
      have hComp:=((hP'.restrictScalars ℝ).hasFDerivAt.comp w
        (hH'.hasFDerivAt.comp w (hL'.restrictScalars ℝ).hasFDerivAt)).fderiv
      change fderiv ℝ qLoc w = (fderiv ℝ annularExp (H (L w))).comp ((fderiv ℝ H (L w)).comp (fderiv ℝ L w)) at hComp
      rw [hComp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) |>.trans ?_
      rw [real_deriv_norm_complex hP',real_deriv_norm_complex hL']
    have hScale:(‖(2*(Real.pi:ℂ))‖:ℝ)>0:=by
      apply norm_pos_iff.mpr
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have hW:0<‖w‖:=norm_pos_iff.mpr hw0
    have hPnorm:‖deriv annularExp (H (L w))‖=‖(2*(Real.pi:ℂ))‖*‖Ω w‖:=by
      rw [(annularExp_deriv _).deriv,norm_mul,hL0,←hExp,hzExp]
    have hLnorm:‖deriv L w‖=(‖(2*(Real.pi:ℂ))‖*‖w‖)⁻¹:=by
      rw [hLder.deriv,norm_inv,(annularExp_deriv _).deriv,norm_mul,hzExp]
    have hNormBound:‖Ω w‖≤Real.exp (2*Real.pi*D)*‖w‖:=by
      rw [←hzExp,hExp,annular_exp_norm,annular_exp_norm,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left ((le_abs_self ((H z).re-z.re)).trans (hde z)) (show 0≤2*Real.pi by positivity)]
    have hN:‖fderiv ℝ Ω w‖≤(K:ℝ):=by
      rw [hEqD]
      refine hGnorm.trans ?_
      rw [hPnorm,hL0,hLnorm]
      calc
        _≤(‖(2*(Real.pi:ℂ))‖*(Real.exp (2*Real.pi*D)*‖w‖))*
            (M*(‖(2*(Real.pi:ℂ))‖*‖w‖)⁻¹) := by gcongr
        _=M*Real.exp (2*Real.pi*D):=by field_simp [hScale.ne',hW.ne']
        _=_:=rfl
    refine ⟨hGd.congr_of_eventuallyEq hGeq.symm,hN,?_,?_⟩
    · rw [hEqR]
      rw [hPH1]
      have hHnz:dz H (L w)≠0:=by simpa only [hL0] using hHn
      have hLnz:deriv L w≠0:=by rw [hLder.deriv];exact inv_ne_zero (annularExp_deriv_ne z)
      exact mul_ne_zero (annularExp_deriv_ne _) (mul_ne_zero hHnz hLnz)
    · rw [hEqL,hEqR]
      rw [hPH1,hPH2,hL0]
      simp only [norm_mul,Complex.norm_conj]
      calc
        _≤‖deriv annularExp (H z)‖*((k*‖dz H z‖)*‖deriv L w‖):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHK (norm_nonneg _)) (norm_nonneg _)
        _=_:=by ring
  have hLip:=actual_global_lipschitz_off_finite_circles Ω.continuous K S
    (fun w hw=>⟨(hPhysical w hw).1,(hPhysical w hw).2.1⟩)
  obtain ⟨μ,hμ⟩:=actual_qc_of_lipschitz_off_finite_circles Ω.isHomeomorph hLip S hk.1 hk.2
    (fun w hw=>⟨(hPhysical w hw).1,(hPhysical w hw).2.2⟩)
  exact ⟨Ω,μ,hμ,hΩ0,fun z hz=>by
    rw [hExp]
    change annularExp (extend a b F z)=annularExp (F z)
    rw [C.extend_eq hz]⟩

end GeneralMultibrot.ActualLogCollarCone
