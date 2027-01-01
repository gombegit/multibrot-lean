/-
Private general-degree Multibrot. Exact genuine log-cone
differential. The central collar is analytic; the affine
log-radial tails have real horizontal derivative 1 and
vertical derivative I*F'(boundary point). Thus their
Wirtinger coefficients are (1+F')/2 and (1-F')/2. Positive
angular derivative is precisely Re(F')>0, ensuring orientation
and strict QC distortion. These are actual derivatives of
the explicitly sewn map, not assumed Jacobian inequalities.
-/
module
public import GeneralMultibrot.ActualLogCollarConeHomeomorph
public import GeneralMultibrot.RigidityBeltrami

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.RigidityBeltrami
set_option maxHeartbeats 1500000

/-- One actual log-radial cone, with prescribed analytic trace. -/
def cone (c:ℝ)(F:ℂ→ℂ)(z:ℂ):ℂ:=F (pt c z.im)+(z.re-c:ℝ)

theorem cone_wirtinger {c:ℝ}{F:ℂ→ℂ}{z J:ℂ}
    (hF:HasDerivAt F J (pt c z.im)):
    DifferentiableAt ℝ (cone c F) z∧
    dz (cone c F) z=(1+J)/2∧dzbar (cone c F) z=(1-J)/2∧
    fderiv ℝ (cone c F) z 1=1∧fderiv ℝ (cone c F) z I=J*I := by
  let H:=cone c F
  have hp:DifferentiableAt ℝ (fun w:ℂ=>pt c w.im) z := by
    unfold pt
    exact (Complex.ofRealCLM.differentiableAt.comp z Complex.imCLM.differentiableAt |>.mul_const I).const_add _
  have hq:DifferentiableAt ℝ (fun w:ℂ=>((w.re-c:ℝ):ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (Complex.reCLM.differentiableAt.sub_const c)
  have hD:DifferentiableAt ℝ H z := (hF.differentiableAt.restrictScalars ℝ |>.comp z hp).add hq
  have hL:HasDerivAt (fun t:ℝ=>z+(t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).const_add z
  have hLI:HasDerivAt (fun t:ℝ=>z+(t:ℂ)*I) I 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).mul_const I).const_add z
  have hHorizontal:HasDerivAt (fun t:ℝ=>H (z+(t:ℂ))) 1 0 := by
    have he:(fun t:ℝ=>H (z+(t:ℂ)))=fun t:ℝ=>H z+(t:ℂ):=by
      funext t
      simp [H,cone,Complex.ofReal_sub,Complex.ofReal_add] <;> ring
    rw [he]
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).const_add (H z)
  have hVertical:HasDerivAt (fun t:ℝ=>H (z+(t:ℂ)*I)) (J*I) 0 := by
    have he:(fun t:ℝ=>H (z+(t:ℂ)*I))=
        fun t:ℝ=>F (pt c z.im+(t:ℂ)*I)+(z.re-c:ℝ):=by
      funext t
      simp only [H,cone,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
        zero_sub,sub_zero,add_zero,zero_add]
      congr 2
      unfold pt;push_cast;ring
    rw [he]
    have hLt:HasDerivAt (fun t:ℝ=>pt c z.im+(t:ℂ)*I) I 0:=by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).mul_const I).const_add (pt c z.im)
    have hF':HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ J).restrictScalars ℝ)
      (pt c z.im+(0:ℂ)*I):=by simpa using hF.hasFDerivAt.restrictScalars ℝ
    have hC:=HasFDerivAt.comp_hasDerivAt (l:=F) (f:=fun t:ℝ=>pt c z.im+(t:ℂ)*I) (0:ℝ) hF' hLt
    simpa [mul_comm] using hC.add_const ((z.re-c:ℝ):ℂ)
  have hD1:fderiv ℝ H z 1=1:=by
    have hD':HasFDerivAt H (fderiv ℝ H z) (z+(0:ℂ)):=by simpa using hD.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (l:=H) (f:=fun t:ℝ=>z+(t:ℂ)) (0:ℝ) hD' hL).unique hHorizontal
  have hDI:fderiv ℝ H z I=J*I:=by
    have hD':HasFDerivAt H (fderiv ℝ H z) (z+(0:ℂ)*I):=by simpa using hD.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (l:=H) (f:=fun t:ℝ=>z+(t:ℂ)*I) (0:ℝ) hD' hLI).unique hVertical
  have hi:I*(J*I)=-J:=by
    calc I*(J*I)=J*I^2:=by ring
      _=-J:=by rw [I_sq];ring
  refine ⟨hD,?_,?_,hD1,hDI⟩
  · change (1/2:ℂ)*(fderiv ℝ H z 1-I*fderiv ℝ H z I)=(1+J)/2
    rw [hD1,hDI,hi]
    ring
  · change (1/2:ℂ)*(fderiv ℝ H z 1+I*fderiv ℝ H z I)=(1-J)/2
    rw [hD1,hDI,hi]
    ring

/-- Strict genuine cone distortion, degree-neutral. -/
theorem cone_distortion_positive {c:ℝ}{F:ℂ→ℂ}{z J:ℂ}
    (hF:HasDerivAt F J (pt c z.im)) (hJ:0<J.re) :
    DifferentiableAt ℝ (cone c F) z∧dz (cone c F) z≠0∧
      ‖dzbar (cone c F) z‖<‖dz (cone c F) z‖ := by
  obtain ⟨hd,hR,hL,_,_⟩:=cone_wirtinger hF
  have he:‖dz (cone c F) z‖^2-‖dzbar (cone c F) z‖^2=J.re:=by
    rw [hR,hL,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] <;> ring
  have hlt:‖dzbar (cone c F) z‖<‖dz (cone c F) z‖:=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith [he,hJ])
  exact ⟨hd,norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt),hlt⟩

/-- Exact operator norm bound on the genuine log-cone
derivative, using its real basis values 1 and J*I. -/
theorem cone_derivative_norm_le {c:ℝ}{F:ℂ→ℂ}{z J:ℂ}
    (hF:HasDerivAt F J (pt c z.im)) :
    ‖fderiv ℝ (cone c F) z‖≤1+‖J‖ := by
  obtain ⟨_,_,_,hD1,hDI⟩:=cone_wirtinger hF
  let D:=fderiv ℝ (cone c F) z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hw:w=w.re • (1:ℂ)+w.im • I:=by apply Complex.ext <;> simp
  have hE:D w=w.re • (1:ℂ)+w.im • (J*I):=by
    conv_lhs=>rw [hw]
    rw [map_add,map_smul,map_smul]
    change _=_
    rw [show D 1=1 from hD1,show D I=J*I from hDI]
  rw [hE]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,norm_one,norm_mul,norm_I,mul_one]
  calc |w.re| + |w.im| * ‖J‖ ≤ ‖w‖+‖w‖*‖J‖ :=
    add_le_add (Complex.abs_re_le_norm w) (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (norm_nonneg _))
    _=_:=by ring

end GeneralMultibrot.ActualLogCollarCone
