/- Local C1 recovery from the actual complex gradient, and a compact
radial seal that can be inserted into the second Stokes identity.
No annular area premise. -/
module
public import GeneralMultibrot.ActualDiskPunctureCurvature
public import GeneralMultibrot.ActualRadialOuterCutoff

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ComplexConjugate ContDiff
namespace GeneralMultibrot.ActualCompactGradientStokes
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.ActualRadialOuterCutoff
set_option maxHeartbeats 3000000

theorem gradient_tsupport_subset (v:ℂ→ℝ):tsupport (W v)⊆tsupport v:=by
  apply closure_minimal _ (isClosed_tsupport v)
  intro z hz
  by_contra h
  have he:v=ᶠ[𝓝 z] fun _=>0:=by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz (by rw [W_congr he,W_const])

theorem gradient_conj_tsupport_subset (v:ℂ→ℝ):tsupport (fun z=>conj (W v z))⊆tsupport v:=by
  apply closure_minimal _ (isClosed_tsupport v)
  intro z hz
  apply gradient_tsupport_subset v
  apply subset_closure
  exact fun h=>hz (by simp [h])

theorem recover_gradient (v:ℂ→ℝ)(z:ℂ):
    fderiv ℝ v z=(W v z).re • Complex.reCLM-(W v z).im • Complex.imCLM:=by
  ext w
  rw [fderiv_split (fderiv ℝ v z) w]
  simp [W,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem cdOne_from_gradient {Y:Set ℂ}(hY:IsOpen Y){v:ℂ→ℝ}
    (hd:∀z∈Y,DifferentiableAt ℝ v z)(hW:ContinuousOn (W v) Y):ContDiffOn ℝ 1 v Y:=by
  rw [show (1:ℕ∞ω)=0+1 by rfl,contDiffOn_succ_iff_fderiv_of_isOpen hY]
  refine ⟨fun z hz=>(hd z hz).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have hEq: fderiv ℝ v=fun z=>(W v z).re • Complex.reCLM-(W v z).im • Complex.imCLM:=funext (recover_gradient v)
  rw [hEq]
  exact ((Complex.continuous_re.continuousOn.comp hW (mapsTo_univ _ _)).smul continuousOn_const).sub
    ((Complex.continuous_im.continuousOn.comp hW (mapsTo_univ _ _)).smul continuousOn_const)

theorem u_cd_on (Q:Finset ℂ):ContDiffOn ℝ 1 (u Q) (X Q):=
  cdOne_from_gradient (X_open Q) (fun z hz=>u_diff Q hz)
    (fun z hz=>(W_u_cd Q hz).continuousAt.continuousWithinAt)

theorem gradient_cd_of_cdTwo {v:ℂ→ℝ}(h:ContDiff ℝ 2 v):ContDiff ℝ 1 (W v):=by
  have hd:ContDiff ℝ 1 (fderiv ℝ v):=h.fderiv_right (by norm_num)
  unfold W
  have h1:ContDiff ℝ 1 (fun z:ℂ=>((fderiv ℝ v z 1:ℝ):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)
  have h2:ContDiff ℝ 1 (fun z:ℂ=>((fderiv ℝ v z I:ℝ):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)
  exact h1.sub (contDiff_const.mul h2)

/-- Closed radial strip support of the outer cutoff gradient itself
is sharper than its physical disk support. -/
theorem outer_gradient_support (S:Shell):
    tsupport (fun z=>conj (W S.physical z))⊆{z:ℂ|S.a≤‖z‖∧‖z‖≤S.c+S.e}:=by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  change S.a≤‖z‖∧‖z‖≤S.c+S.e
  constructor
  · by_contra! h
    apply hz
    change conj (W S.physical z)=0
    rw [S.W_physical,step_zero S.b_pos h.le,
      step_zero S.e_pos (by linarith [S.gap,S.b_pos]),sub_self,zero_div]
    simp
  · by_contra! h
    apply hz
    change conj (W S.physical z)=0
    rw [S.W_physical,step_one S.e_pos h.le,
      step_one S.b_pos (by linarith [S.gap,S.e_pos]),sub_self,zero_div]
    simp

theorem outer_gradient_zero_outside (S:Shell){z:ℂ}
    (hz:¬(S.a≤‖z‖∧‖z‖≤S.c+S.e)):W S.physical z=0:=by
  by_contra h
  exact hz (outer_gradient_support S (subset_closure (show z∈Function.support (fun z=>conj (W S.physical z)) from
    fun h0=>h (by simpa using congrArg conj h0))))

def radialSeal (a b c e:ℝ)(z:ℂ):ℝ:=step a b ‖z‖*(1-step c e ‖z‖)

theorem seal_range (a b c e:ℝ)(z:ℂ):0≤radialSeal a b c e z∧radialSeal a b c e z≤1:=by
  have hP:=step_mem a b ‖z‖
  have hQ:=step_mem c e ‖z‖
  unfold radialSeal
  exact ⟨mul_nonneg hP.1 (sub_nonneg.mpr hQ.2),
    (mul_le_mul_of_nonneg_right hP.2 (sub_nonneg.mpr hQ.2)).trans (by simp;linarith [hQ.1])⟩

theorem seal_eq_one {a b c e:ℝ}(hb:0<b)(he:0<e){z:ℂ}
    (h1:a+b≤‖z‖)(h2:‖z‖≤c):radialSeal a b c e z=1:=by
  rw [radialSeal,step_one hb h1,step_zero he h2]
  norm_num

theorem seal_cd {a b c e:ℝ}(ha:0<a)(hb:0<b):ContDiff ℝ 2 (radialSeal a b c e):=by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z=0
  · have he:radialSeal a b c e=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [ball_mem_nhds z ha] with w hw
      rw [hz,mem_ball_zero_iff] at hw
      simp [radialSeal,step_zero hb hw.le]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have h1:ContDiffAt ℝ 2 (fun z:ℂ=>‖z‖) z:=contDiffAt_id.norm ℝ hz
    exact ((step_cd a b).contDiffAt.comp z h1).mul
      (contDiffAt_const.sub ((step_cd c e).contDiffAt.comp z h1))

theorem seal_support {a b c e:ℝ}(hb:0<b)(he:0<e):
    tsupport (radialSeal a b c e)⊆{z:ℂ|a≤‖z‖∧‖z‖≤c+e}:=by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  change a≤‖z‖∧‖z‖≤c+e
  constructor
  · by_contra! h
    exact hz (by simp [radialSeal,step_zero hb h.le])
  · by_contra! h
    exact hz (by simp [radialSeal,step_one he h.le])

theorem finite_norm_bound_below (Q:Finset ℂ){R:ℝ}(hR:0<R)(h:∀q∈Q,‖q‖<R):
    ∃r:ℝ,0<r∧r<R∧∀q∈Q,‖q‖<r:=by
  classical
  induction Q using Finset.induction_on with
  | empty=>exact ⟨R/2,by positivity,by linarith,by simp⟩
  | @insert q Q hnot ih=>
      have hq:=h q (Finset.mem_insert_self _ _)
      obtain ⟨r,hr,hrR,hQ⟩:=ih (fun x hx=>h x (Finset.mem_insert_of_mem hx))
      refine ⟨max r ((R+‖q‖)/2),hr.trans_le (le_max_left _ _),
        max_lt hrR (by linarith),?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl|hh
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact (hQ x hh).trans_le (le_max_left _ _)

/-- A genuine compact smooth seal equal to one on a neighborhood
of the whole outer test-shell, and supported in the punctured disk. -/
theorem actual_shell_seal (Q:Finset ℂ)(S:Shell)(hQ:∀q∈Q,‖q‖<S.a):
    ∃A:ℂ→ℝ,ContDiff ℝ 2 A∧HasCompactSupport A∧tsupport A⊆X Q∧
      (∀z,0≤A z∧A z≤1)∧
      (∀z,S.a≤‖z‖→‖z‖≤S.c+S.e→A=ᶠ[𝓝 z] fun _=>1):=by
  obtain ⟨a,ha,haS,hQr⟩:=finite_norm_bound_below Q S.a_pos hQ
  let b:ℝ:=(S.a-a)/2
  let c:ℝ:=(1+(S.c+S.e))/2
  let e:ℝ:=(1-c)/2
  have hb:0<b:=by dsimp [b];linarith
  have hab:a+b<S.a:=by dsimp [b];linarith
  have hc:S.c+S.e<c:=by dsimp [c];linarith [S.outer]
  have hc1:c<1:=by dsimp [c];linarith [S.outer]
  have he:0<e:=by dsimp [e];linarith
  have hce:c+e<1:=by dsimp [e];linarith
  let A:=radialSeal a b c e
  have hs:=seal_support (a:=a) (c:=c) hb he
  have hS:tsupport A⊆X Q:=by
    intro z hz
    obtain ⟨h1,h2⟩:=hs hz
    exact ⟨mem_ball_zero_iff.2 (h2.trans_lt hce),
      fun h=>not_lt_of_ge h1 (hQr z h)⟩
  have hC:HasCompactSupport A:=(isCompact_closedBall (0:ℂ) (c+e)).of_isClosed_subset
    (isClosed_tsupport _) (fun z hz=>mem_closedBall_zero_iff.2 (hs hz).2)
  refine ⟨A,seal_cd ha hb,hC,hS,seal_range a b c e,?_⟩
  intro z hz hz'
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hab.trans_le hz),
    (isOpen_lt continuous_norm continuous_const).mem_nhds (hz'.trans_lt hc)] with y hy hy'
  exact seal_eq_one hb he hy.le hy'.le

theorem sealed_u_cd (Q:Finset ℂ){A:ℂ→ℝ}(hA:ContDiff ℝ 1 A)(hS:tsupport A⊆X Q):
    ContDiff ℝ 1 (fun z=>A z*u Q z):=by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z∈X Q
  · exact hA.contDiffAt.mul ((u_cd_on Q z hz).contDiffAt ((X_open Q).mem_nhds hz))
  · have he:(fun z=>A z*u Q z)=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds (fun h=>hz (hS h))] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

end GeneralMultibrot.ActualCompactGradientStokes
