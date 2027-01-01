/- True compact test function for a finite punctured disk:
outer normalized cutoff plus the finite disjoint cusp cutoffs.
All supports and real Stokes contributions are physical. -/
module
public import GeneralMultibrot.ActualOuterStokesUpper

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.ActualDiskPunctureFrame
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.UnboundedCuspTheory (lam lam_anti)
open GeneralMultibrot.UnboundedPuncturedArea (S S_cd S_one S_zero psi_mem circle_est tsupport_WS W_sum)
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.ActualRadialOuterCutoff
open GeneralMultibrot.ActualCompactGradientStokes
open GeneralMultibrot.ActualOuterStokesUpper
set_option maxHeartbeats 4000000

def gain (Q:Finset ℂ)(z:ℂ):ℝ:=lam (X Q) z^2-lam D z^2

theorem gain_nonneg (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):0≤gain Q z:=by
  dsimp [gain]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (disk_facts hz.1).1.le
    (lam_anti (X_open Q) (show X Q⊆D from sdiff_subset) hz) 2)

theorem gain_cont (Q:Finset ℂ):ContinuousOn (gain Q) (X Q):=by
  intro z hz
  have h1:=punctured_disk_facts Q hz
  have h2:=disk_facts hz.1
  have hEq:(fun y=> (Real.exp (Real.log (lam (X Q) y)))^2-
      (Real.exp (Real.log (lam D y)))^2)=ᶠ[𝓝 z] gain Q:=by
    filter_upwards [(X_open Q).mem_nhds hz] with y hy
    rw [Real.exp_log (punctured_disk_facts Q hy).1,Real.exp_log (disk_facts hy.1).1]
    rfl
  exact ((h1.2.2.1.continuousAt.rexp.pow 2).sub
    (h2.2.2.1.continuousAt.rexp.pow 2)).congr hEq |>.continuousWithinAt

def phi (Q:Finset ℂ)(T:Shell)(h:ℝ)(z:ℂ):ℝ:=
  T.physical z+∑ q∈Q,S h q z-(Q.card:ℝ)

structure Frame (Q:Finset ℂ)(T:Shell)(h:ℝ):Prop where
  pos:0<h
  sep:∀q∈Q,∀p∈Q,q≠p→4*h≤‖q-p‖
  inner:∀q∈Q,‖q‖+2*h<T.a

namespace Frame
variable {Q:Finset ℂ}{T:Shell}{h:ℝ}(F:Frame Q T h)
include F

theorem near {q z:ℂ}(hq:q∈Q)(hz:‖z-q‖≤2*h):phi Q T h z=S h q z:=by
  classical
  have hElse:∀p∈Q.erase q,S h p z=1:=fun p hp=>S_one F.pos (by
    have h1:=F.sep q hq p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm
    have h2:=norm_sub_le_norm_sub_add_norm_sub q z p
    rw [norm_sub_rev q z] at h2
    linarith)
  have hInner:‖z‖<T.a:=by
    have h3:=norm_sub_le_norm_sub_add_norm_sub z q (0:ℂ)
    simp only [sub_zero] at h3
    linarith [F.inner q hq]
  have hP:T.physical z=1:=T.cut_one hInner.le
  rw [phi,hP,←Finset.add_sum_erase _ _ hq,Finset.sum_congr rfl hElse,
    Finset.sum_const,Finset.card_erase_of_mem hq,nsmul_eq_mul,Nat.cast_sub (Finset.card_pos.2 ⟨q,hq⟩)]
  push_cast
  ring

theorem away {z:ℂ}(hz:∀q∈Q,2*h≤‖z-q‖):phi Q T h z=T.physical z:=by
  rw [phi,Finset.sum_congr rfl (fun q hq=>S_one F.pos (hz q hq)),Finset.sum_const,nsmul_eq_mul]
  ring

theorem range (z:ℂ):0≤phi Q T h z∧phi Q T h z≤1:=by
  by_cases hz:∃q∈Q,‖z-q‖≤2*h
  · obtain ⟨q,hq,hz⟩:=hz
    rw [F.near hq hz]
    exact psi_mem _ _
  · push Not at hz
    rw [F.away (fun q hq=>(hz q hq).le)]
    exact T.cut_range _

theorem cd:ContDiff ℝ 1 (phi Q T h):=
  (((T.physical_cd.of_le one_le_two).add
    (ContDiff.sum fun q _=>(S_cd F.pos q).of_le one_le_two)).sub contDiff_const)

theorem supp:tsupport (phi Q T h)⊆closedBall 0 (T.c+T.e)∩{z:ℂ|∀q∈Q,h≤‖z-q‖}:=by
  have hcl:IsClosed {z:ℂ|∀q∈Q,h≤‖z-q‖}:=by
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _=>isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (fun z hz=>⟨?_,fun q hq=>?_⟩) (isClosed_closedBall.inter hcl)
  · rw [mem_closedBall_zero_iff]
    by_contra! h
    apply hz
    rw [F.away ?_]
    · exact T.cut_zero h.le
    · intro q hq
      have hTri:=norm_sub_le_norm_sub_add_norm_sub z q (0:ℂ)
      simp only [sub_zero] at hTri
      linarith [F.inner q hq,T.gap,T.e_pos,T.b_pos]
  · by_contra! h
    exact hz (by rw [F.near hq (by linarith [F.pos]),S_zero F.pos h.le])

theorem supp_sub:tsupport (phi Q T h)⊆X Q:=by
  intro z hz
  obtain ⟨h1,h2⟩:=F.supp hz
  refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h1).trans_lt T.outer),?_⟩
  intro he
  have H:=h2 z he
  rw [sub_self,norm_zero] at H
  linarith [F.pos]

theorem compact:HasCompactSupport (phi Q T h):=
  (isCompact_closedBall (0:ℂ) (T.c+T.e)).of_isClosed_subset (isClosed_tsupport _)
    (F.supp.trans inter_subset_left)

theorem W_phi (z:ℂ):
    conj (W (phi Q T h) z)=conj (W T.physical z)+∑q∈Q,conj (W (S h q) z):=by
  have hd:∀q,DifferentiableAt ℝ (S h q) z:=fun q=>(S_cd F.pos q).differentiable two_ne_zero z
  have hdSum:DifferentiableAt ℝ (fun t=>∑q∈Q,S h q t) z:=DifferentiableAt.fun_sum fun q _=>hd q
  rw [show phi Q T h=fun t=>T.physical t+(∑q∈Q,S h q t)-(Q.card:ℝ) from rfl,
    W_sub_const,W_add (T.physical_cd.differentiable two_ne_zero z) hdSum,W_sum _ fun q _=>hd q,
    map_add,map_sum]

theorem inner_pair_integrable (q:ℂ)(hq:q∈Q):
    Integrable (fun z=>conj (W (S h q) z)*W (u Q) z):=by
  have hWS:tsupport (fun z=>conj (W (S h q) z))⊆X Q:=by
    intro z hz
    obtain ⟨h1,h2⟩:=tsupport_WS F.pos q hz
    have hTri:=norm_sub_le_norm_sub_add_norm_sub z q (0:ℂ)
    simp only [sub_zero] at hTri
    refine ⟨mem_ball_zero_iff.2 (by linarith [F.inner q hq,T.gap,T.outer,T.b_pos,T.e_pos]),?_⟩
    intro he
    by_cases hEq:z=q
    · rw [hEq,sub_self,norm_zero] at h1
      linarith [F.pos]
    · linarith [F.sep z he q hq hEq,F.pos]
  have hw:Continuous (fun z=>conj (W (S h q) z)):=
    Complex.continuous_conj.comp (cont_W ((S_cd F.pos q).of_le one_le_two))
  have hc:HasCompactSupport (fun z=>conj (W (S h q) z)):=
    (isCompact_closedBall q (2*h)).of_isClosed_subset (isClosed_tsupport _) fun z hz=>
      mem_closedBall_iff_norm.2 (tsupport_WS F.pos q hz).2
  exact int_mul (X_open Q) hw (fun z hz=>(W_u_cd Q hz).continuousAt.continuousWithinAt) hc hWS

theorem test_gain_integrable:Integrable (fun z=>phi Q T h z*gain Q z):=by
  have hC:Continuous (fun z=>phi Q T h z*gain Q z):=by
    refine continuous_iff_continuousAt.2 fun z=>?_
    by_cases hz:z∈tsupport (phi Q T h)
    · exact F.cd.continuous.continuousAt.mul ((gain_cont Q).continuousAt ((X_open Q).mem_nhds (F.supp_sub hz)))
    · refine continuousAt_const.congr (f:=fun _=>(0:ℝ)) ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  exact hC.integrable_of_hasCompactSupport F.compact.mul_right

theorem test_gain_nonneg (z:ℂ):0≤phi Q T h z*gain Q z:=by
  by_cases hz:z∈X Q
  · exact mul_nonneg (F.range z).1 (gain_nonneg Q hz)
  · rw [image_eq_zero_of_notMem_tsupport (show z∉tsupport (phi Q T h) from fun h=>hz (F.supp_sub h)),zero_mul]

/-- Exact Stokes split and verified one-sided estimate for the
genuine finite puncture frame. -/
theorem test_gain_upper {ε δ:ℝ}(he:0≤ε)(hδ:0≤δ)
    (hSmall:∀z:ℂ,T.c≤‖z‖→‖z‖≤T.c+T.e→u Q z≤ε)
    (hCusp:∀q∈Q,∀z:ℂ,h≤‖z-q‖→‖z-q‖≤2*h→‖(z-q)*W (u Q) z+1‖≤δ):
    (∫z,phi Q T h z*gain Q z)≤ε*2*Real.pi/T.mass+(Q.card:ℝ)*(2*Real.pi+2*Real.pi*δ):=by
  obtain ⟨hOuterI,hOuterBound⟩:=actual_outer_stokes_upper Q T
    (fun q hq=>by linarith [F.inner q hq,F.pos]) he hSmall
  have hInnerI:=F.inner_pair_integrable
  have hSt:=by_parts (X_open Q) F.cd F.compact F.supp_sub (fun z hz=>W_u_cd Q hz)
  have hEq:∀z,(phi Q T h z:ℂ)*(fderiv ℝ (W (u Q)) z 1+I*fderiv ℝ (W (u Q)) z I)=
      ((phi Q T h z*gain Q z:ℝ):ℂ):=by
    intro z
    by_cases hz:z∈X Q
    · rw [u_curvature Q hz,gain,Complex.ofReal_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (F.supp_sub h))]
      simp
  simp_rw [hEq,F.W_phi,add_mul,Finset.sum_mul] at hSt
  rw [integral_complex_ofReal,integral_add hOuterI (integrable_finsetSum Q hInnerI),
    integral_finsetSum Q hInnerI] at hSt
  have hRe:=congrArg Complex.re hSt
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.add_re,map_sum] at hRe
  have hTerm:∀q∈Q,-(∫z,conj (W (S h q) z)*W (u Q) z).re≤2*Real.pi+2*Real.pi*δ:=by
    intro q hq
    have H:=circle_est F.pos (hInnerI q hq) (hCusp q hq)
    have HU:= (neg_le_abs ((∫z,conj (W (S h q) z)*W (u Q) z)+2*Real.pi).re).trans
      (Complex.abs_re_le_norm _)
    have HH:=HU.trans H
    have hRe2:((2*(Real.pi:ℂ))).re=2*Real.pi:=by norm_num [Complex.mul_re]
    rw [Complex.add_re,hRe2] at HH
    linarith
  have hSum:=Finset.sum_le_sum (fun q hq=>hTerm q hq)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_neg_distrib] at hSum
  have hRe':∫z,phi Q T h z*gain Q z=
      -(∫z,conj (W T.physical z)*W (u Q) z).re-
        ∑q∈Q,(∫z,conj (W (S h q) z)*W (u Q) z).re:=by
    have H:=hRe
    change _=-( _ + Complex.reCLM (∑q∈Q,∫z,conj (W (S h q) z)*W (u Q) z)) at H
    rw [map_sum] at H
    change _=-( _ + ∑q∈Q,(∫z,conj (W (S h q) z)*W (u Q) z).re) at H
    linarith [H]
  rw [hRe']
  linarith

end Frame

end GeneralMultibrot.ActualDiskPunctureFrame
