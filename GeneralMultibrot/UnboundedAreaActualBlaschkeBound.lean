/- Actual degree-d finite Blaschke critical-value return, at any true
fixed boundary mark (not just positive real). Uniform expansion upper
for the calibrated AreaMap branch, β≤4d/(1−r)^2. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeModel
public import GeneralMultibrot.UnboundedSiblingBlaschkeAngular
public import GeneralMultibrot.UnboundedSiblingBlaschkeFixedGeometry
public import GeneralMultibrot.UnboundedParentChildStrip
public import GeneralMultibrot.BasinBlaschkeReal
public import GeneralMultibrot.UnboundedSatelliteBifurcation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials GeneralMultibrot.UnboundedSiblingBlaschkeModel
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedComplexTransfer
open GeneralMultibrot.UnboundedActualComplexBasinFactor GeneralMultibrot.BasinBlaschkeReal
namespace GeneralMultibrot.UnboundedAreaActualBlaschkeBound
set_option maxHeartbeats 1600000

def actualB (d:ℕ)(u v χ z:ℂ):ℂ:=m (-v) (χ*(m u z)^d)

lemma moebius_analytic_closed {a z:ℂ}(ha:‖a‖<1)(hz:‖z‖≤1):AnalyticAt ℂ (m a) z:=by
  unfold m
  exact (analyticAt_id.sub analyticAt_const).fun_div (analyticAt_const.sub (analyticAt_const.fun_mul analyticAt_id)) (moebius_den_ne ha hz)

lemma moebius_deriv_norm_bound {a z:ℂ}(ha:‖a‖<1)(hz:‖z‖=1):‖deriv (m a) z‖≤2/(1-‖a‖):=by
  have hd:=congrArg norm (moebius_angular_deriv ha hz)
  have hN:0≤(1-‖a‖^2)/‖z-a‖^2:=div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _)
  rw [norm_div,norm_mul,hz,one_mul,moebius_circle_norm ha hz,div_one,Complex.norm_real,Real.norm_of_nonneg hN] at hd
  rw [hd]
  have hdist:1-‖a‖≤‖z-a‖:=by have h:=norm_sub_norm_le z a;simpa only [hz] using h
  have ha0:0<1-‖a‖:=by linarith
  have hSq:(1-‖a‖)^2≤‖z-a‖^2:=pow_le_pow_left₀ ha0.le hdist _
  calc (1-‖a‖^2)/‖z-a‖^2≤(1-‖a‖^2)/(1-‖a‖)^2:=div_le_div_of_nonneg_left (by nlinarith [norm_nonneg a]) (by positivity) hSq
    _=(1+‖a‖)/(1-‖a‖):=by field_simp;ring
    _≤_:=div_le_div_of_nonneg_right (by linarith) ha0.le

lemma actualB_maps {d:ℕ}{u v χ:ℂ}(hu:‖u‖<1)(hv:‖v‖<1)(hχ:‖χ‖=1)(hd:0<d):
    MapsTo (actualB d u v χ) (ball (0:ℂ) 1) (ball 0 1):=by
  intro z hz
  apply m_maps (show ‖-v‖<1 by simpa using hv)
  rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hz)) hd.ne'

lemma actualB_analytic_closed {d:ℕ}{u v χ z:ℂ}(hu:‖u‖<1)(hv:‖v‖<1)(hχ:‖χ‖=1)(hz:‖z‖≤1):
    AnalyticAt ℂ (actualB d u v χ) z:=by
  have hm:‖m u z‖≤1:=by
    rcases eq_or_lt_of_le hz with he|he
    · rw [moebius_circle_norm hu he]
    · exact (mem_ball_zero_iff.1 (m_maps hu (mem_ball_zero_iff.2 he))).le
  have hv':‖χ*(m u z)^d‖≤1:=by rw [norm_mul,hχ,one_mul,norm_pow];exact pow_le_one₀ (norm_nonneg _) hm
  have hInner:AnalyticAt ℂ (fun w:ℂ=>χ*(m u w)^d) z:=analyticAt_const.fun_mul ((moebius_analytic_closed hu hz).fun_pow d)
  have hOuter:AnalyticAt ℂ (m (-v)) (χ*(m u z)^d):=
    moebius_analytic_closed (show ‖-v‖<1 by simpa using hv) hv'
  have hFull:AnalyticAt ℂ (m (-v) ∘ (fun w:ℂ=>χ*(m u w)^d)) z:=AnalyticAt.comp (g:=m (-v)) (f:=fun w:ℂ=>χ*(m u w)^d) (x:=z) hOuter hInner
  exact hFull

theorem actualB_deriv_norm_bound {d:ℕ}(hd:2≤d){u v χ z:ℂ}(hu:‖u‖<1)(hv:‖v‖<1)(hχ:‖χ‖=1)
    (hV:-v=χ*(-u)^d)(hz:‖z‖=1):‖deriv (actualB d u v χ) z‖≤4*(d:ℝ)/(1-‖u‖)^2:=by
  let w:=χ*(m u z)^d
  have hW:‖w‖=1:=by dsimp[w];rw [norm_mul,hχ,one_mul,norm_pow,moebius_circle_norm hu hz,one_pow]
  have hm:=moebius_hasDeriv hu hz.le
  have hdW:HasDerivAt (fun x=>χ*(m u x)^d) (χ*((d:ℂ)*(m u z)^(d-1)*deriv (m u) z)) z:=
    ((hm.congr_deriv hm.deriv.symm).fun_pow d).const_mul χ
  have hF:=((moebius_hasDeriv (show ‖-v‖<1 by simpa using hv) hW.le).comp z hdW).deriv
  change deriv (actualB d u v χ) z=_ at hF
  have hvEq:‖v‖=‖u‖^d:=by simpa [norm_mul,norm_pow,hχ] using congrArg norm hV
  have hvU:‖v‖≤‖u‖:=by rw [hvEq,show d=d-1+1 by omega,pow_add,pow_one];exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu.le)
  have hu0:0<1-‖u‖:=by linarith
  have hv0:0<1-‖v‖:=by linarith
  have hM₁:=moebius_deriv_norm_bound hu hz
  have hM₂:=moebius_deriv_norm_bound (show ‖-v‖<1 by simpa using hv) hW
  rw [norm_neg] at hM₂
  have hM₂':‖deriv (m (-v)) w‖≤2/(1-‖u‖):=hM₂.trans (by apply div_le_div_of_nonneg_left (by norm_num) hu0;linarith)
  rw [hF,←(moebius_hasDeriv (show ‖-v‖<1 by simpa using hv) hW.le).deriv,norm_mul,norm_mul,hχ,one_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,moebius_circle_norm hu hz,one_pow,mul_one]
  calc _≤(2/(1-‖u‖))*((d:ℝ)*(2/(1-‖u‖))):=mul_le_mul hM₂' (mul_le_mul_of_nonneg_left hM₁ (Nat.cast_nonneg _)) (by positivity) (by positivity)
    _=_:=by field_simp [hu0.ne'] <;> ring


/-- The actual marked boundary fixed point of the degree-d critical
return has a strict positive real derivative, with the actual bound
required by general-k area comparison. -/
theorem actualB_boundary_fixed_beta {d:ℕ}(hd:2≤d){u v χ z:ℂ}(hu:‖u‖<1)(hv:‖v‖<1)(hχ:‖χ‖=1)
    (hV:-v=χ*(-u)^d)(hz:‖z‖=1)(hFix:actualB d u v χ z=z):
    ∃β:ℝ,1<β∧β≤4*(d:ℝ)/(1-‖u‖)^2∧HasDerivAt (actualB d u v χ) β z:=by
  have hβU:=actualB_deriv_norm_bound hd hu hv hχ hV hz
  by_cases h:u=0
  · have hv0:v=0:=by rw [h,neg_zero,zero_pow (by omega:d≠0),mul_zero] at hV;exact neg_eq_zero.1 hV
    have hEq:actualB d u v χ=(fun w=>χ*w^d):=by funext w;simp [actualB,m,h,hv0]
    have hzNe:z≠0:=norm_ne_zero_iff.1 (by rw [hz];exact one_ne_zero)
    have hFix':χ*z^d=z:=by
      change (fun w=>χ*w^d) z=z
      rw [←hEq,hFix]
    have hMul:χ*z^(d-1)=1:=by
      apply (mul_right_cancel₀ hzNe)
      rw [mul_assoc,←pow_succ,show d-1+1=d by omega,hFix',one_mul]
    have hD:HasDerivAt (actualB d u v χ) (d:ℂ) z:=by
      rw [hEq]
      have hder:HasDerivAt (fun w=>χ*w^d) (χ*((d:ℂ)*z^(d-1))) z:=(hasDerivAt_pow d z).const_mul χ
      convert hder using 1
      rw [show χ*((d:ℂ)*z^(d-1))=(d:ℂ)*(χ*z^(d-1)) by ring,hMul,mul_one]
    refine ⟨d,by exact_mod_cast (show 1<d by omega),?_,by simpa using hD⟩
    rw [hD.deriv,Complex.norm_natCast] at hβU
    exact hβU
  · let B:=actualB d u v χ
    have hBh:DifferentiableOn ℂ B (ball 0 1):=fun w hw=>(actualB_analytic_closed hu hv hχ (mem_ball_zero_iff.1 hw).le).differentiableAt.differentiableWithinAt
    have hB0:B 0=0:=by dsimp [B,actualB];rw [m_zero,←hV,m_self]
    have hRel:∀w∈ball (0:ℂ) 1,m v (B w)=χ*(m u w)^d:=by
      intro w hw
      have hm:χ*(m u w)^d∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hw)) (by omega)
      have hInv:LeftInvOn (m v) (m (-v)) (ball 0 1):=by simpa only [neg_neg] using m_inv (show ‖-v‖<1 by simpa using hv)
      exact hInv hm
    have hμ:deriv B 0≠0:=by
      intro he
      have hM:=blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
      rw [he,norm_zero,mul_zero] at hM
      exact (ne_of_gt (mul_pos (mul_pos (by exact_mod_cast (show 0<d by omega)) (pow_pos (norm_pos_iff.2 h) _)) (by nlinarith [norm_nonneg u]))) hM.symm
    obtain ⟨η,κ,hη,hκ,hr,_,hU,hRot⟩:=actual_rotating_factor_direction hd hu hv hχ hV hBh hB0 hμ hRel (fun _ _=>rfl)
    let k:=d-1
    have hk:0<k:=by dsimp[k];omega
    obtain ⟨P,_,hProd⟩:=actual_product_model hk hr hu hκ
    let γ:=z/η
    have hη0:η≠0:=norm_ne_zero_iff.1 (by rw [hη];exact one_ne_zero)
    have hγ:‖γ‖=1:=by dsimp [γ];rw [norm_div,hz,hη,div_one]
    have hγz:η*γ=z:=by dsimp [γ];field_simp
    let G:=fun w:ℂ=>B (η*w)/η
    have hEq:EqOn G P.B (ball (0:ℂ) 1):=by
      intro w hw
      unfold G
      rw [hRot w hw,hProd w (ball_subset_closedBall hw),show k+1=d by dsimp[k];omega]
      field_simp [hη0]
    have hGa:AnalyticAt ℂ G γ:=by
      have hBa:AnalyticAt ℂ B (η*γ):=by rw [hγz];exact actualB_analytic_closed hu hv hχ hz.le
      exact (hBa.comp (analyticAt_const.fun_mul analyticAt_id)).fun_div analyticAt_const hη0
    have hPa:AnalyticAt ℂ P.B γ:=by
      have hD:(P.D 1).eval γ≠0:=P.D_closed_ne hk hγ.le 1
      have hq:AnalyticAt ℂ (fun w=>(P.N 1).eval w/(P.D 1).eval w) γ:=
        (GeneralMultibrot.UnboundedSatelliteBifurcation.analyticAt_poly_eval (P.N 1) γ).div
          (GeneralMultibrot.UnboundedSatelliteBifurcation.analyticAt_poly_eval (P.D 1) γ) hD
      have hE:P.B=ᶠ[𝓝 γ](fun w=>(P.N 1).eval w/(P.D 1).eval w):=
        ((P.D 1).continuous.continuousAt.eventually_ne hD).mono (fun w hw=>by simpa only [iterate_one] using P.eval_iterate 1 w hw)
      exact hq.congr hE.symm
    have hGerm:=boundary_cap_germs_eq hγ hGa hPa one_pos (fun w hw=>hEq hw.2)
    have hFixP:P.B γ=γ:=by
      rw [←hGerm.self_of_nhds]
      dsimp [G];rw [hγz];exact congrArg (fun w:ℂ=>w/η) hFix
    have hD:=P.B_angular hγ
    have hγ0:γ≠0:=norm_ne_zero_iff.1 (by rw [hγ];exact one_ne_zero)
    rw [hFixP,div_self hγ0,one_mul] at hD
    have hDG:HasDerivAt G (P.density γ:ℂ) γ:=hD.congr_of_eventuallyEq hGerm
    have hDb:HasDerivAt B (deriv B z) (η*γ):=by rw [hγz];exact (actualB_analytic_closed hu hv hχ hz.le).differentiableAt.hasDerivAt
    have hGd:HasDerivAt G (deriv B z) γ:=by
      have h:=((hDb.comp γ (by simpa using (hasDerivAt_id γ).const_mul η)).div_const η)
      have h':HasDerivAt G (deriv B z*η/η) γ:=by simpa [G,Function.comp_def] using h
      rwa [mul_div_cancel_right₀ _ hη0] at h'
    have hβEq:deriv B z=(P.density γ:ℂ):=hGd.deriv.symm.trans hDG.deriv
    have hβ1:1<P.density γ:=P.density_gt hk hγ
    refine ⟨P.density γ,hβ1,?_,?_⟩
    · rw [hβEq,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hβU
      exact hβU
    · rw [hγz] at hDb
      exact hDb.congr_deriv hβEq
end GeneralMultibrot.UnboundedAreaActualBlaschkeBound
