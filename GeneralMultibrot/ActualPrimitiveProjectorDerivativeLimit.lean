/- Actual directional derivative convergence from bounded
pointwise scalar evaluation limits on one common Banach ball,
including moving base points. Uniform Schwarz control and
one-dimensional Cauchy integral; no norm-convergence premise.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectorRankLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Interval
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveProjectorRankLimit
namespace GeneralMultibrot.ActualPrimitiveProjectorDerivativeLimit
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- A moving point in the common ball can be substituted into a
bounded pointwise analytic limit: uniform local Schwarz leash. -/
theorem actual_scalar_moving_value {p:E}{r C:ℝ}(hr:0<r)(hC:0≤C)
    {f:ℕ→E→ℂ}{g:E→ℂ}
    (hA:∀j,AnalyticOnNhd ℂ (f j) (ball p r))
    (hB:∀j,∀x∈ball p r,‖f j x‖≤C)
    (hLim:∀x∈ball p r,Tendsto (fun j=>f j x) atTop (𝓝 (g x)))
    {x:E}(hx:x∈ball p r){xj:ℕ→E}(hX:Tendsto xj atTop (𝓝 x)):
    Tendsto (fun j=>f j (xj j)) atTop (𝓝 (g x)):=by
  let ρ:=(r-dist x p)/2
  have hρ:0<ρ:=half_pos (sub_pos.2 hx)
  have hSub:ball x ρ⊆ball p r:=by
    intro y hy
    have hh:=dist_triangle y x p
    rw [mem_ball] at hy
    dsimp [ρ] at hy hρ
    exact (show dist y p<r by linarith)
  have hBound(j:ℕ):MapsTo (f j) (ball x ρ) (closedBall (f j x) (2*C)):=by
    intro y hy
    rw[mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith[hB j y (hSub hy),hB j x hx])
  have hNear:∀ᶠ j in atTop,xj j∈ball x ρ:=hX.eventually_mem (ball_mem_nhds _ hρ)
  have hDist:∀ᶠ j in atTop,dist (f j (xj j)) (f j x)≤(2*C)/ρ*dist (xj j) x:=by
    filter_upwards[hNear] with j hj
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hA j).differentiableOn.mono hSub) (hBound j) hj
  have hRight:Tendsto (fun j=>(2*C)/ρ*dist (xj j) x) atTop (𝓝 0):=by
    simpa using (hX.dist (tendsto_const_nhds (x := x))).const_mul ((2*C)/ρ)
  have hD:Tendsto (fun j=>dist (f j (xj j)) (f j x)) atTop (𝓝 0):=
    squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) hDist hRight
  apply tendsto_iff_dist_tendsto_zero.2
  have hR:Tendsto (fun j=>dist (f j (xj j)) (f j x)+dist (f j x) (g x)) atTop (𝓝 0):=by
    simpa using hD.add (tendsto_iff_dist_tendsto_zero.1 (hLim x hx))
  exact squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg)
    (Eventually.of_forall fun _=>dist_triangle _ _ _) hR

/-- Scalar directional derivatives at moving p_j converge.
We use the literal Cauchy circle of a fixed small radius in
the actual complex line t↦p_j+t•v inside the common ball. -/
theorem actual_scalar_directional_derivative_limit
    {p:E}{r C:ℝ}(hr:0<r)(hC:0≤C)
    {f:ℕ→E→ℂ}{g:E→ℂ}
    (hA:∀j,AnalyticOnNhd ℂ (f j) (ball p r))
    (hG:AnalyticOnNhd ℂ g (ball p r))
    (hB:∀j,∀x∈ball p r,‖f j x‖≤C)
    (hLim:∀x∈ball p r,Tendsto (fun j=>f j x) atTop (𝓝 (g x)))
    {pj:ℕ→E}(hP:Tendsto pj atTop (𝓝 p))(v:E):
    Tendsto (fun j=>fderiv ℂ (f j) (pj j) v) atTop (𝓝 (fderiv ℂ g p v)):=by
  let R:=r/(4*(‖v‖+1))
  have hR:0<R:=by dsimp[R];positivity
  have hSmall:R*‖v‖<r/2:=by
    dsimp[R]
    have hd:0<4*(‖v‖+1):=by positivity
    rw[div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).2
    nlinarith[norm_nonneg v]
  have hNear:∀ᶠ j in atTop,pj j∈ball p (r/2):=hP.eventually_mem (ball_mem_nhds _ (half_pos hr))
  let F(j:ℕ)(z:ℂ):ℂ:=f j (pj j+z•v)
  let G(z:ℂ):ℂ:=g (p+z•v)
  have hMap(j:ℕ)(hj:pj j∈ball p (r/2))(z:ℂ)(hz:z∈closedBall 0 R):pj j+z•v∈ball p r:=by
    rw[mem_ball,dist_eq_norm] at hj ⊢
    have hZ:‖z‖≤R:=mem_closedBall_zero_iff.1 hz
    have he:pj j+z•v-p=(pj j-p)+z•v:=by abel
    rw[he]
    have hN:=norm_add_le (pj j-p) (z•v)
    rw[norm_smul] at hN
    exact hN.trans_lt (by linarith[mul_le_mul_of_nonneg_right hZ (norm_nonneg v)])
  have hMap0(z:ℂ)(hz:z∈closedBall 0 R):p+z•v∈ball p r:=by
    rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hz) (norm_nonneg v)).trans_lt
      (hSmall.trans (by linarith))
  have hA1:∀ᶠ j in atTop,DifferentiableOn ℂ (F j) (closedBall 0 R):=by
    filter_upwards[hNear] with j hj
    exact (hA j).differentiableOn.comp
      (((differentiable_const (pj j)).add (differentiable_id.smul_const v)).differentiableOn) (hMap j hj)
  have hG1:DifferentiableOn ℂ G (closedBall 0 R):=hG.differentiableOn.comp
    (((differentiable_const p).add (differentiable_id.smul_const v)).differentiableOn) hMap0
  have hPt(z:ℂ)(hz:z∈sphere 0 R):Tendsto (fun j=>F j z) atTop (𝓝 (G z)):=
    actual_scalar_moving_value hr hC hA hB hLim (hMap0 z (sphere_subset_closedBall hz))
      (hP.add_const (z•v))
  let A(t:ℝ):ℂ:=circleMap 0 R t
  let V(t:ℝ):ℂ:=deriv (circleMap 0 R) t/(A t)^2
  have hSphere(t:ℝ):A t∈sphere (0:ℂ) R:=by
    simp[A,mem_sphere_zero_iff_norm,norm_circleMap_zero,abs_of_pos hR]
  have hAn(t:ℝ):‖A t‖=R:=mem_sphere_zero_iff_norm.1 (hSphere t)
  have hVNorm(t:ℝ):‖V t‖=R⁻¹:=by
    dsimp[V,A]
    rw[deriv_circleMap,norm_div,norm_mul,norm_I,mul_one,norm_pow,hAn]
    field_simp
  have hVc:Continuous V:=by
    unfold V A
    rw[show deriv (circleMap 0 R)=(fun t=>circleMap 0 R t*I) from funext (deriv_circleMap _ _)]
    exact ((continuous_circleMap _ _).mul continuous_const).div
      ((continuous_circleMap _ _).pow _) (fun t=>pow_ne_zero _
        (fun he=>hR.ne' (by simpa[A,he] using (hAn t).symm)))
  have hInt:Tendsto
      (fun j=>∫t in 0..(2*Real.pi),V t*F j (A t)) atTop
      (𝓝 (∫t in 0..(2*Real.pi),V t*G (A t))):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>R⁻¹*C)
    · filter_upwards[hA1] with j hj
      exact (hVc.mul (hj.continuousOn.comp_continuous (continuous_circleMap _ _)
        (fun t=>sphere_subset_closedBall (hSphere t)))).aestronglyMeasurable
    · filter_upwards[hNear] with j hj
      exact Eventually.of_forall fun t _=>by
        rw[norm_mul,hVNorm]
        exact mul_le_mul_of_nonneg_left (hB j _ (hMap j hj _ (sphere_subset_closedBall (hSphere t))))
          (inv_nonneg.2 hR.le)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _=> (hPt (A t) (hSphere t)).const_mul (V t)
  have hCI(j:ℕ):circleIntegral (fun z=> (1/z^2)•F j z) 0 R=
      ∫t in 0..(2*Real.pi),V t*F j (A t):=by
    unfold circleIntegral V A
    apply intervalIntegral.integral_congr
    intro t ht
    simp only[smul_eq_mul,one_div,div_eq_mul_inv]
    ring
  have hCIG:circleIntegral (fun z=> (1/z^2)•G z) 0 R=
      ∫t in 0..(2*Real.pi),V t*G (A t):=by
    unfold circleIntegral V A
    apply intervalIntegral.integral_congr
    intro t ht
    simp only[smul_eq_mul,one_div,div_eq_mul_inv]
    ring
  have hCF:∀ᶠ j in atTop,(∫t in 0..(2*Real.pi),V t*F j (A t))=
      (2*(Real.pi:ℂ)*I)*fderiv ℂ (f j) (pj j) v:=by
    filter_upwards[hA1,hNear] with j hj hnj
    have hDer:deriv (F j) 0=fderiv ℂ (f j) (pj j) v:=by
      have hA' := ((hA j) (pj j) (ball_subset_ball (by linarith) hnj)).differentiableAt.hasFDerivAt
      have hLine:HasDerivAt (fun z:ℂ=>pj j+z•v) v 0:=by
        simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add (pj j)
      exact ((show HasFDerivAt (f j) (fderiv ℂ (f j) (pj j))
        (pj j+(0:ℂ)•v) from by simpa using hA').comp_hasDerivAt 0 hLine).deriv
    rw[←hCI j]
    simpa only[smul_eq_mul,sub_zero,hDer] using hj.deriv_eq_smul_circleIntegral hR
  have hCG:(∫t in 0..(2*Real.pi),V t*G (A t))=
      (2*(Real.pi:ℂ)*I)*fderiv ℂ g p v:=by
    have hDer:deriv G 0=fderiv ℂ g p v:=by
      have hLine:HasDerivAt (fun z:ℂ=>p+z•v) v 0:=by
        simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add p
      exact ((show HasFDerivAt g (fderiv ℂ g p) (p+(0:ℂ)•v) from by
        simpa using (hG p (mem_ball_self hr)).differentiableAt.hasFDerivAt).comp_hasDerivAt
          0 hLine).deriv
    rw[←hCIG]
    simpa only[smul_eq_mul,sub_zero,hDer] using hG1.deriv_eq_smul_circleIntegral hR
  rw[hCG] at hInt
  have hMul:Tendsto (fun j=>(2*(Real.pi:ℂ)*I)*fderiv ℂ (f j) (pj j) v) atTop
      (𝓝 ((2*(Real.pi:ℂ)*I)*fderiv ℂ g p v)):=hInt.congr' hCF
  have hNon:(2*(Real.pi:ℂ)*I)≠0:=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  simpa only[←mul_assoc,inv_mul_cancel₀ hNon,one_mul] using hMul.const_mul (2*(Real.pi:ℂ)*I)⁻¹


/-- Actual evaluated derivative limits on one and the same Tan
slice from bounded pointwise evaluated residual families. -/
theorem actual_tan_residual_derivative_limits
    {d:ℕ}{W:Set ℂ}{p:Tan d W}{r C:ℝ}(hr:0<r)(hC:0≤C)
    {B:ℕ→Tan d W→Tan d W}{G:Tan d W→Tan d W}
    (hB:∀j,AnalyticOnNhd ℂ (B j) (ball p r))
    (hG:AnalyticOnNhd ℂ G (ball p r))
    (hBd:∀j,∀x∈ball p r,‖B j x‖≤C)
    (hLim:∀x∈ball p r,∀z:closure W,Tendsto
      (fun j=>ev z (B j x)) atTop (𝓝 (ev z (G x))))
    {pj:ℕ→Tan d W}(hP:Tendsto pj atTop (𝓝 p)):
    ∀v:Tan d W,∀z:closure W,Tendsto
      (fun j=>ev z (fderiv ℂ (B j) (pj j) v)) atTop
      (𝓝 (ev z (fderiv ℂ G p v))) := by
  intro v z
  let f(j:ℕ):Tan d W→ℂ:=(ev z)∘B j
  let g:Tan d W→ℂ:=(ev z)∘G
  have hA:∀j,AnalyticOnNhd ℂ (f j) (ball p r):=
    fun j x hx=>((ev z).analyticAt _).comp (hB j x hx)
  have hGa:AnalyticOnNhd ℂ g (ball p r):=
    fun x hx=>((ev z).analyticAt _).comp (hG x hx)
  have hBound:∀j,∀x∈ball p r,‖f j x‖≤C:=fun j x hx=>
    ((B j x).1.norm_coe_le_norm z).trans (hBd j x hx)
  have hT:=actual_scalar_directional_derivative_limit hr hC hA hGa hBound
    (fun x hx=>hLim x hx z) hP v
  have hNear:∀ᶠ j in atTop,pj j∈ball p r:=hP.eventually_mem (ball_mem_nhds _ hr)
  have hEq:∀ᶠ j in atTop,fderiv ℂ (f j) (pj j) v=ev z (fderiv ℂ (B j) (pj j) v):=by
    filter_upwards[hNear] with j hj
    have h:=((ev z).hasFDerivAt.comp (pj j) (hB j _ hj).differentiableAt.hasFDerivAt).fderiv
    rw[h]
    rfl
  have hEq0:fderiv ℂ g p v=ev z (fderiv ℂ G p v):=by
    have h:=((ev z).hasFDerivAt.comp p (hG p (mem_ball_self hr)).differentiableAt.hasFDerivAt).fderiv
    rw[h]
    rfl
  rw[←hEq0]
  exact hT.congr' hEq

end GeneralMultibrot.ActualPrimitiveProjectorDerivativeLimit
