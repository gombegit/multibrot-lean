/- Uniform bounded analytic scalar family on a common Banach ball.
Pointwise convergence at the limiting model controls a FIXED
transverse direction even at moving physical/Banach centers.
Cauchy derivative estimates on the actual Banach ball give the
necessary equicontinuity; complex one-variable compact convergence
then gives the derivative on the true line. No compact Banach ball. -/
module
public import GeneralMultibrot.ActualPrimitiveJointHolomorphicSeries
public import GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveJointHolomorphicSeries
open GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
namespace GeneralMultibrot.ActualPrimitiveMovingScalarTransverse
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moving_scalar_transverse
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p₀:E}{r B:ℝ}(hr:0<r)(hB:0≤B)
    {f:ℕ→E→ℂ}{g:E→ℂ}
    (hf:∀j,DifferentiableOn ℂ (f j) (ball p₀ r))
    (hBound:∀j p,p∈ball p₀ r→‖f j p‖≤B)
    (hg:DifferentiableOn ℂ g (ball p₀ r))
    (hPt:∀p∈ball p₀ r,Tendsto (fun j=>f j p) atTop (𝓝 (g p)))
    {p:ℕ→E}(hp:Tendsto p atTop (𝓝 p₀)){v:E}:
    Tendsto (fun j=>fderiv ℂ (f j) (p j) v) atTop
      (𝓝 (fderiv ℂ g p₀ v)):=by
  let O:=ball p₀ r
  let S:=ball p₀ (r/2)
  let C:ℝ:=2*B/(r/2)
  have hC:0≤C:=by dsimp[C];positivity
  have hAround(x:E)(hx:x∈S):ball x (r/2)⊆O:=by
    intro z hz
    exact mem_ball.2 ((dist_triangle z x p₀).trans_lt (by
      have hz':dist z x<r/2:=mem_ball.1 hz
      have hx':dist x p₀<r/2:=mem_ball.1 hx
      linarith))
  have hSsub:S⊆O:=ball_subset_ball (by linarith)
  have hDer(j:ℕ)(x:E)(hx:x∈S):‖fderiv ℂ (f j) x‖≤C:=
    actual_fderiv_norm_bound isOpen_ball (hf j) (half_pos hr) hB (hAround x hx)
      (fun z hz=>hBound j z (hAround x hx hz))
  have hLip(j:ℕ)(x z:E)(hx:x∈S)(hz:z∈S):‖f j x-f j z‖≤C*‖x-z‖:=
    (convex_ball p₀ (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(hf j).differentiableAt (isOpen_ball.mem_nhds (hSsub hw)))
      (fun w hw=>hDer j w hw) hz hx
  let ρ:ℝ:=r/(4*(‖v‖+1))
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hLine(t:ℂ)(ht:t∈ball (0:ℂ) ρ):‖t‖*‖v‖<r/4:=by
    have ht':‖t‖<ρ:=mem_ball_zero_iff.1 ht
    have he:‖t‖*(4*(‖v‖+1))<r:=(lt_div_iff₀ (by positivity)).1 ht'
    nlinarith[norm_nonneg t,norm_nonneg v]
  have hCenters:∀ᶠ j in atTop,p j∈ball p₀ (r/4):=
    hp.eventually_mem (ball_mem_nhds _ (by positivity))
  let F(j:ℕ)(t:ℂ):ℂ:=f j (p j+t•v)
  let G:ℂ→ℂ:=fun t=>g (p₀+t•v)
  have hFixed(t:ℂ)(ht:t∈ball (0:ℂ) ρ):p₀+t•v∈S:=by
    rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (hLine t ht).trans (by linarith)
  have hMove(j:ℕ)(hj:p j∈ball p₀ (r/4))(t:ℂ)(ht:t∈ball (0:ℂ) ρ):p j+t•v∈S:=by
    rw[mem_ball,dist_eq_norm]
    have hTri:=norm_add_le (p j-p₀) (t•v)
    rw[norm_smul] at hTri
    have hEq:p j+t•v-p₀=p j-p₀+t•v:=by abel
    rw[hEq]
    have hj':‖p j-p₀‖<r/4:=by simpa[dist_eq_norm] using mem_ball.1 hj
    exact hTri.trans_lt (by linarith[hLine t ht])
  have hAffine (x : E) : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
  have hAna:∀ᶠ j in atTop,DifferentiableOn ℂ (F j) (ball (0:ℂ) ρ)∧
      ∀t∈ball (0:ℂ) ρ,‖F j t‖≤B:=by
    filter_upwards[hCenters] with j hj
    refine ⟨(hf j).comp (hAffine (p j)).differentiableOn
      (fun t ht=>hSsub (hMove j hj t ht)),?_⟩
    exact fun t ht=>hBound j _ (hSsub (hMove j hj t ht))
  have hG:DifferentiableOn ℂ G (ball (0:ℂ) ρ):=
    hg.comp (hAffine p₀).differentiableOn
      (fun t ht=>hSsub (hFixed t ht))
  have hLinePt:∀t∈ball (0:ℂ) ρ,Tendsto (fun j=>F j t) atTop (𝓝 (G t)):=by
    intro t ht
    have hFix:=hPt (p₀+t•v) (hSsub (hFixed t ht))
    have hErr:Tendsto (fun j=>F j t-f j (p₀+t•v)) atTop (𝓝 0):=by
      have hDistLim:Tendsto (fun j=>C*‖p j-p₀‖) atTop (𝓝 0):=by
        simpa only[sub_self,norm_zero,mul_zero] using
          ((hp.sub (show Tendsto (fun _ : ℕ=>p₀) atTop (𝓝 p₀) from tendsto_const_nhds)).norm.const_mul C)
      apply squeeze_zero_norm' ?_ hDistLim
      filter_upwards[hCenters] with j hj
      have he:=hLip j (p j+t•v) (p₀+t•v) (hMove j hj t ht) (hFixed t ht)
      change ‖F j t-f j (p₀+t•v)‖≤C*‖p j-p₀‖
      rw[show p j+t•v-(p₀+t•v)=p j-p₀ by abel] at he
      exact he
    simpa[F,G,sub_add_cancel,zero_add] using hErr.add hFix
  have hLocal:=actual_bounded_pointwise_scalar_locally_uniform isOpen_ball hB hAna hG hLinePt
  have hDeriv:= (hLocal.deriv (hAna.mono fun _ h=>h.1) isOpen_ball).tendsto_at (mem_ball_self hρ)
  have hLineD(x:E):HasDerivAt (fun t:ℂ=>x+t•v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add x
  have hFd:∀ᶠ j in atTop,deriv (F j) 0=fderiv ℂ (f j) (p j) v:=by
    filter_upwards[hCenters] with j hj
    have hjS:p j∈S:=ball_subset_ball (by linarith) hj
    have hAt:HasFDerivAt (f j) (fderiv ℂ (f j) (p j)) ((fun t:ℂ=>p j+t•v) 0):=by
      simpa only[zero_smul,add_zero] using
        ((hf j).differentiableAt (isOpen_ball.mem_nhds (hSsub hjS))).hasFDerivAt
    have he:=hAt.comp_hasDerivAt 0 (hLineD (p j))
    simpa[F,Function.comp_def] using he.deriv
  have hGd:deriv G 0=fderiv ℂ g p₀ v:=by
    have hAt:HasFDerivAt g (fderiv ℂ g p₀) ((fun t:ℂ=>p₀+t•v) 0):=by
      simpa only[zero_smul,add_zero] using
        ((hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt)
    have he:=hAt.comp_hasDerivAt 0 (hLineD p₀)
    simpa[G,Function.comp_def] using he.deriv
  rw[hGd] at hDeriv
  exact hDeriv.congr' hFd
end GeneralMultibrot.ActualPrimitiveMovingScalarTransverse
