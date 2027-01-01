/- Positive winding of the actual dynamical Böttcher level
parametrization, from the checked near-infinity principal
normalization and Cauchy-Goursat in the actual exterior annulus.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingWinding
public import GeneralMultibrot.RigidityExteriorNormalization
public import Mathlib.Analysis.Complex.CauchyIntegral
import GeneralMultibrot.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical Interval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RigidityExteriorNormalization
open TauCeti TauCeti.Contour
namespace GeneralMultibrot.ActualPrimitiveBoettcherWinding
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_positive_round_winding {R:ℝ}(hR:0<R){z:ℂ}(hz:z∈ball (0:ℂ) R):
    windingNumber (circleMap 0 R) 0 (2*Real.pi) z=1:=by
  let γ:=circleMap (0:ℂ) R
  have hγ:TauCeti.IsPiecewiseC1On γ 0 (2*Real.pi):=
    .of_contDiffOn (contDiff_circleMap _ _).contDiffOn
  have hOff:∀t∈uIcc 0 (2*Real.pi),γ t≠z:=by
    intro t ht he
    have hN:‖γ t‖=R:=by simpa [γ,abs_of_pos hR] using norm_circleMap_zero R t
    have hz':‖z‖<R:=mem_ball_zero_iff.1 hz
    linarith[he ▸ hN]
  have hInt:=intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn hOff hγ.intervalIntegrable_deriv
  rw[windingNumber_eq_integral_of_avoidance hγ.continuousOn hOff hInt]
  have hC:DiffContOnCl ℂ (fun _ : ℂ=>(1:ℂ)) (ball 0 R):=diffContOnCl_const
  have he:=hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  simpa only[circleIntegral,smul_eq_mul,mul_one,mul_comm] using he

/-- Exact change of variables from the actual Böttcher circle to
the Cauchy index integrand on its round coordinate circle. -/
theorem actual_exterior_circle_index {χ:ℂ→ℂ}{r:ℝ}(hr:0<r)
    {z₀:ℂ}{U:Set ℂ}(hU:IsOpen U)(hχ:AnalyticOnNhd ℂ χ U)
    (hR:sphere (0:ℂ) r⊆U)(hAvoid:∀w∈sphere (0:ℂ) r,χ w≠z₀):
    windingNumber (χ∘circleMap 0 r) 0 (2*Real.pi) z₀=
      (2*(Real.pi:ℂ)*I)⁻¹*∮ w in C(0,r), deriv χ w/(χ w-z₀):=by
  let γ:=circleMap (0:ℂ) r
  have hγR(t:ℝ):γ t∈sphere (0:ℂ) r:=by
    have hh:γ t∈range γ:=mem_range_self _
    simpa [γ,range_circleMap,abs_of_pos hr] using hh
  have hCD:ContDiffOn ℝ 1 (χ∘γ) (uIcc 0 (2*Real.pi)):=
    ((hχ.contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).comp (contDiff_circleMap _ _).contDiffOn (fun t _=>hR (hγR t))
  have hPiece:=TauCeti.IsPiecewiseC1On.of_contDiffOn hCD
  have hOff:∀t∈uIcc 0 (2*Real.pi),(χ∘γ) t≠z₀:=fun t _=>hAvoid _ (hγR t)
  have hD(t:ℝ):deriv (χ∘γ) t=deriv γ t*deriv χ (γ t):=by
    have hh:HasDerivAt χ (deriv χ (γ t)) (γ t):=
      (hχ (γ t) (hR (hγR t))).differentiableAt.hasDerivAt
    have hj:=((hh.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt t
      (differentiable_circleMap 0 r t).hasDerivAt
    simpa [γ, smul_eq_mul] using hj.deriv
  rw[windingNumber_eq_integral_of_avoidance hPiece.continuousOn hOff
    (intervalIntegrable_inv_sub_mul_deriv hPiece.continuousOn hOff hPiece.intervalIntegrable_deriv)]
  congr 1
  rw[circleIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw[hD]
  simp only[γ,Function.comp_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- The baseline actual level has winding +1 around each physical
point in the filled Julia set: no assumption on the winding sign. -/
theorem actual_globalChi_positive_winding {d:ℕ}(hd:2≤d){c z₀:ℂ}
    (hc:c∈multibrotSet d)(hz₀:z₀∈filledJuliaSet d c){R:ℝ}(hR:1<R):
    windingNumber (globalChi d hd c∘circleMap 0 R) 0 (2*Real.pi) z₀=1:=by
  let χ:=globalChi d hd c
  let U: Set ℂ:={w|1<‖w‖}
  have hU:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have hχ:AnalyticOnNhd ℂ χ U:=(globalChi_holomorphic d hd hc).analyticOnNhd hU
  have hAvoid:∀w∈U,χ w≠z₀:=by
    intro w hw he
    have h:= (globalChart d hd).chi_maps (c,w) (by change Real.exp (greenPotential d c 0) < ‖w‖; rw[greenPotential_zero_of_mem hd hc,Real.exp_zero];exact hw)
    change χ w∈{z:ℂ|greenPotential d c 0<greenPotential d c z} at h
    rw[actual_domain_eq_basin d hd hc,he] at h
    exact h hz₀
  have hNear:∀ᶠ w in Bornology.cobounded ℂ,‖χ w-w‖<1:=
    (globalChi_principal_normalization d hd hc).norm.eventually_mem (Iio_mem_nhds (by norm_num))
  obtain ⟨M,_,hM⟩:=(Filter.hasBasis_cobounded_norm.eventually_iff).1 hNear
  let S:=max R (max M (‖z₀‖+2))+1
  have hRS:R≤S:=by dsimp[S];linarith[le_max_left R (max M (‖z₀‖+2))]
  have hS:1<S:=hR.trans_le hRS
  have hMS:M≤S:=by dsimp[S];linarith[(le_max_left M (‖z₀‖+2)).trans (le_max_right R _)]
  have hzS:‖z₀‖+2<S:=by dsimp[S];linarith[(le_max_right M (‖z₀‖+2)).trans (le_max_right R _)]
  have hSphere(s:ℝ)(hs:1<s):sphere (0:ℂ) s⊆U:=by
    intro w hw
    change 1<‖w‖
    rw[mem_sphere_zero_iff_norm.1 hw]
    exact hs
  have hAnn:closedBall (0:ℂ) S\ball 0 R⊆U:=by
    intro w hw
    exact hR.trans_le (not_lt.mp (fun hh=>hw.2 (mem_ball_zero_iff.2 hh)))
  let f(w:ℂ):ℂ:=deriv χ w/(χ w-z₀)
  have hf:AnalyticOnNhd ℂ f U:=fun w hw=>
    (hχ.deriv w hw).div ((hχ w hw).sub analyticAt_const) (sub_ne_zero.2 (hAvoid w hw))
  have hEq:=Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c:=0) (f:=f) (s:=∅) (by linarith:0<R) hRS countable_empty
    (hf.continuousOn.mono hAnn) (fun w hw=> (hf w (hAnn ⟨ball_subset_closedBall hw.1.1,
      fun hb=>hw.1.2 (ball_subset_closedBall hb)⟩)).differentiableAt)
  have hRidx:=actual_exterior_circle_index (χ:=χ) (z₀:=z₀) (U:=U) (by linarith:0<R) hU hχ
    (hSphere R hR) (fun w hw=>hAvoid w (hSphere R hR hw))
  have hSidx:=actual_exterior_circle_index (χ:=χ) (z₀:=z₀) (U:=U) (by linarith:0<S) hU hχ
    (hSphere S hS) (fun w hw=>hAvoid w (hSphere S hS hw))
  rw[hRidx,←hEq,←hSidx]
  let γ:=circleMap (0:ℂ) S
  have hγN(t:ℝ):‖γ t‖=S:=by simpa [γ,abs_of_pos (by linarith:0<S)] using norm_circleMap_zero S t
  have hγR(t:ℝ):γ t∈sphere (0:ℂ) S:=mem_sphere_zero_iff_norm.2 (hγN t)
  have hPC₀:TauCeti.IsPiecewiseC1On γ 0 (2*Real.pi):=.of_contDiffOn (contDiff_circleMap _ _).contDiffOn
  have hPC:TauCeti.IsPiecewiseC1On (χ∘γ) 0 (2*Real.pi):=
    .of_contDiffOn (((hχ.contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).comp (contDiff_circleMap _ _).contDiffOn
      (fun t _=>hSphere S hS (hγR t)))
  have hClose:∀t∈uIcc 0 (2*Real.pi),dist ((χ∘γ) t) (γ t)<dist (γ t) z₀:=by
    intro t ht
    have hn:=hM (show M ≤ ‖γ t‖ by rw[hγN];exact hMS)
    have hTri:=dist_triangle (γ t) z₀ 0
    simp only[dist_zero_right,hγN] at hTri
    change dist (χ (γ t)) (γ t)<_
    rw[dist_eq_norm]
    linarith
  have hEnd:γ 0=γ (2*Real.pi):=by
    simpa only[γ,zero_add] using ((periodic_circleMap 0 S) 0).symm
  have hW:=hPC₀.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
    hPC.absolutelyContinuousOnInterval hEnd (congrArg χ hEnd) hClose
  exact hW.trans (actual_positive_round_winding (by linarith:0<S) (mem_ball_zero_iff.2 (by linarith)))
end GeneralMultibrot.ActualPrimitiveBoettcherWinding
