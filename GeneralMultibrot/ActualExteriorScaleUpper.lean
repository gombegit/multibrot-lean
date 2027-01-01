/- Upper Euclidean scale of the genuine ordinary exterior collar
from Schwarz at infinity, without any local-connectivity assumption. -/
module
public import GeneralMultibrot.ActualBoundedFunnelCollar
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_exterior_radius_upper {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){p:ℂ}{R:ℝ}(hR:0<R)
    (hKR:K⊆closedBall p R){w:ℂ}(hw:w∈exterior):
    dist (φ w) p≤R*‖w‖:=by
  by_cases hh:dist (φ w) p≤R
  · exact hh.trans (le_mul_of_one_le_right hR.le hw.le)
  · let g:ℂ→ℂ:=fun ζ=>(θ (p+(R:ℂ)*ζ⁻¹))⁻¹
    let V:=ball (0:ℂ) 1\{0}
    have hzOut:∀ζ∈V,p+(R:ℂ)*ζ⁻¹∈Kᶜ:=by
      intro ζ hζ H
      have hn:0<‖ζ‖:=norm_pos_iff.2 hζ.2
      have ht:‖ζ‖<1:=mem_ball_zero_iff.1 hζ.1
      have hB:=mem_closedBall.1 (hKR H)
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le,
        norm_inv,←div_eq_mul_inv] at hB
      have hc: R<R/‖ζ‖:= (lt_div_iff₀ hn).2 (by nlinarith)
      linarith
    have hgd:DifferentiableOn ℂ g V:=by
      intro ζ hz
      have h₁:DifferentiableAt ℂ (fun z:ℂ=>p+(R:ℂ)*z⁻¹) ζ:=by
        have hne:ζ≠0:=hz.2
        fun_prop
      have hθ:=E.theta_diff.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds (hzOut ζ hz))
      have h2:θ (p+(R:ℂ)*ζ⁻¹)≠0:=norm_pos_iff.1 (one_pos.trans (E.theta_maps (hzOut ζ hz)))
      exact ((hθ.comp ζ h₁).inv h2).differentiableWithinAt
    have hgb:∀ζ∈V,‖g ζ‖≤1:=by
      intro ζ hz
      exact (by change ‖(θ (p+(R:ℂ)*ζ⁻¹))⁻¹‖≤1; rw [norm_inv];exact (inv_lt_one_of_one_lt₀ (E.theta_maps (hzOut ζ hz))).le)
    have hBdd:BddAbove (norm ∘ g '' V):=by
      refine ⟨1,?_⟩
      rintro _ ⟨ζ,hζ,rfl⟩
      exact hgb ζ hζ
    let G:=Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g)
    have hGd:DifferentiableOn ℂ G (ball (0:ℂ) 1):=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ one_pos) hgd hBdd
    have hFar:Tendsto (fun ζ:ℂ=>p+(R:ℂ)*ζ⁻¹) (𝓝[≠] (0:ℂ)) (cobounded ℂ):=by
      simpa [Function.comp_def,add_comm] using (tendsto_add_const_cobounded p).comp
        ((tendsto_mul_left_cobounded (ofReal_ne_zero.2 hR.ne')).comp tendsto_inv₀_nhdsNE_zero)
    have hlim:Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 0):=
      tendsto_inv₀_cobounded.comp (E.theta_far.comp hFar)
    have hG0:G 0=0:=by simp [G,hlim.limUnder_eq]
    have hGm:MapsTo G (ball (0:ℂ) 1) (closedBall (0:ℂ) 1):=by
      intro ζ hζ
      rw [mem_closedBall_zero_iff]
      by_cases h:ζ=0
      · rw [h,hG0,norm_zero];norm_num
      · rw [show G ζ=g ζ from Function.update_of_ne h _ _]
        exact hgb ζ ⟨hζ,h⟩
    let ζ:ℂ:=(R:ℂ)/(φ w-p)
    have hn:0<dist (φ w) p:=hR.trans (not_le.1 hh)
    have hnz:φ w-p≠0:=sub_ne_zero.2 (dist_pos.1 hn)
    have hζN:‖ζ‖<1:=by
      change ‖(R:ℂ)/(φ w-p)‖<1
      rw [norm_div,norm_real,Real.norm_of_nonneg hR.le,←dist_eq_norm]
      exact (div_lt_one hn).2 (not_le.1 hh)
    have hζ0:ζ≠0:=div_ne_zero (ofReal_ne_zero.2 hR.ne') hnz
    have hG:=Complex.norm_le_norm_of_mapsTo_ball hGd hGm hG0 hζN
    have hId:p+(R:ℂ)*ζ⁻¹=φ w:=by
      dsimp [ζ]; field_simp [ofReal_ne_zero.2 hR.ne',hnz];ring
    have he:g ζ=w⁻¹:=by simp [g,hId,E.left w hw]
    rw [show G ζ=g ζ from Function.update_of_ne hζ0 _ _,he,norm_inv,
      show ‖ζ‖=R/dist (φ w) p by dsimp [ζ];rw [norm_div,norm_real,Real.norm_of_nonneg hR.le,←dist_eq_norm]] at hG
    have h:= (le_div_iff₀ hn).1 hG
    exact (div_le_iff₀ (one_pos.trans hw)).1 (by simpa [div_eq_mul_inv,mul_comm] using h)

end GeneralMultibrot.ActualCircleEnergySeparation
