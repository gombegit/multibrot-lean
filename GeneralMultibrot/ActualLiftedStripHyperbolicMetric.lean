/- Exact metric identification of a genuine global lifted strip
with the usual exponential upper-half-plane chart. The analytic
strip lift itself is biholomorphic, so Schwarz-Pick in both
directions yields exact distance equality, not a normal-family
approximation. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
public import GeneralMultibrot.UnboundedShortenDiskAdapter
public import GeneralMultibrot.ActualGeodesicAxisNear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000
local instance : DynamicsDegree := ⟨2, by decide⟩

def stripHp (h:ℝ)(hh:0<h)(z:ℂ)(hz:z∈S h):ℍ:=
  ⟨exp (π*z/h),(exp_im hh hz).1⟩

theorem actual_dd_unit_rotation {ω u v:ℂ}(hω:‖ω‖=1)(hu:‖u‖<1)(hv:‖v‖<1):
    dd (ω*u) (ω*v)=dd u v:=by
  have hω0:ω≠0:=norm_pos_iff.1 (by rw [hω];exact one_pos)
  have hM:MapsTo (fun w:ℂ=>ω*w) (ball (0:ℂ) 1) (ball 0 1):=fun w hw=>
    mem_ball_zero_iff.2 (by rw [norm_mul,hω,one_mul];exact mem_ball_zero_iff.1 hw)
  have hM':MapsTo (fun w:ℂ=>ω⁻¹*w) (ball (0:ℂ) 1) (ball 0 1):=fun w hw=>
    mem_ball_zero_iff.2 (by rw [norm_mul,norm_inv,hω,inv_one,one_mul];exact mem_ball_zero_iff.1 hw)
  have h1:=dd_map (show DifferentiableOn ℂ (fun w:ℂ=>ω*w) (ball 0 1) by fun_prop) hM hu hv
  have h2:=dd_map (show DifferentiableOn ℂ (fun w:ℂ=>ω⁻¹*w) (ball 0 1) by fun_prop) hM'
    (mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 hu))) (mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 hv)))
  simp only [←mul_assoc,inv_mul_cancel₀ hω0,one_mul] at h2
  exact le_antisymm h1 h2

theorem actual_strip_cs_dd {h:ℝ}(hh:0<h){z w:ℂ}(hz:z∈S h)(hw:w∈S h):
    dd (cs h z) (cs h w)=dist (stripHp h hh z hz) (stripHp h hh w hw):=by
  have hc(z:ℂ)(hz:z∈S h):cs h z=I*ycay UpperHalfPlane.I (stripHp h hh z hz):=by
    dsimp [cs,ycay,stripHp]
    simp only [UpperHalfPlane.coe_I,conj_I,sub_neg_eq_add,mul_div_assoc]
  rw [hc z hz,hc w hw,actual_dd_unit_rotation norm_I (norm_ycay_lt _ _) (norm_ycay_lt _ _),dd_ycay]

theorem actual_lifted_strip_exact_dd {P Q:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (L:ActualLiftedEnd P Q h){z w:ℂ}(hz:z∈S h)(hw:w∈S h):
    dd (L.T' z) (L.T' w)=dist (stripHp h hh z hz) (stripHp h hh w hw):=by
  let F:ℂ→ℂ:=fun u=>L.T' (ds h u)
  let G:ℂ→ℂ:=fun u=>cs h (L.T u)
  have hFd:DifferentiableOn ℂ F (ball 0 1):=L.diff'.comp (ds_diff h) (fun z hz=>ds_mem hh hz)
  have hFm:MapsTo F (ball (0:ℂ) 1) (ball 0 1):=L.maps'.comp (fun z hz=>ds_mem hh hz)
  have hGd:DifferentiableOn ℂ G (ball 0 1):=(cs_diff hh).comp L.diff L.maps
  have hGm:MapsTo G (ball (0:ℂ) 1) (ball 0 1):=fun z hz=>cs_mem hh (L.maps hz)
  have h1:=dd_map hFd hFm (mem_ball_zero_iff.1 (cs_mem hh hz)) (mem_ball_zero_iff.1 (cs_mem hh hw))
  have h2:=dd_map hGd hGm (mem_ball_zero_iff.1 (L.maps' hz)) (mem_ball_zero_iff.1 (L.maps' hw))
  change dd (L.T' (ds h (cs h z))) (L.T' (ds h (cs h w)))≤_ at h1
  rw [ds_cs hh hz,ds_cs hh hw] at h1
  change dd (cs h (L.T (L.T' z))) (cs h (L.T (L.T' w)))≤_ at h2
  rw [L.right z hz,L.right w hw] at h2
  exact (le_antisymm h1 h2).trans (actual_strip_cs_dd hh hz hw)

/-- An entire marked source-axis deck loop of e turns has uniform
hyperbolic displacement at most πe/m when the actual h≥m. -/
theorem actual_lifted_middle_deck_distance {P Q:ℂ→ℂ}{h m:ℝ}(hm:0<m)(hmh:m≤h)
    (L:ActualLiftedEnd P Q h){z:ℂ}(hz:z.im=h/2){e:ℕ}:
    dd (L.T' z) (L.T' (z+(e:ℂ)))≤π*(e:ℝ)/m:=by
  have hh:=hm.trans_le hmh
  have hzS:z∈S h:=by rw [show S h={z:ℂ|0<z.im∧z.im<h} from rfl];exact ⟨by rw[hz];positivity,by rw[hz];linarith⟩
  have hwS:z+(e:ℂ)∈S h:=by simpa [S] using hzS
  rw [actual_lifted_strip_exact_dd hh L hzS hwS]
  let u:=stripHp h hh z hzS
  let v:=stripHp h hh (z+(e:ℂ)) hwS
  have hX:(π*z/h:ℂ).im=π/2:=by rw [div_ofReal_im,im_ofReal_mul,hz];field_simp
  have hY:(π*(z+(e:ℂ))/h:ℂ).im=π/2:=by rw [div_ofReal_im,im_ofReal_mul,add_im,natCast_im,add_zero,hz];field_simp
  have hRe:u.re=v.re:=by
    change (exp (π*z/h)).re=(exp (π*(z+(e:ℂ))/h)).re
    rw [Complex.exp_re,Complex.exp_re,hX,hY,Real.cos_pi_div_two,mul_zero,mul_zero]
  rw [UpperHalfPlane.dist_of_re_eq hRe,Real.dist_eq]
  have hUi:u.im=Real.exp ((π*z/h:ℂ).re):=by
    change (exp (π*z/h)).im=_
    rw [Complex.exp_im,hX,Real.sin_pi_div_two,mul_one]
  have hVi:v.im=Real.exp ((π*(z+(e:ℂ))/h:ℂ).re):=by
    change (exp (π*(z+(e:ℂ))/h)).im=_
    rw [Complex.exp_im,hY,Real.sin_pi_div_two,mul_one]
  rw [hUi,hVi,Real.log_exp,Real.log_exp,div_ofReal_re,div_ofReal_re,re_ofReal_mul,re_ofReal_mul,add_re,natCast_re]
  have hEq:π*z.re/h-π*(z.re+(e:ℝ))/h= -(π*(e:ℝ)/h):=by ring
  rw [hEq,abs_neg,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hm hmh

end GeneralMultibrot.ActualNormalizedFilledEnd
