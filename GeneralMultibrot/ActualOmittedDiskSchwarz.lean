/- Strict local Schwarz bound from omission of one genuine disk point
in a fixed compact subdisk. Exact logarithmic half-plane estimate
and uniformity are proved rather than asserted. -/
module
public import GeneralMultibrot.ActualRoundNestedDiskInclusion
public import GeneralMultibrot.AnalyticStripReflectionBound
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.AnalyticStripReflectionBound
namespace GeneralMultibrot.ActualOmittedDiskSchwarz

def omissionRatio (r:ℝ):ℝ:=(-2*r*Real.log r)/(1-r^2)

theorem omissionRatio_lt_one {r:ℝ}(hr:0<r)(h1:r<1):omissionRatio r<1:=by
  let x:=-Real.log r
  have hx:0<x:=by dsimp[x];exact neg_pos.2 (Real.log_neg hr h1)
  have H:=Real.self_lt_sinh_iff.2 hx
  have he:Real.exp x=r⁻¹:=by dsimp[x];rw [Real.exp_neg,Real.exp_log hr]
  have he':Real.exp (-x)=r:=by dsimp[x];rw [neg_neg,Real.exp_log hr]
  rw [Real.sinh_eq,he,he'] at H
  have H':2*r*x<1-r^2:=by
    have hT:=mul_lt_mul_of_pos_left H (show 0<2*r by positivity)
    have heq:2*r*((r⁻¹-r)/2)=1-r^2:=by field_simp <;> ring
    rw [heq] at hT
    exact hT
  unfold omissionRatio
  apply (div_lt_one (by nlinarith)).2
  convert H' using 1
  dsimp[x];ring

theorem omissionRatio_uniform {a:ℝ}(ha:0<a)(ha1:a<1):
    ∃c:ℝ,0≤c∧c<1∧∀r∈Icc (0:ℝ) a,omissionRatio r≤c:=by
  have hNum:Continuous (fun r:ℝ=>-2*r*Real.log r):=by
    convert Real.continuous_mul_log.const_mul (-2) using 1
    funext r;ring
  have hD:ContinuousOn (fun r:ℝ=>1-r^2) (Icc 0 a):=by fun_prop
  have hC:ContinuousOn omissionRatio (Icc 0 a):=
    hNum.continuousOn.div hD (fun r hr=>by nlinarith [hr.1,hr.2])
  obtain ⟨r,hr,hMax⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=a)).exists_isMaxOn ⟨0,by simp [ha.le]⟩ hC
  have h0:omissionRatio 0=0:=by simp [omissionRatio]
  have hM0:0≤omissionRatio r:=by rw [←h0];exact hMax ⟨le_rfl,ha.le⟩
  have hM1:omissionRatio r<1:=by
    by_cases h:r=0
    · rw [h,h0];norm_num
    · exact omissionRatio_lt_one (lt_of_le_of_ne hr.1 (Ne.symm h)) (hr.2.trans_lt ha1)
  exact ⟨omissionRatio r,hM0,hM1,fun r hr=>hMax hr⟩

theorem actual_omitted_disk_deriv_ratio {f:ℂ→ℂ}
    (hf:DifferentiableOn ℂ f (ball 0 1))(hm:MapsTo f (ball 0 1) (ball 0 1))(h0:f 0=0)
    {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    (hAvoid:∀z∈ball (0:ℂ) 1,f z≠a):
    ‖deriv f 0‖≤omissionRatio ‖a‖:=by
  let g:ℂ→ℂ:=fun z=>mob (-a) (f z)
  have han:‖-a‖<1:=by simpa using ha
  have hgd:DifferentiableOn ℂ g (ball 0 1):=(differentiableOn_mob han).comp hf hm
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=(mapsTo_mob han).comp hm
  have hgz:g 0=-a:=by simp [g,h0,mob_zero]
  have hgn:∀z∈ball (0:ℂ) 1,g z≠0:=by
    intro z hz h
    have H:mob a (g z)=f z:=mob_neg_mob ha (mem_ball_zero_iff.1 (hm hz))
    rw [h,mob_zero] at H
    exact hAvoid z hz H.symm
  obtain ⟨l,hl,he⟩:=GeneralMultibrot.UnboundedPLYLin.exists_log isOpen_ball (convex_ball (0:ℂ) 1) ⟨0,h00⟩ hgd hgn
  have hlre:∀z∈ball (0:ℂ) 1,0<(-l z).re:=by
    intro z hz
    have H:Real.exp (l z).re<1:=by
      rw [←Complex.norm_exp,he z hz]
      exact mem_ball_zero_iff.1 (hgm hz)
    rw [Complex.neg_re]
    exact neg_pos.2 (Real.exp_lt_one_iff.1 H)
  have hL:‖deriv l 0‖≤2*(-Real.log ‖a‖):=by
    have H:=right_half_plane_deriv_bound (r:=1) (z:=(0:ℂ)) one_pos hl.neg hlre
    rw [deriv.neg,norm_neg,mul_one] at H
    have hr:(l 0).re=Real.log ‖a‖:=by
      rw [←Real.log_exp (l 0).re,←Complex.norm_exp,he 0 h00,hgz,norm_neg]
    simpa [hr] using H
  have hgDer:deriv g 0=deriv l 0*g 0:=by
    have heq:g=ᶠ[𝓝 (0:ℂ)] fun z=>Complex.exp (l z):=by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
      exact (he z hz).symm
    rw [heq.deriv_eq]
    have hD:=((hl.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt.cexp).deriv
    rw [hD,he 0 h00,mul_comm]
  have hgDer':deriv g 0=((1-‖a‖^2:ℝ):ℂ)*deriv f 0:=by
    have hmDer:HasDerivAt (mob (-a)) ((1-‖-a‖^2:ℝ):ℂ) (f 0):=by
      rw [h0];exact hasDerivAt_mob (-a)
    have h:=hmDer.comp (0:ℂ)
      (show HasDerivAt f (deriv f 0) 0 from (hf.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt)
    change deriv (mob (-a)∘f) 0=_
    simpa [norm_neg] using h.deriv
  have hD:(1-‖a‖^2)*‖deriv f 0‖≤‖a‖*(2*(-Real.log ‖a‖)):=by
    have H:=congrArg norm (hgDer'.symm.trans hgDer)
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by nlinarith [norm_nonneg a]),
      hgz,norm_neg] at H
    rw [H,mul_comm]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  unfold omissionRatio
  apply (le_div_iff₀ (by nlinarith [norm_nonneg a])).2
  nlinarith [hD]

theorem actual_omitted_disk_uniform_deriv {a:ℝ}(ha:0<a)(ha1:a<1):
    ∃c:ℝ,0≤c∧c<1∧∀{f:ℂ→ℂ},
      DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (ball 0 1) → f 0=0 →
      ∀w:ℂ,‖w‖≤a → (∀z∈ball (0:ℂ) 1,f z≠w) → ‖deriv f 0‖≤c:=by
  obtain ⟨c,hc0,hc1,hc⟩:=omissionRatio_uniform ha ha1
  refine ⟨c,hc0,hc1,?_⟩
  intro f hf hm h0 w hw hAvoid
  have hw0:w≠0:=fun H=>hAvoid 0 h00 (h0.trans H.symm)
  exact (actual_omitted_disk_deriv_ratio hf hm h0 hw0 (hw.trans_lt ha1) hAvoid).trans
    (hc ‖w‖ ⟨norm_nonneg _,hw⟩)

end GeneralMultibrot.ActualOmittedDiskSchwarz
