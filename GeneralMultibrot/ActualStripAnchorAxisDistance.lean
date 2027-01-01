/- Uniform actual Poincare distance from a marked strip point to
its true middle axis whenever its relative height is bounded away
from zero. Scale and translate the strip to unit height and use
the compact vertical interval under the actual disk chart; this
avoids any boundary value or explicit strip-density integration. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
public import GeneralMultibrot.ActualGlobalGeodesicMiddle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_strip_vertical_axis_distance {c:ℝ}(hc:0<c)(hc1:c≤1/2):
    ∃B:ℝ,0≤B∧∀{h:ℝ}(hh:0<h){T:ℂ→ℂ}
      (hTd:DifferentiableOn ℂ T (S h))(hTm:MapsTo T (S h) (ball 0 1))
      {z:ℂ}(hz:z∈S h)(hzC:c≤z.im/h)(hzL:z.im/h≤1/2),
      dd (T z) (T ((z.re:ℂ)+(h/2:ℝ)*I))≤B:=by
  let a:ℂ:=cs 1 ((1/2:ℝ)*I)
  have ha:a∈ball (0:ℂ) 1:=cs_mem one_pos (by norm_num [S])
  let f:ℝ→ℝ:=fun t=>dd (cs 1 ((t:ℂ)*I)) a
  have htS:∀t∈Icc c (1/2),(t:ℂ)*I∈S 1:=by
    intro t ht
    change 0<((t:ℂ)*I).im∧((t:ℂ)*I).im<1
    simp [mul_im]
    exact ⟨hc.trans_le ht.1,by linarith [ht.2]⟩
  have htD:∀t∈Icc c (1/2),cs 1 ((t:ℂ)*I)∈ball (0:ℂ) 1:=fun t ht=>cs_mem one_pos (htS t ht)
  have hf:ContinuousOn f (Icc c (1/2)):=dd_continuousOn.comp
    ((cs_diff one_pos).continuousOn.comp (by fun_prop) htS |>.prodMk continuousOn_const)
    (fun t ht=>⟨htD t ht,ha⟩)
  obtain ⟨t,ht,hMax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hc1) hf
  let B:=f t
  have hB:0≤B:=dd_nonneg (mem_ball_zero_iff.1 (htD t ht)) (mem_ball_zero_iff.1 ha)
  refine ⟨B,hB,?_⟩
  intro h hh T hTd hTm z hz hzC hzL
  let w:ℂ:=cs 1 ((z.im/h:ℝ)*I)
  have hwS:((z.im/h:ℝ):ℂ)*I∈S 1:=htS _ ⟨hzC,hzL⟩
  have hw:w∈ball (0:ℂ) 1:=cs_mem one_pos hwS
  let F:ℂ→ℂ:=fun u=>T ((z.re:ℂ)+(h:ℂ)*ds 1 u)
  have hArg:MapsTo (fun u:ℂ=>(z.re:ℂ)+(h:ℂ)*ds 1 u) (ball 0 1) (S h):=by
    intro u hu
    have H:=ds_mem one_pos hu
    change 0<((z.re:ℂ)+(h:ℂ)*ds 1 u).im∧((z.re:ℂ)+(h:ℂ)*ds 1 u).im<h
    simp [mul_im]
    exact ⟨mul_pos hh H.1,by have:=mul_lt_mul_of_pos_left H.2 hh;simpa using this⟩
  have hFd:DifferentiableOn ℂ F (ball 0 1):=hTd.comp (by
    exact ((ds_diff 1).const_mul (h:ℂ)).const_add (z.re:ℂ)) hArg
  have hFm:MapsTo F (ball 0 1) (ball 0 1):=hTm.comp hArg
  have hFw:F w=T z:=by
    dsimp[F,w]
    rw [ds_cs one_pos hwS]
    congr 1
    apply Complex.ext <;> simp [mul_re,mul_im,hh.ne']
    field_simp
  have hFa:F a=T ((z.re:ℂ)+(h/2:ℝ)*I):=by
    dsimp[F,a]
    rw [ds_cs one_pos (by norm_num [S])]
    congr 1
    push_cast
    ring
  have H:=dd_map hFd hFm (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 ha)
  rw [hFw,hFa] at H
  exact H.trans (hMax (show z.im/h∈Icc c (1/2) from ⟨hzC,hzL⟩))

end GeneralMultibrot.ActualNormalizedFilledEnd
