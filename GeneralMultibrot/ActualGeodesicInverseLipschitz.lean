/- Exact Poincaré geodesic contraction, not pseudo-distance.
Conjugate both endpoints by genuine disk automorphisms, transport
the literal density derivative inequality, and integrate radially. -/
module
public import GeneralMultibrot.ActualRadialInverseLipschitz
public import GeneralMultibrot.ActualDiskPunctureCurvature
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_mob_exact_metric {a z:ℂ}(ha:‖a‖<1)(hz:‖z‖<1):
    ‖deriv (mob a) z‖*(1-‖z‖^2)=1-‖mob a z‖^2:=by
  let D:=ball (0:ℂ) 1
  have C:=ActualDiskPunctureCurvature.disk_univ
  have hU:Univ D id:=⟨C.diff,C.maps,C.deriv_ne,C.lift⟩
  have hM:=univ_mob hU ha
  have hMc:CanonicalHyperbolic.Univ D (mob a):=⟨hM.diff,hM.maps,hM.deriv_ne,hM.lift⟩
  have H:=hMc.lam_mul isOpen_ball (mem_ball_zero_iff.2 hz)
  change lam D (mob a z)*‖deriv (mob a) z‖=2/(1-‖z‖^2) at H
  have hzM:=norm_mob_lt ha hz
  rw [ActualDiskPunctureCurvature.lam_disk (mem_ball_zero_iff.2 hzM)] at H
  have h₁:0<1-‖z‖^2:=by nlinarith[norm_nonneg z]
  have h₂:0<1-‖mob a z‖^2:=by nlinarith[norm_nonneg (mob a z)]
  have h:2*‖deriv (mob a) z‖/(1-‖mob a z‖^2)=2/(1-‖z‖^2):=by
    simpa [div_mul_eq_mul_div] using H
  have hEq:2*‖deriv (mob a) z‖*(1-‖z‖^2)=2*(1-‖mob a z‖^2):=
    (div_eq_div_iff h₂.ne' h₁.ne').1 h
  linarith

theorem actual_geodesic_disk_map_contraction {G:ℂ→ ℂ}
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    {a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1){k:ℝ}(hk:0≤k)
    (hCon:∀x∈Icc (0:ℝ) 1,
      let z:=mob a ((x:ℂ)*mob (-a) b)
      ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2)):
    dd (G a) (G b)≤k*dd a b:=by
  let v:=mob (-a) b
  have hv:‖v‖<1:=mob_neg_lt ha hb
  have hgA:‖G a‖<1:=mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 ha))
  have hgAN:‖-G a‖<1:=by simpa using hgA
  let H:=fun w:ℂ=>mob (-G a) (G (mob a w))
  have hHd:DifferentiableOn ℂ H (ball 0 1):=
    (differentiableOn_mob hgAN).comp (hG.comp (differentiableOn_mob ha) (mapsTo_mob ha))
      (hGm.comp (mapsTo_mob ha))
  have hHm:MapsTo H (ball 0 1) (ball 0 1):=
    (mapsTo_mob hgAN).comp (hGm.comp (mapsTo_mob ha))
  have hH0:H 0=0:=by simp [H,mob_zero,mob]
  have hHC:∀x∈Icc (0:ℝ) 1,‖deriv H ((x:ℂ)*v)‖*(1-‖(x:ℂ)*v‖^2)≤
      k*(1-‖H ((x:ℂ)*v)‖^2):=by
    intro x hx
    let w:ℂ:=(x:ℂ)*v
    have hw:‖w‖<1:=by
      dsimp[w];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt hv
    have hm₁:‖mob a w‖<1:=norm_mob_lt ha hw
    have hmG:‖G (mob a w)‖<1:=mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 hm₁))
    have I₁:=actual_mob_exact_metric ha hw
    have I₂:=actual_mob_exact_metric hgAN hmG
    have hChain:deriv H w=deriv (mob (-G a)) (G (mob a w))*(deriv G (mob a w)*deriv (mob a) w):=by
      exact (((differentiableOn_mob hgAN _ (mem_ball_zero_iff.2 hmG)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hmG))).hasDerivAt.comp w
        (((hG _ (mem_ball_zero_iff.2 hm₁)).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hm₁))).hasDerivAt.comp w
          (((differentiableOn_mob ha _ (mem_ball_zero_iff.2 hw)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).hasDerivAt))).deriv
    change ‖deriv H w‖*(1-‖w‖^2)≤k*(1-‖H w‖^2)
    rw [hChain,norm_mul,norm_mul]
    calc
      _=‖deriv (mob (-G a)) (G (mob a w))‖*(‖deriv G (mob a w)‖*(‖deriv (mob a) w‖*(1-‖w‖^2))):=by ring
      _=‖deriv (mob (-G a)) (G (mob a w))‖*(‖deriv G (mob a w)‖*(1-‖mob a w‖^2)):=by rw [I₁]
      _≤‖deriv (mob (-G a)) (G (mob a w))‖*(k*(1-‖G (mob a w)‖^2)):=
        mul_le_mul_of_nonneg_left (hCon x hx) (norm_nonneg _)
      _=k*(1-‖H w‖^2):=by rw [mul_left_comm,I₂]
  have Hbound:=actual_radial_disk_map_contraction hHd hHm hH0 hv hk hHC
  have hvE:mob a v=b:=mob_neg_mob ha hb
  have hHv:H v=mob (-G a) (G b):=by simp [H,hvE]
  rw [hHv,←dd_mob,←dd_mob] at Hbound
  exact Hbound

end GeneralMultibrot.ActualCircleEnergySeparation
