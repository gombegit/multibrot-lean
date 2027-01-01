/- Literal Poincaré distance contraction for a marked inverse map
along the actual radial geodesic in the covering disk. -/
module
public import GeneralMultibrot.ActualRadialHyperbolicContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory (pd pd_zero)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem radialLog_dd_zero {z:ℂ}(hz:‖z‖<1):
    dd 0 z=radialLog ‖z‖:=by
  rw [dd,pd_zero,radialLog,Real.log_div (by linarith[norm_nonneg z]) (by linarith)]

theorem actual_radial_disk_map_contraction {G:ℂ→ℂ}
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    {z:ℂ}(hz:‖z‖<1){k:ℝ}(hk:0≤k)
    (hCon:∀x∈Icc (0:ℝ) 1,
      ‖deriv G ((x:ℂ)*z)‖*(1-‖(x:ℂ)*z‖^2)≤k*(1-‖G ((x:ℂ)*z)‖^2)):
    dd 0 (G z)≤k*dd 0 z:=by
  by_cases hz0:z=0
  · simp [hz0,hG0,dd_self]
  let r:=‖z‖
  have hr:0<r:=norm_pos_iff.2 hz0
  let u:=z/(r:ℂ)
  have hu:‖u‖=1:=by simp [u,r,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,hr.ne']
  have hou:(r:ℂ)*u=z:=by dsimp[u];field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  let g:ℝ→ℂ:=fun x=>G ((x:ℂ)*u)
  have hnorm:∀x∈Icc (0:ℝ) r,‖(x:ℂ)*u‖=x:=by
    intro x hx
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1,hu,mul_one]
  have hMap:MapsTo (fun x:ℝ=>(x:ℂ)*u) (Icc (0:ℝ) r) (ball (0:ℂ) 1):=by
    intro x hx
    apply mem_ball_zero_iff.2
    rw [hnorm x hx]
    exact hx.2.trans_lt hz
  have hgC:ContinuousOn g (Icc 0 r):=hG.continuousOn.comp (by fun_prop) hMap
  have hg0:g 0=0:=by simp [g,hG0]
  have hgN:∀x∈Icc (0:ℝ) r,‖g x‖<1:=fun x hx=>mem_ball_zero_iff.1 (hGm (hMap hx))
  have hgD:∀x∈Ioo (0:ℝ) r,HasDerivAt g (deriv G ((x:ℂ)*u)*u) x:=by
    intro x hx
    have hD:=((hG.differentiableAt (isOpen_ball.mem_nhds (hMap ⟨hx.1.le,hx.2.le⟩))).hasDerivAt).comp
      (x:ℂ) ((hasDerivAt_id (x:ℂ)).mul_const u)
    simpa [g,one_mul] using hD.comp_ofReal
  have hgCon:∀x∈Ioo (0:ℝ) r,‖deriv g x‖*(1-x^2)≤k*(1-‖g x‖^2):=by
    intro x hx
    have hxr:x/r∈Icc (0:ℝ) 1:=⟨div_nonneg hx.1.le hr.le,(div_le_one₀ hr).2 hx.2.le⟩
    have hE:((x/r:ℝ):ℂ)*z=(x:ℂ)*u:=by
      push_cast;dsimp[u];field_simp [Complex.ofReal_ne_zero.2 hr.ne']
    have H:=hCon (x/r) hxr
    rw [hE,hnorm x ⟨hx.1.le,hx.2.le⟩] at H
    rw [(hgD x hx).deriv,norm_mul,hu,mul_one]
    exact H
  have hh:=actual_radial_log_contraction hr.le hz hk hgC hg0 hgN
    (fun x hx=>(hgD x hx).differentiableAt) hgCon
  have hGr:g r=G z:=by simp [g,hou]
  rw [hGr] at hh
  rw [radialLog_dd_zero (mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 hz))),radialLog_dd_zero hz]
  exact hh

end GeneralMultibrot.ActualCircleEnergySeparation
