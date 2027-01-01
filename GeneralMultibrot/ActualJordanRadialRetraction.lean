/- Physical radial clamps for an arbitrary true Jordan disk, by
actual Schoenflies homeomorphism. The inner push avoids its deleted
central point, fixes the whole exterior, and never moves a point
of the disk beyond its own physical frontier. -/
module
public import GeneralMultibrot.ActualPlanarLevelArch
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
namespace GeneralMultibrot.ActualJordanRadialRetraction
set_option maxHeartbeats 6000000

structure DiskCoordinates (U:Set ℂ) where
  e:ℂ≃ₜℂ
  inside:e '' ball 0 1=U
  closed:e '' closedBall 0 1=closure U
  circle:e '' sphere 0 1=frontier U

theorem disk_coordinates_exists {U:Set ℂ} (hU:TauCeti.IsJordanDomain U):Nonempty (DiskCoordinates U):=by
  have hJ:=hU.isJordanCurve_frontier
  have he:U=TauCeti.filledHull (frontier U)\frontier U:=hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hU.isOpen hU.isBounded
  have hcl:closure U=TauCeti.filledHull (frontier U):=(congrArg closure he).trans hJ.closure_filledHull_sdiff
  obtain ⟨e,hS,hB,hC⟩:=hJ.exists_homeomorph_image_sphere
  exact ⟨⟨e,hB.trans he.symm,hC.trans hcl.symm,hS⟩⟩

namespace DiskCoordinates
variable {U:Set ℂ} (D:DiskCoordinates U)

theorem inside_iff(z:ℂ):z∈U↔‖D.e.symm z‖<1:=by
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩:=D.inside.symm ▸ hz
    simpa using mem_ball_zero_iff.1 hw
  · intro hz
    have hm:z∈D.e '' ball 0 1:=⟨D.e.symm z,mem_ball_zero_iff.2 hz,D.e.apply_symm_apply z⟩
    exact D.inside ▸ hm

theorem closed_iff(z:ℂ):z∈closure U↔‖D.e.symm z‖≤1:=by
  rw [←D.closed]
  constructor
  · rintro ⟨w,hw,rfl⟩;simpa using mem_closedBall_zero_iff.1 hw
  · intro hz;exact ⟨D.e.symm z,mem_closedBall_zero_iff.2 hz,D.e.apply_symm_apply z⟩

theorem circle_iff(z:ℂ):z∈frontier U↔‖D.e.symm z‖=1:=by
  rw [←D.circle]
  constructor
  · rintro ⟨w,hw,rfl⟩;simpa using mem_sphere_zero_iff_norm.1 hw
  · intro hz;exact ⟨D.e.symm z,mem_sphere_zero_iff_norm.2 hz,D.e.apply_symm_apply z⟩

def center:ℂ:=D.e 0

theorem center_inside:D.center∈U:=by rw [D.inside_iff];simp [center]

/-- Radially clamp the entire outer plane toward its closed disk. -/
def outerClamp(z:ℂ):ℂ:=D.e (D.e.symm z / ((max 1 ‖D.e.symm z‖:ℝ):ℂ))

/-- Radially push the punctured disk outward to its physical boundary. -/
def innerClamp(z:ℂ):ℂ:=D.e (D.e.symm z / ((min 1 ‖D.e.symm z‖:ℝ):ℂ))

theorem outerClamp_continuous:Continuous D.outerClamp:=by
  have hd:Continuous (fun z:ℂ=>((max 1 ‖D.e.symm z‖:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_norm.comp D.e.symm.continuous))
  exact D.e.continuous.comp (D.e.symm.continuous.div₀ hd (fun z=>ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'))

theorem outerClamp_closed(z:ℂ):D.outerClamp z∈closure U:=by
  rw [D.closed_iff]
  unfold outerClamp
  rw [D.e.symm_apply_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)),div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

theorem outerClamp_fix {z:ℂ}(hz:z∈closure U):D.outerClamp z=z:=by
  have he:‖D.e.symm z‖≤1:=(D.closed_iff z).1 hz
  simp [outerClamp,max_eq_left he]

theorem outerClamp_frontier {z:ℂ}(hz:z∉closure U):D.outerClamp z∈frontier U:=by
  have he:1<‖D.e.symm z‖:=lt_of_not_ge (fun hn=>hz ((D.closed_iff z).2 hn))
  rw [D.circle_iff]
  unfold outerClamp
  rw [D.e.symm_apply_apply,max_eq_right he.le,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_pos.trans he),div_self (one_pos.trans he).ne']

theorem innerClamp_continuousOn:ContinuousOn D.innerClamp ({D.center}ᶜ:Set ℂ):=by
  have hd:Continuous (fun z:ℂ=>((min 1 ‖D.e.symm z‖:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp (continuous_const.min (continuous_norm.comp D.e.symm.continuous))
  have hn(z:ℂ)(hz:z∈({D.center}ᶜ:Set ℂ)):D.e.symm z≠0:=by
    intro he
    apply hz
    change z=D.center
    rw [center,←he,D.e.apply_symm_apply]
  exact D.e.continuous.continuousOn.comp (D.e.symm.continuous.continuousOn.div₀ hd.continuousOn
    (fun z hz=>ofReal_ne_zero.2 (lt_min one_pos (norm_pos_iff.2 (hn z hz))).ne')) (mapsTo_univ _ _)

theorem innerClamp_outside {z:ℂ}(hz:z≠D.center):D.innerClamp z∉U:=by
  have hn:D.e.symm z≠0:=fun he=>hz (by rw [center,←he,D.e.apply_symm_apply])
  have hpos:0<min 1 ‖D.e.symm z‖:=lt_min one_pos (norm_pos_iff.2 hn)
  rw [D.inside_iff]
  unfold innerClamp
  rw [D.e.symm_apply_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  exact not_lt_of_ge ((le_div_iff₀ hpos).2 (by simpa using min_le_right 1 ‖D.e.symm z‖))

theorem innerClamp_fix {z:ℂ}(hz:z∉U):D.innerClamp z=z:=by
  have he:1≤‖D.e.symm z‖:=le_of_not_gt (fun h=>hz ((D.inside_iff z).2 h))
  simp [innerClamp,min_eq_left he]

theorem innerClamp_frontier {z:ℂ}(hz:z∈U)(hn:z≠D.center):D.innerClamp z∈frontier U:=by
  have he:‖D.e.symm z‖<1:=(D.inside_iff z).1 hz
  have hn':D.e.symm z≠0:=fun eq=>hn (by rw [center,←eq,D.e.apply_symm_apply])
  have hp:0<‖D.e.symm z‖:=norm_pos_iff.2 hn'
  rw [D.circle_iff]
  unfold innerClamp
  rw [D.e.symm_apply_apply,min_eq_right he.le,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']

end DiskCoordinates
end GeneralMultibrot.ActualJordanRadialRetraction
