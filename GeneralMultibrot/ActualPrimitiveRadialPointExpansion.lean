/- Physical local point-to-disk expansion in a fixed plane Jordan
chart, supported inside a strictly larger round disk of radius R. The
inner removed radius grows from 0 to 1. Both inverse and all parameter
maps are explicit; this uses no universal AF ideal end. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function unitInterval
namespace GeneralMultibrot.ActualPrimitiveRadialPointExpansion
set_option maxHeartbeats 2400000
variable (R:ℝ)(hR:1<R)
def newR(s r:ℝ):ℝ:=r+s*max 0 (1-r/R)
def oldR(r:ℝ):ℝ:=r-max 0 ((R-r)/(R-1))
def push(s:ℝ)(z:ℂ):ℂ:=((newR R s ‖z‖/‖z‖:ℝ):ℂ)*z
def pull(z:ℂ):ℂ:=((oldR R ‖z‖/‖z‖:ℝ):ℂ)*z
include hR in
theorem newR_inner {s r:ℝ}(hr:r≤R):newR R s r=s+(R-s)*r/R:=by
  rw [newR,max_eq_right (sub_nonneg.2 ((div_le_one (zero_lt_one.trans hR)).2 hr))]
  field_simp;ring
include hR in
theorem newR_outer {s r:ℝ}(hr:R≤r):newR R s r=r:=by
  rw [newR,max_eq_left (sub_nonpos.2 ((one_le_div (zero_lt_one.trans hR)).2 hr))];ring
include hR in
theorem oldR_inner {r:ℝ}(hr:r≤R):oldR R r=R*(r-1)/(R-1):=by
  rw [oldR,max_eq_right (div_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hR.le))]
  field_simp;ring
include hR in
theorem oldR_outer {r:ℝ}(hr:R≤r):oldR R r=r:=by
  rw [oldR,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (sub_nonneg.2 hR.le))];ring

theorem newR_ge {s r:ℝ}(hs:0≤s):r≤newR R s r:=le_add_of_nonneg_right (mul_nonneg hs (le_max_left _ _))
include hR in
theorem newR_gt_s {s r:ℝ}(hs:s≤1)(hr:0<r):s<newR R s r:=by
  rcases le_total r R with h|h
  · rw [newR_inner R hR h]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.2 (hs.trans_lt hR)) hr) (zero_lt_one.trans hR))
  · rw [newR_outer R hR h];exact hs.trans_lt (hR.trans_le h)
include hR in
theorem newR_inside_iff {s r:ℝ}(hs:s≤1):newR R s r<R↔r<R:=by
  rcases lt_or_ge r R with hr|hr
  · rw [newR_inner R hR hr.le]
    have hp:0<(R-s)/R:=div_pos (sub_pos.2 (hs.trans_lt hR)) (zero_lt_one.trans hR)
    have he:(R-s)*r/R=((R-s)/R)*r:=by ring
    rw [he]
    constructor
    · exact fun _=>hr
    · intro _
      have hlt:=mul_lt_mul_of_pos_left hr hp
      have hEq:((R-s)/R)*R=R-s:=div_mul_cancel₀ _ (zero_lt_one.trans hR).ne'
      rw [hEq] at hlt;linarith
  · rw [newR_outer R hR hr]
include hR in
theorem oldR_pos {r:ℝ}(hr:1<r):0<oldR R r:=by
  rcases le_total r R with h|h
  · rw [oldR_inner R hR h];positivity
  · rw [oldR_outer R hR h];linarith
include hR in
theorem oldR_newR {r:ℝ}(hr:0<r):oldR R (newR R 1 r)=r:=by
  rcases lt_or_ge r R with h|h
  · have hu: newR R 1 r<R:=(newR_inside_iff R hR (le_refl (1:ℝ))).2 h
    rw [oldR_inner R hR hu.le,newR_inner R hR h.le]
    field_simp;ring
  · rw [newR_outer R hR h,oldR_outer R hR h]
include hR in
theorem newR_oldR {r:ℝ}(hr:1<r):newR R 1 (oldR R r)=r:=by
  rcases lt_or_ge r R with h|h
  · have hle:oldR R r≤r:=sub_le_self _ (le_max_left _ _)
    rw [newR_inner R hR (hle.trans h.le),oldR_inner R hR h.le]
    field_simp;ring
  · rw [oldR_outer R hR h,newR_outer R hR h]

theorem push_norm {s:ℝ}(hs:0≤s){z:ℂ}(hz:z≠0):‖push R s z‖=newR R s ‖z‖:=by
  have hp:0<‖z‖:=norm_pos_iff.2 hz
  rw [push,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (hp.le.trans (newR_ge R hs)) hp.le),div_mul_cancel₀ _ hp.ne']
include hR in
theorem pull_norm {z:ℂ}(hz:1<‖z‖):‖pull R z‖=oldR R ‖z‖:=by
  rw [pull,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (oldR_pos R hR hz).le (one_pos.trans hz).le),div_mul_cancel₀ _ (one_pos.trans hz).ne']
include hR in
theorem push_one_gt {z:ℂ}(hz:z≠0):1<‖push R 1 z‖:=by
  rw [push_norm R zero_le_one hz];exact newR_gt_s R hR le_rfl (norm_pos_iff.2 hz)

theorem push_zero {z:ℂ}(hz:z≠0):push R 0 z=z:=by
  simp [push,newR,norm_ne_zero_iff.2 hz]
include hR in
theorem push_fixed {s:ℝ}{z:ℂ}(hz:R≤‖z‖):push R s z=z:=by
  have hn:(‖z‖:ℝ)≠0:=(zero_lt_one.trans (hR.trans_le hz)).ne'
  rw [push,newR_outer R hR hz,div_self hn,Complex.ofReal_one,one_mul]
include hR in
theorem pull_fixed {z:ℂ}(hz:R≤‖z‖):pull R z=z:=by
  have hn:(‖z‖:ℝ)≠0:=(zero_lt_one.trans (hR.trans_le hz)).ne'
  rw [pull,oldR_outer R hR hz,div_self hn,Complex.ofReal_one,one_mul]
include hR in
theorem push_pull {z:ℂ}(hz:1<‖z‖):push R 1 (pull R z)=z:=by
  have hp:0<oldR R ‖z‖:=oldR_pos R hR hz
  have hz0:0<‖z‖:=one_pos.trans hz
  have hN:=pull_norm R hR hz
  rw [push,hN,newR_oldR R hR hz,pull,←mul_assoc,←Complex.ofReal_mul,
    show ‖z‖/oldR R ‖z‖*(oldR R ‖z‖/‖z‖)=1 by field_simp,Complex.ofReal_one,one_mul]
include hR in
theorem pull_push {z:ℂ}(hz:z≠0):pull R (push R 1 z)=z:=by
  have hz0:0<‖z‖:=norm_pos_iff.2 hz
  have hp:0<newR R 1 ‖z‖:=hz0.trans_le (newR_ge R zero_le_one)
  rw [pull,push_norm R zero_le_one hz,oldR_newR R hR hz0,push,←mul_assoc,←Complex.ofReal_mul,
    show ‖z‖/newR R 1 ‖z‖*(newR R 1 ‖z‖/‖z‖)=1 by field_simp,Complex.ofReal_one,one_mul]

theorem push_joint_cont:ContinuousOn (fun x : ℝ × ℂ => push R x.1 x.2) (univ ×ˢ (({0} : Set ℂ)ᶜ)):=by
  have h:Continuous (fun x : ℝ × ℂ => newR R x.1 ‖x.2‖):=by dsimp [newR];fun_prop
  let X:Set (ℝ × ℂ):=univ ×ˢ (({0} : Set ℂ)ᶜ)
  have hn:∀x∈X,‖x.2‖≠0:=fun x hx=>norm_ne_zero_iff.2 hx.2
  exact (Complex.continuous_ofReal.comp_continuousOn (h.continuousOn.div (continuous_norm.comp continuous_snd).continuousOn hn)).mul continuous_snd.continuousOn

theorem pull_cont:ContinuousOn (pull R) {z:ℂ|1<‖z‖}:=by
  have h:Continuous (fun z:ℂ=>oldR R ‖z‖):=by dsimp [oldR];fun_prop
  exact (Complex.continuous_ofReal.comp_continuousOn (h.continuousOn.div continuous_norm.continuousOn
    (fun z hz=>(one_pos.trans hz).ne'))).mul continuous_id.continuousOn
end GeneralMultibrot.ActualPrimitiveRadialPointExpansion
#print axioms GeneralMultibrot.ActualPrimitiveRadialPointExpansion.push_pull
#print axioms GeneralMultibrot.ActualPrimitiveRadialPointExpansion.pull_push
