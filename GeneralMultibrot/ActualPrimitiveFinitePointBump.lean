/- Literal small finite-point-motion bump in the complex plane. The
inverse exists by a genuine contraction, uniformly in close source
and target points. No ambient isotopy extension theorem is assumed. -/
module
public import GeneralMultibrot.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
namespace GeneralMultibrot.ActualPrimitiveFinitePointBump
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000

def cut(r:ℝ)(x z:ℂ):ℝ:=max 0 (1-dist z x/r)
def bump(r:ℝ)(x y z:ℂ):ℂ:=z+(cut r x z) • (y-x)

theorem bump_continuous(r:ℝ):Continuous (fun p:(ℂ × ℂ) × ℂ=>bump r p.1.1 p.1.2 p.2):=by
  unfold bump cut
  fun_prop

theorem bump_off {r:ℝ}(hr:0<r)(x y z:ℂ)(hz:r≤dist z x):bump r x y z=z:=by
  have h:1-dist z x/r≤0:=by rw[sub_nonpos];exact (one_le_div hr).2 hz
  simp[bump,cut,max_eq_left h]

theorem bump_center(r:ℝ)(x y:ℂ):bump r x y x=y:=by simp[bump,cut,add_sub_cancel_left]

theorem cut_lip {r:ℝ}(hr:0<r)(x z w:ℂ):
    |cut r x z-cut r x w|≤dist z w/r:=by
  have h:=abs_le.1 (abs_dist_sub_le z w x)
  have h0:0≤dist z w/r:=div_nonneg dist_nonneg hr.le
  have hL: (1-dist z x/r)-(1-dist w x/r)≤dist z w/r:=by
    rw[show (1-dist z x/r)-(1-dist w x/r)=(dist w x-dist z x)/r by ring]
    exact div_le_div_of_nonneg_right (by linarith[h.1]) hr.le
  have hR:-(dist z w/r)≤(1-dist z x/r)-(1-dist w x/r):=by
    rw[show (1-dist z x/r)-(1-dist w x/r)=(dist w x-dist z x)/r by ring,←neg_div]
    exact div_le_div_of_nonneg_right (by linarith[h.2]) hr.le
  unfold cut
  apply abs_le.2
  rcases le_total 0 (1-dist z x/r) with hZ|hZ <;> rcases le_total 0 (1-dist w x/r) with hW|hW
  · rw[max_eq_right hZ,max_eq_right hW];exact ⟨hR,hL⟩
  · rw[max_eq_right hZ,max_eq_left hW];constructor <;> linarith
  · rw[max_eq_left hZ,max_eq_right hW];constructor <;> linarith
  · rw[max_eq_left hZ,max_eq_left hW];constructor <;> linarith

theorem actual_bump_perturb_lip {r:ℝ}(hr:0<r){x y:ℂ}(hy:dist y x≤r/2):
    LipschitzWith (1/2) (fun z=>cut r x z • (y-x)):=by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw[dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←dist_eq_norm]
  calc
    _≤(dist z w/r)*(r/2):=mul_le_mul (cut_lip hr x z w) hy dist_nonneg (by positivity)
    _=_:=by norm_num <;> field_simp <;> ring

theorem actual_small_point_bump {r:ℝ}(hr:0<r){x y:ℂ}(hy:dist y x≤r/2):
    IsHomeomorph (bump r x y):=by
  let q:ℂ→ℂ:=fun z=>cut r x z • (y-x)
  have hq:LipschitzWith (1/2) q:=actual_bump_perturb_lip hr hy
  have hc:Continuous (bump r x y):=by unfold bump cut;fun_prop
  have hi:Injective (bump r x y):=by
    intro z w he
    have hEq:z-w=q w-q z:=by
      change z+q z=w+q w at he
      linear_combination he
    have hL:=hq.dist_le_mul w z
    rw[dist_eq_norm,dist_comm w z,dist_eq_norm,←hEq] at hL
    norm_num at hL
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith[norm_nonneg (z-w)]))
  have hs:Surjective (bump r x y):=by
    intro w
    let G:ℂ→ℂ:=fun z=>w-q z
    have hG:ContractingWith (1/2) G:=by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun z z'=>?_⟩
      dsimp[G]
      rw[dist_eq_norm,sub_sub_sub_cancel_left,←dist_eq_norm,dist_comm (q z')]
      exact hq.dist_le_mul z z'
    obtain ⟨z,hz,_⟩:=hG.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨z,?_⟩
    change w-q z=z at hz
    change z+q z=w
    linear_combination -hz
  exact ⟨hc,(fun A hA=>hA.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) hc.continuousOn hi.injOn rfl),hi,hs⟩

end GeneralMultibrot.ActualPrimitiveFinitePointBump
