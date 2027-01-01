/- A genuine filled annular chart in the normalized unit disk
cannot have a tiny compact cap and bounded height simultaneously.
The round outer annulus is compared by exact winding-one inclusion,
not an assumed modulus monotonicity for different holes. -/
module
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularAnalyticLift
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.AnnularMarking
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 3000000

theorem actual_normalized_ring_radius_lower {K:Set ℂ}(hK:IsCompact K)
    (A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hKr:K⊆closedBall (0:ℂ) r):
    Real.exp (-(2*π*A.h))≤r:=by
  obtain ⟨Q,AQ,hQs,hQf,hQw⟩:=A.vertical_view isOpen_ball hK
  let m:=(-Real.log r)/(2*π)
  have hm:0<m:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity)
  let P:ℂ→ℂ:=fun z=>(r:ℂ)*exp (2*(π:ℂ)*z)
  have hPd:DifferentiableOn ℂ P (verticalStrip m):=by dsimp[P];fun_prop
  have hNorm:∀z:ℂ,‖P z‖=r*Real.exp (2*π*z.re):=by
    intro z
    dsimp[P]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,norm_exp]
    simp [mul_re]
  have hPm:MapsTo P (verticalStrip m) (ball (0:ℂ) 1\K):=by
    intro z hz
    have hA:r<‖P z‖:=by rw [hNorm];exact lt_mul_of_one_lt_right hr (Real.one_lt_exp_iff.2 (by positivity [hz.1]))
    have hB:‖P z‖<1:=by
      rw [hNorm]
      have H:2*π*z.re< -Real.log r:=(mul_lt_mul_of_pos_left hz.2 (by positivity)).trans_eq (by dsimp[m];field_simp <;> ring)
      calc
        _<r*Real.exp (-Real.log r):=mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 H) hr
        _=1:=by rw [Real.exp_neg,Real.exp_log hr,mul_inv_cancel₀ hr.ne']
    refine ⟨mem_ball_zero_iff.2 hB,fun H=>not_le_of_gt hA (mem_closedBall_zero_iff.1 (hKr H))⟩
  have hPp:∀z∈verticalStrip m,P (z+I)=P z:=by
    intro z hz
    dsimp[P]
    rw [show 2*(π:ℂ)*(z+I)=2*(π:ℂ)*z+2*π*I by ring,exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hPf:∀z∈verticalStrip m,∀w∈verticalStrip m,P z=P w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    dsimp[P] at he
    have he':Complex.exp (2*(π:ℂ)*w)=Complex.exp (2*(π:ℂ)*z):=
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') he).symm
    obtain ⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.1 he'
    refine ⟨n,?_⟩
    apply mul_left_cancel₀ (show (2:ℂ)*(π:ℂ)≠0 by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    linear_combination hn
  let a:ℂ:=((m/2:ℝ):ℂ)
  have ha:a∈verticalStrip m:=by simp [a,verticalStrip,half_pos hm,half_lt_self hm]
  let L:ℝ→ℂ:=fun t=>(Real.log r:ℂ)+2*(π:ℂ)*(a+(t:ℂ)*I)
  have hW:WindingWitness (fun t:ℝ=>P (a+(t:ℂ)*I)) 0 1 L:=by
    refine ⟨by dsimp[L];fun_prop,?_,?_⟩
    · intro t ht
      dsimp[L,P]
      rw [exp_add,←Complex.ofReal_exp,Real.exp_log hr,sub_zero]
    · dsimp[L];push_cast;ring
  obtain ⟨T,hTd,_,hTm,_,hTp⟩:=actual_marked_annular_lift AQ hQs hQf
    (fun z hz H=>(AQ.maps hz).2 (H ▸ h0)) (hQw 0 h0) hPd hPm hPp hPf ha hW
  have H:=strip_degree_bound hm (show 0<(1:ℝ) by norm_num) hTd hTm
    (fun z hz=>by simpa only [Int.cast_one,ofReal_one,one_mul] using hTp z hz 1)
  have H':-Real.log r≤2*π*A.h:=by
    rw [one_mul] at H
    exact (div_le_iff₀ (by positivity :0<2*π)).1 H |>.trans_eq (by ring)
  rw [←Real.exp_log hr]
  exact Real.exp_le_exp.2 (by linarith)

theorem actual_normalized_ring_diameter_lower {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nontrivial)
    (A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K):
    Real.exp (-(2*π*A.h))≤Metric.diam K:=by
  let r:=Metric.diam K
  have hr:0<r:=Metric.diam_pos hKn hK.isBounded
  by_cases hr1:r<1
  · exact actual_normalized_ring_radius_lower hK A h0 hr hr1
      (fun z hz=>mem_closedBall_zero_iff.2 (by simpa using Metric.dist_le_diam_of_mem hK.isBounded hz h0))
  · exact (Real.exp_le_one_iff.2 (by exact neg_nonpos.2 (mul_nonneg (by positivity) A.chart.af.h_pos.le))).trans (le_of_not_gt hr1)

end GeneralMultibrot.ActualCircleEnergySeparation
