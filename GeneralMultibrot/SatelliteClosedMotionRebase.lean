/- SPDX-License-Identifier: Apache-2.0
Rebase a genuine global holomorphic motion at any interior parameter.
The transition time is the actual disk automorphism and tends to zero
as its two physical parameter coordinates approach one another. -/
module
public import GeneralMultibrot.ActualMotionClosedDiscUniform
public import GeneralMultibrot.ActualBasinBlaschke

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteClosedMotionRebase
noncomputable section
set_option maxHeartbeats 1000000

lemma moebius_base_zero {a:ℂ} (ha:‖a‖<1):m a a=0:=by simp [m]

lemma moebius_neg_zero (a:ℂ):m (-a) 0=a:=by simp [m]

lemma moebius_joint_cont {a b:ℂ} (ha:‖a‖<1) (hb:‖b‖<1):
    ContinuousAt (fun p:ℂ × ℂ=>m p.1 p.2) (a,b) := by
  have hDen : 1-(starRingEnd ℂ) a*b≠0:=by
    intro h
    have hN:=congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,Complex.norm_conj] at hN
    nlinarith [norm_nonneg a,norm_nonneg b]
  unfold m
  fun_prop (disch := exact hDen)

def rebase (M:Motion) (a:ℂ) (ha:‖a‖<1):Motion where
  H:=fun s=>(M.H a).symm.trans (M.H (m (-a) s))
  start:=by intro z; simp [Homeomorph.trans_apply,moebius_neg_zero]
  hol:=by
    intro z
    exact (M.hol ((M.H a).symm z)).comp
      (m_holo (by simpa using ha)) (m_maps (by simpa using ha))
  cont:=by
    let f:ℂ × ℂ→ℂ × ℂ:=fun p=>(m (-a) p.1,(M.H a).symm p.2)
    have hf:ContinuousOn f (ball (0:ℂ) 1×ˢuniv):=by
      apply ContinuousOn.prodMk
      · exact ((m_holo (by simpa using ha)).continuousOn.comp continuousOn_fst (fun p hp=>hp.1))
      · exact (M.H a).symm.continuous.comp_continuousOn continuousOn_snd
    exact M.cont.comp hf (fun p hp=>⟨m_maps (by simpa using ha) hp.1,mem_univ _⟩)
  cont_symm:=by
    let f:ℂ × ℂ→ℂ × ℂ:=fun p=>(m (-a) p.1,p.2)
    have hf:ContinuousOn f (ball (0:ℂ) 1×ˢuniv):=by
      apply ContinuousOn.prodMk
      · exact ((m_holo (by simpa using ha)).continuousOn.comp continuousOn_fst (fun p hp=>hp.1))
      · exact continuousOn_snd
    exact (M.H a).continuous.comp_continuousOn (M.cont_symm.comp hf
      (fun p hp=>⟨m_maps (by simpa using ha) hp.1,mem_univ _⟩))

theorem rebase_transition (M:Motion) {a b:ℂ} (ha:‖a‖<1) (hb:‖b‖<1):
    (rebase M a ha).H (m a b)=(M.H a).symm.trans (M.H b):=by
  change (M.H a).symm.trans (M.H (m (-a) (m a b)))=_
  rw [m_inv ha (mem_ball_zero_iff.2 hb)]

end
end GeneralMultibrot.SatelliteClosedMotionRebase
