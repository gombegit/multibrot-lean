/- Recovered elementary all-degree nonzero limit critical value for
a boundary-model hybrid class. -/
module
public import GeneralMultibrot.Base
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero

theorem actual_small_parameter_ball (d:ℕ)(hd:2≤d):ball (0:ℂ) (1/4)⊆multibrotSet d:=by
  intro a ha
  have hA:‖a‖<1/4:=mem_ball_zero_iff.1 ha
  have hOrb:∀n,‖criticalOrbit d a n‖≤1/2:=by
    intro n
    induction n with
    |zero=>simp
    |succ n ih=>
      rw[criticalOrbit_succ]
      have hP:‖criticalOrbit d a n‖^d≤‖criticalOrbit d a n‖^2:=
        pow_le_pow_of_le_one (norm_nonneg _) (ih.trans (by norm_num)) hd
      have hQ:‖criticalOrbit d a n‖^2≤(1/2:ℝ)^2:=
        pow_le_pow_left₀ (norm_nonneg _) ih 2
      exact (norm_add_le _ _).trans (by rw[norm_pow];linarith)
  exact (mem_multibrotSet_iff hd).2 (fun n=>(hOrb n).trans (by norm_num))

theorem actual_boundary_model_parameter_nonzero {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈frontier (multibrotSet d)):a≠0:=by
  intro he
  subst a
  have h0:(0:ℂ)∈interior (multibrotSet d):=
    mem_interior.2 ⟨ball (0:ℂ) (1/4),actual_small_parameter_ball d hd,isOpen_ball,mem_ball_self (by norm_num)⟩
  exact ha.2 h0

theorem actual_boundary_label_nonzero {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈frontier (multibrotSet d)){g:ℂ→ℂ}{J:ℂ≃ₜℂ}
    (hJ0:J 0=0)(hConj:J (g 0)=criticalIter d a (J 0)):g 0≠0:=by
  intro he
  rw[he,hJ0] at hConj
  have hA:0=a:=by simpa[criticalIter,zero_pow (by omega:d≠0)] using hConj
  exact actual_boundary_model_parameter_nonzero hd ha hA.symm

end GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
