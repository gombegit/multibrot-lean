/- Exact reciprocal-log coordinate transfer for the physical sibling collar. -/
module
public import GeneralMultibrot.UnboundedSiblingParameterChartMatch
public import GeneralMultibrot.UnboundedSiblingExtendedT
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full coord)
open UnboundedParameterChart (T)
open SibP (Tq)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

theorem reciprocal_of_localization {P ψ : ℂ→ℂ} {s RT B:ℝ}
    {q:ℕ} {a μ:ℂ}
    (hEq:EqOn P ψ (ball (1:ℂ) s))(hμ:μ∈ball (1:ℂ) s)
    (ha:P μ=a)(hlog:Complex.log μ≠0)
    (hT:‖T (Complex.log μ)-(q:ℂ)‖≤B)(hq:RT+B<(q:ℝ)):
    ∃ Z:ℂ,RT<‖Z‖∧a=coord ψ Z∧‖Z-(q:ℂ)‖≤B := by
  have hμ0:μ≠0:=by
    intro h;subst μ;exact hlog Complex.log_zero
  let Z:=T (Complex.log μ)
  have hZ:Z≠0:=div_ne_zero Complex.two_pi_I_ne_zero hlog
  have hZlog:2*π*I/Z=Complex.log μ:=by
    change (2*(Real.pi:ℂ)*I)/(2*(Real.pi:ℂ)*I/Complex.log μ)=Complex.log μ
    rw [div_div_cancel₀ Complex.two_pi_I_ne_zero]
  have hb:=norm_add_le Z ((q:ℂ)-Z)
  rw [show Z+((q:ℂ)-Z)=(q:ℂ) by ring,Complex.norm_natCast,norm_sub_rev (q:ℂ) Z] at hb
  have hZb:RT<‖Z‖:=by
    change ‖Z-(q:ℂ)‖≤B at hT
    linarith
  refine ⟨Z,hZb,?_,hT⟩
  rw [coord,hZlog,Complex.exp_log hμ0,←hEq hμ,ha]

theorem center_log_of_localization {P ψ : ℂ→ℂ} {s B:ℝ}
    {q:ℕ} {a μ:ℂ}
    (hEq:EqOn P ψ (ball (1:ℂ) s))(hμ:μ∈ball (1:ℂ) s)
    (ha:P μ=a)(hlog:Complex.log μ≠0)
    (hT:‖T (Complex.log μ)-(q:ℂ)‖≤B):
    ∃ v τ:ℂ,Tq q v τ∧‖τ‖≤B∧a=ψ (exp v) := by
  have hμ0:μ≠0:=by intro h;subst μ;exact hlog Complex.log_zero
  refine ⟨Complex.log μ,T (Complex.log μ)-(q:ℂ),?_,hT,?_⟩
  · rw [Tq,T];ring
  · rw [Complex.exp_log hμ0,←hEq hμ,ha]

end GeneralMultibrot.ActualSibling21
