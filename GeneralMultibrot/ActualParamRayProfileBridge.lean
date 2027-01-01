/- Private research development.
Equality of the new actual parameter arc coordinate and the true
physical exterior strip coordinate already used by barrier topology. -/
module
public import GeneralMultibrot.ParamRayActualArcs
public import GeneralMultibrot.UnboundedHardBarrierProfiles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ActualParamRayExterior GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.UnboundedHardBarrierProfiles
namespace GeneralMultibrot.ActualParamRayProfileBridge
set_option maxHeartbeats 600000
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

theorem actual_exterior_inverse_agrees {Φ:ℂ→ℂ}
    (P:ExtMap Deg.hd Φ) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c) {w:ℂ} (hw:1<‖w‖) :
    Φ w=E.chart.symm w := by
  have hc : Φ w∉multibrotSet Deg.d := by
    have h : Φ w∈Φ '' ({x:ℂ | 1<‖x‖}:Set ℂ) := mem_image_of_mem Φ hw
    rwa [P.image] at h
  have hwT : w∈E.chart.target := by rwa [E.target_eq]
  have hc' : E.chart.symm w∉multibrotSet Deg.d := by
    have h:=E.chart.map_target hwT
    rwa [E.source_eq] at h
  have hCoord : parameterPhi Deg.d Deg.hd (E.chart.symm w)=w := by
    rw [←hE];exact E.chart.right_inv hwT
  exact (actual_parameter_chart_bij_and_connected Deg.d Deg.hd).1.injOn hc hc'
    ((P.coord w hw).trans hCoord.symm)

theorem actual_param_rayG_eq_strip {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {G θ:ℝ} (hG:0<G) :
    ParamRays.rayG Φ θ G=parameterStrip E (G,θ) := by
  unfold ParamRays.rayG parameterStrip
  have he : stripExp (G,θ)=exp ((G:ℂ)+2*π*I*θ) := by
    unfold stripExp; congr 1; apply Complex.ext <;> simp [stripComplex,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he]
  exact actual_exterior_inverse_agrees P E hE (by rw [norm_exp,Real.one_lt_exp_iff];simpa using hG)

theorem actual_param_rayPt_eq_depthPoint {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (n:ℕ) (θ s:ℝ) :
    ParamRays.rayPt Φ n θ s=depthPoint n E θ s :=
  actual_param_rayG_eq_strip P E hE (height_pos Deg.hd s)

end GeneralMultibrot.ActualParamRayProfileBridge
