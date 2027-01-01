/- Recovery reconstruction: genuine local analytic vertical and
affine-gap derivative, requiring only the true partial-lift open
interval rather than a fabricated complete leaf. -/
module
public import GeneralMultibrot.ActualALLiteralFlowLength
public import GeneralMultibrot.CanonicalActualCompleteLiftSegment
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualALLiteralFlowLength GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualALPartialLeafSmooth
set_option maxHeartbeats 2700000
variable {W:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
variable (A:MarkedInitialLift W q f D)(x:ℝ)
def vertical(t:ℝ):ℂ:=A.endpoint (linePt x t)
variable {u v:ℝ}(huv:u<v)
variable (hGood:∀t∈Ioo u v,linePt x t∈A.Good)
include hGood in
theorem actual_partial_vertical_diff:DifferentiableOn ℝ (vertical A x) (Ioo u v):=
  (A.actual_partial_lift_open_holomorphic.2.2.1.restrictScalars ℝ).comp
    (by unfold linePt;fun_prop) hGood

theorem actual_partial_vertical_deriv {t:ℝ}(ht:linePt x t∈A.Good):
    deriv (vertical A x) t=deriv A.endpoint (linePt x t)*Complex.I:=by
  have hD:=((A.actual_partial_lift_open_holomorphic.2.2.1).differentiableAt
    (A.actual_partial_lift_open_holomorphic.1.mem_nhds ht)).hasDerivAt
  have hLine:HasDerivAt (linePt x) Complex.I t:=by
    change HasDerivAt (fun u:ℝ=>(x:ℂ)+(u:ℂ)*I) Complex.I t
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I).const_add (x:ℂ)
  have he:deriv (A.endpoint∘linePt x) t=Complex.I•deriv A.endpoint (linePt x t):=(hD.scomp t hLine).deriv
  change deriv (A.endpoint∘linePt x) t=_
  rw[he,smul_eq_mul,mul_comm]
include hGood in
theorem actual_partial_vertical_deriv_cont:ContinuousOn (deriv (vertical A x)) (Ioo u v):=by
  have hA:=A.actual_partial_lift_open_holomorphic
  have he:ContinuousOn (fun t=>deriv A.endpoint (linePt x t)*Complex.I) (Ioo u v):=
    (((hA.2.2.1.analyticOnNhd hA.1).deriv.continuousOn).comp
      (by unfold linePt;fun_prop) hGood).mul continuousOn_const
  exact he.congr (fun t ht=>actual_partial_vertical_deriv A x (hGood t ht))

def affineGap(t:ℝ):ℂ:=vertical A x (u+t*(v-u))
include huv hGood in
theorem actual_partial_affine_gap_deriv:
    (∀t∈Ioo (0:ℝ) 1,HasDerivAt (affineGap A x (u:=u) (v:=v)) (deriv (affineGap A x (u:=u) (v:=v)) t) t)∧
    ContinuousOn (deriv (affineGap A x (u:=u) (v:=v))) (Ioo 0 1):=by
  let T:ℝ→ℝ:=fun t=>u+t*(v-u)
  have hT:MapsTo T (Ioo (0:ℝ) 1) (Ioo u v):=by
    intro t ht
    constructor <;> dsimp[T] <;>
      nlinarith[mul_pos ht.1 (sub_pos.2 huv),mul_pos (sub_pos.2 ht.2) (sub_pos.2 huv)]
  have hTD(t:ℝ):HasDerivAt T (v-u) t:=by
    convert (hasDerivAt_const t u).add ((hasDerivAt_id' t).mul_const (v-u)) using 1 <;> first | rfl | simp
  have hDer(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt (affineGap A x (u:=u) (v:=v))
      ((v-u) • deriv (vertical A x) (T t)) t:=
    ((actual_partial_vertical_diff A x hGood).differentiableAt (isOpen_Ioo.mem_nhds (hT ht))).hasDerivAt.scomp t (hTD t)
  refine ⟨fun t ht=>(hDer t ht).differentiableAt.hasDerivAt,?_⟩
  have hTC:Continuous T:=by unfold T;fun_prop
  have hc₂ : ContinuousOn (fun t : ℝ => deriv (vertical A x) (T t)) (Ioo (0:ℝ) 1) :=
    (actual_partial_vertical_deriv_cont A x hGood).comp hTC.continuousOn hT
  have hc : ContinuousOn (fun t : ℝ => (v-u) • deriv (vertical A x) (T t)) (Ioo (0:ℝ) 1) := hc₂.const_smul (v-u)
  exact hc.congr (fun t ht=>(hDer t ht).deriv)

variable {Λ:Type}[MeasurableSpace Λ]{μ:Measure Λ}{ν:Measure ℂ}{κ:ℝ≥0∞}(F:Flow μ ν κ)(ℓ:Λ)
variable (hPos:∀t∈Ioo u v,F.pos (ℓ,t)=vertical A x t)
variable (hSpeed:∀t∈Ioo u v,F.speed (ℓ,t)=‖deriv A.endpoint (linePt x t)‖ₑ)
include huv hGood hPos hSpeed in
theorem actual_partial_gap_metric_transfer {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hTest:1≤∫⁻t in Ioo (0:ℝ) 1,ρ (affineGap A x (u:=u) (v:=v) t)*‖deriv (affineGap A x (u:=u) (v:=v)) t‖ₑ):
    1≤F.len ρ ℓ (Ioo u v):=by
  have h:=actual_projected_gap_flow_length F id ℓ huv (actual_partial_vertical_diff A x hGood) Subset.rfl hPos
    (fun t ht=>by rw[hSpeed t ht,actual_partial_vertical_deriv A x (hGood t ht),enorm_mul,
      show ‖Complex.I‖ₑ=1 by rw[←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],mul_one]) hρ hTest
  simpa only[comp_id] using h
end GeneralMultibrot.ActualALPartialLeafSmooth
