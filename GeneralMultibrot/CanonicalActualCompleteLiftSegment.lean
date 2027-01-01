/-
Private general-degree Multibrot AL8.1/8.2/9.2. The measured
partial lifted foliation constructed from a true nonproper sewn
immersion retains exactly the ordinary Euclidean arclength of
each actual complete lifted leaf, through every positive-time
open segment. Thus the true marked sheet's unit metric length
is a bound for the actual F.len, not an unrelated path estimate.
-/
module
public import GeneralMultibrot.CanonicalActualPartialLiftFlow
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.CanonicalActualFiniteGapClosure

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.CanonicalFullContinuum (actualContactSubpath actual_contact_affine_mem_open)
noncomputable section
namespace GeneralMultibrot.CanonicalActualCompleteLiftSegment
set_option maxHeartbeats 1200000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}

/-- The exact true complete source leaf of the joint-open
analytic lift, with derivative taken in the original height. -/
def actualLiftedLeaf (A:∀i,MarkedInitialLift (X i) (q i) f D)(ell:Fin m×ℝ):ℝ→ℂ:=
  fun t=>(A ell.1).endpoint (linePt ell.2 t)

theorem actual_lifted_leaf_differentiable (A:∀i,MarkedInitialLift (X i) (q i) f D)
    {ell:Fin m×ℝ}(hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good):
    DifferentiableOn ℝ (actualLiftedLeaf A ell) Ipar:=by
  exact (((A ell.1).actual_partial_lift_open_holomorphic.2.2.1).restrictScalars ℝ).comp
    (by unfold linePt;fun_prop) (fun t ht=>hComplete t ht)

theorem actual_lifted_leaf_deriv (A:∀i,MarkedInitialLift (X i) (q i) f D)
    {ell:Fin m×ℝ}(hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    {t:ℝ}(ht:t∈Ipar):deriv (actualLiftedLeaf A ell) t=deriv (A ell.1).endpoint (linePt ell.2 t)*Complex.I:=by
  have hGood:linePt ell.2 t∈(A ell.1).Good:=hComplete t ht
  have hD:=((A ell.1).actual_partial_lift_open_holomorphic.2.2.1.differentiableAt
    ((A ell.1).actual_partial_lift_open_holomorphic.1.mem_nhds hGood)).hasDerivAt
  have hDer:HasDerivAt (linePt ell.2) Complex.I t:=by
    change HasDerivAt (fun u:ℝ=>(ell.2:ℂ)+(u:ℂ)*Complex.I) Complex.I t
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I).const_add (ell.2:ℂ)
  have he:deriv ((A ell.1).endpoint∘linePt ell.2) t=Complex.I•deriv (A ell.1).endpoint (linePt ell.2 t):=(hD.scomp t hDer).deriv
  change deriv ((A ell.1).endpoint∘linePt ell.2) t=deriv (A ell.1).endpoint (linePt ell.2 t)*Complex.I
  rw [he,smul_eq_mul,mul_comm]

/-- Exact F.len on the original positive-height interval. The
source Euclidean metric is chosen (g=id in the actual flow
construction), so F.pos/speed reflect the true sewn source
surface, including all global physical sheets. -/
theorem actual_complete_lifted_segment_length (A:∀i,MarkedInitialLift (X i) (q i) f D)
    {μ:Measure (Fin m×ℝ)}{ν:Measure ℂ}{κ:ℝ≥0∞}(F:Flow μ ν κ)
    {ell:Fin m×ℝ}(hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    (hPos:∀t∈Ipar,F.pos (ell,t)=actualLiftedLeaf A ell t)
    (hSpeed:∀t∈Ipar,F.speed (ell,t)=‖deriv (A ell.1).endpoint (linePt ell.2 t)‖ₑ)
    {p r:ℝ}(hp:0≤p)(hpr:p<r)(hr:r≤1){ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t=>actualLiftedLeaf A ell (p+t*(r-p))) Ipar,
      F.len ρ ell (Ioo p r)=length (smoothCurve (fun t=>actualLiftedLeaf A ell (p+t*(r-p))) sd.continuousOn) ρ:=by
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_length (actual_lifted_leaf_differentiable A hComplete) hp hpr hr hρ
  refine ⟨sd,?_⟩
  rw [hLen]
  unfold Flow.len
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht':t∈Ipar:=⟨hp.trans_lt ht.1,ht.2.trans_le hr⟩
  change ρ (F.pos (ell,t))*F.speed (ell,t)=‖deriv (actualLiftedLeaf A ell) t‖ₑ*ρ (actualLiftedLeaf A ell t)
  rw [hPos t ht',hSpeed t ht',actual_lifted_leaf_deriv A hComplete ht',enorm_mul,
    show ‖Complex.I‖ₑ=1 by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],mul_one,mul_comm]

/-- The literal topological contact gap of the actual completed
lift is its normalized smooth physical segment, with the exact
original height parameter and metric measure. Thus a class or
near-end certificate for this literal gap applies to the actual
flow segment used by length-area. -/
theorem actual_lifted_literal_gap_length (A:∀i,MarkedInitialLift (X i) (q i) f D)
    {μ:Measure (Fin m×ℝ)}{ν:Measure ℂ}{κ:ℝ≥0∞}(F:Flow μ ν κ)
    {ell:Fin m×ℝ}(hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    (hPos:∀t∈Ipar,F.pos (ell,t)=actualLiftedLeaf A ell t)
    (hSpeed:∀t∈Ipar,F.speed (ell,t)=‖deriv (A ell.1).endpoint (linePt ell.2 t)‖ₑ)
    (γ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t=actualLiftedLeaf A ell t)
    (st:I×I)(hst:st.1<st.2){ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ):
    ∃(β:ℝ→ℂ)(βd:DifferentiableOn ℝ β Ipar),MapsTo β Ipar D∧
      (∀t∈Ioo (0:I) 1,β t=actualContactSubpath γ st t)∧
      F.len ρ ell (Ioo (st.1:ℝ) (st.2:ℝ))=length (smoothCurve β βd.continuousOn) ρ:=by
  obtain ⟨sd,hLen⟩:=actual_complete_lifted_segment_length A F hComplete hPos hSpeed st.1.2.1
    (show (st.1:ℝ)<(st.2:ℝ) from hst) st.2.2.2 hρ
  let β:ℝ→ℂ:=fun t=>actualLiftedLeaf A ell ((st.1:ℝ)+t*((st.2:ℝ)-(st.1:ℝ)))
  have hTm(t:ℝ)(ht:t∈Ipar):((st.1:ℝ)+t*((st.2:ℝ)-(st.1:ℝ)))∈Ipar:=by
    let v:I:=⟨t,ht.1.le,ht.2.le⟩
    have hv:v∈Ioo (0:I) 1:=ht
    have hIn:=actual_contact_affine_mem_open hst hv
    have hEq:((Icc.convexComb st.1 st.2 v:I):ℝ)=(st.1:ℝ)+t*((st.2:ℝ)-(st.1:ℝ)):=by rw [Icc.coe_convexComb];change (1-t)*(st.1:ℝ)+t*(st.2:ℝ)=_;ring
    rw [←hEq]
    have hL:(st.1:ℝ)<(Icc.convexComb st.1 st.2 v:I):=hIn.1
    have hR:((Icc.convexComb st.1 st.2 v:I):ℝ)<(st.2:ℝ):=hIn.2
    exact ⟨st.1.2.1.trans_lt hL,hR.trans_le st.2.2.2⟩
  refine ⟨β,sd,fun t ht=>?_,?_,hLen⟩
  · exact (A ell.1).actual_partial_lift_open_holomorphic.2.2.2.1 (hComplete _ (hTm t ht))
  · intro t ht
    have hIn:=actual_contact_affine_mem_open hst ht
    have hInt:Icc.convexComb st.1 st.2 t∈Ioo (0:I) 1:=by
      change 0<((Icc.convexComb st.1 st.2 t:I):ℝ)∧((Icc.convexComb st.1 st.2 t:I):ℝ)<1
      have hL:(st.1:ℝ)<(Icc.convexComb st.1 st.2 t:I):=hIn.1
      have hR:((Icc.convexComb st.1 st.2 t:I):ℝ)<(st.2:ℝ):=hIn.2
      exact ⟨st.1.2.1.trans_lt hL,hR.trans_le st.2.2.2⟩
    change β t=γ (Icc.convexComb st.1 st.2 t)
    rw [hγ _ hInt]
    change actualLiftedLeaf A ell ((st.1:ℝ)+(t:ℝ)*((st.2:ℝ)-(st.1:ℝ)))=actualLiftedLeaf A ell (Icc.convexComb st.1 st.2 t)
    congr 1
    rw [Icc.coe_convexComb]
    ring

end GeneralMultibrot.CanonicalActualCompleteLiftSegment
