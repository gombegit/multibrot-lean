/-
Private general-degree Multibrot. The actual initial-domain
lifts of the canonical rectangles define genuine partial
measured foliation. Their lifted images are disjoint in the
SOURCE surface coordinate because their target rectangles
are disjoint. Physical projection may be many-to-one; the
metric area is the actual sheet-count Jacobian, not area of
the physical image counted once.
-/
module
public import GeneralMultibrot.CanonicalActualPartialLiftDomain
public import GeneralMultibrot.HolomorphicImmersionArea
public import GeneralMultibrot.TauCeti.Analysis.Complex.Determinant

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.HolomorphicImmersionArea
set_option maxHeartbeats 1200000

/-- Signed physical Jacobian of the actual holomorphic immersion. -/
theorem actual_holomorphic_metric_jacobian {D:Set ℂ} (hD:IsOpen D)
    {g:ℂ→ℂ} (hg:DifferentiableOn ℂ g D) {z:ℂ} (hz:z∈D) :
    ‖fderiv ℝ g z‖^2=(fderiv ℝ g z).det ∧ (fderiv ℝ g z).det=‖deriv g z‖^2 := by
  have hd:HasDerivAt g (deriv g z) z:=(hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have hr:=hd.hasFDerivAt.restrictScalars ℝ
  have hdet:(fderiv ℝ g z).det=‖deriv g z‖^2:=by
    rw [hr.fderiv,←ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,ContinuousLinearMap.det_restrictScalars_smulRight_one]
  refine ⟨?_,hdet⟩
  rw [hdet,hr.fderiv,ContinuousLinearMap.norm_restrictScalars,←hd.hasFDerivAt.fderiv,
    ←norm_deriv_eq_norm_fderiv]

/-- Exact physical source-surface measure for the lifted
flow, with actual multiplicity of the holomorphic projection. -/
theorem actual_projection_AN_eq_jacobian {D:Set ℂ} (hD:IsOpen D)
    {g:ℂ→ℂ} (hg:DifferentiableOn ℂ g D) :
    AN g D=(volume.restrict D).withDensity (jacobianDensity g) := by
  ext E hE
  rw [AN,withDensity_apply _ hE,withDensity_apply _ hE,Measure.restrict_restrict hE]
  apply setLIntegral_congr_fun (hE.inter hD.measurableSet)
  intro z hz
  change ENNReal.ofReal ((fderiv ℝ g z).det)=jacobianDensity g z
  rw [(actual_holomorphic_metric_jacobian hD hg hz.2).2,jacobianDensity,
    ENNReal.ofReal_pow (norm_nonneg _),←ofReal_norm]

/-- True actual partial rectangular lift distribution. No
global lift existence is assumed, and every liftable positive
height is included. The original height parameters and
transverse mass are unchanged. -/
theorem actual_partial_rectangular_flow {m:ℕ} (X:Fin m→ℝ)
    (q:Fin m→ℂ→ℂ) {f g:ℂ→ℂ} {D:Set ℂ} (hD:IsOpen D)
    (A:∀ i,MarkedInitialLift (X i) (q i) f D)
    (hqI:∀ i,InjOn (q i) (Bx (X i)))
    (hqD:∀ i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
    (hg:DifferentiableOn ℂ g D) :
    let L:Set ((Fin m×ℝ)×ℝ):={z|linePt z.1.2 z.2∈(A z.1.1).Good}
    ∃ F:Flow (lm X) ((volume.restrict D).withDensity (jacobianDensity g)) 1,
      (∀ z∈L,F.pos z=(A z.1.1).endpoint (linePt z.1.2 z.2))∧
      (∀ z∈L,F.speed z=‖deriv g (F.pos z) * deriv (A z.1.1).endpoint (linePt z.1.2 z.2)‖ₑ)∧
      ∀ z∉L,F.speed z=0 := by
  let O:=fun i=>(A i).Good
  let Q:=fun i=>(A i).endpoint
  let L:Set ((Fin m×ℝ)×ℝ):={z|linePt z.1.2 z.2∈O z.1.1}
  have hO:∀ i,IsOpen (O i):=fun i=>(A i).actual_partial_lift_open_holomorphic.1
  have hOB:∀ i,O i⊆Bx (X i):=fun i=>(A i).actual_partial_lift_open_holomorphic.2.1
  have hQ:∀ i,DifferentiableOn ℂ (Q i) (O i):=fun i=>(A i).actual_partial_lift_open_holomorphic.2.2.1
  have hQD:∀ i,MapsTo (Q i) (O i) D:=fun i=>(A i).actual_partial_lift_open_holomorphic.2.2.2.1
  have hQE:∀ i z,z∈O i→f (Q i z)=q i z :=
    fun i=>(A i).actual_partial_lift_open_holomorphic.2.2.2.2
  have hQI:∀ i,InjOn (Q i) (O i):=by
    intro i z hz w hw e
    exact hqI i (hOB i hz) (hOB i hw) ((hQE i z hz).symm.trans ((congrArg f e).trans (hQE i w hw)))
  have hDis:∀ i j,i≠j→Disjoint (Q i '' O i) (Q j '' O j):=by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    apply disjoint_left.mp (hqD i j hij) (mem_image_of_mem _ (hOB i hz))
    exact ⟨w,hOB j hw,(hQE j w hw).symm.trans ((congrArg f e).trans (hQE i z hz))⟩
  have hLm:MeasurableSet L:=by
    have he:L=⋃i:Fin m,{z:((Fin m×ℝ)×ℝ)|z.1.1=i∧linePt z.1.2 z.2∈O i}:=by
      ext z;constructor
      · intro hz;exact mem_iUnion.mpr ⟨z.1.1,rfl,hz⟩
      · intro hz;obtain ⟨i,hi,hz⟩:=mem_iUnion.mp hz;simpa only [L,mem_ofPred_eq,hi] using hz
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    exact ((measurableSet_singleton i).preimage (measurable_fst.comp measurable_fst)).inter
      ((hO i).measurableSet.preimage (show Measurable (fun z:((Fin m×ℝ)×ℝ)=>linePt z.1.2 z.2) from by unfold linePt;fun_prop))
  have hdil:∀z∈D,‖fderiv ℝ g z‖^2≤(1:ℝ)*(fderiv ℝ g z).det:=by
    intro z hz
    rw [(actual_holomorphic_metric_jacobian hD hg hz).1,one_mul]
  obtain ⟨F,hPos,hSpeed,hOut⟩:=exists_flowO (X:=X) (q:=Q) (O:=O) (V:=D) (g:=g) (κ:=1)
    hO hOB hQ hQI hDis zero_le_one hdil (D:=L) hLm
    (fun z hz=>hz) (fun z hz=>hQD z.1.1 hz)
  have hArea:=actual_projection_AN_eq_jacobian hD hg
  let F₀:Flow (lm X) ((volume.restrict D).withDensity (jacobianDensity g)) 1 :=
    ⟨F.pos,F.speed,F.pos_meas,F.speed_meas,fun S hS=>by simpa [hArea] using F.area_le S hS⟩
  refine ⟨F₀,fun z hz=>hPos z hz,?_,hOut⟩
  intro z hz
  have hG:=hg.differentiableAt (hD.mem_nhds (hQD z.1.1 hz))
  have hDer:=hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [show F₀.speed z=F.speed z from rfl,hSpeed z hz]
  change ENNReal.ofReal ‖fderiv ℝ g (Q z.1.1 (linePt z.1.2 z.2))
      (deriv (Q z.1.1) (linePt z.1.2 z.2)*I)‖=
    ‖deriv g (F₀.pos z)*deriv (Q z.1.1) (linePt z.1.2 z.2)‖ₑ
  rw [hDer.fderiv,show F₀.pos z=Q z.1.1 (linePt z.1.2 z.2) from hPos z hz]
  simp [Complex.norm_I,ofReal_norm,mul_comm]

end GeneralMultibrot.CanonicalJointOpenLift
