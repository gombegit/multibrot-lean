/- The Borel indexed lift is not just measurable: on every literal
fixed horizontal coordinate and full initial vertical prefix its
actual fiber label remains a single continuous covering lift. The
first sample and numbered chart are constant along that prefix. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
open GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
namespace GeneralMultibrot.ActualPrimitivePseudoLiftRowContinuity
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S][MeasurableSpace X][BorelSpace X][MeasurableSpace S][BorelSpace S]
variable {P:S→X}{n:ℕ}(hP:IsCoveringMap P)
variable (Ω:Set (ℝ×ℝ))(f:C(Ω,X))(T:ℕ→Chart P n)(hT:∀z:X,∃k,z∈(T k).U)
variable (hΩ:IsOpen Ω)

include hΩ in
theorem actual_row_global_lift_continuous (i:Fin n)(x:ℝ){V:Set ℝ}
    (hV:V.Nonempty)(hMem:∀t∈V,(x,t)∈initialDomain Ω):
    Continuous (fun t:V=>globalLift hP Ω f T hT i ⟨(x,t.val),hMem t.val t.property⟩):=by
  obtain ⟨t₀,ht₀⟩:=hV
  obtain ⟨j,hj,hReach₀⟩:=mem_iUnion.1 (hMem t₀ ht₀)
  have hReach(t:V):(x,t.val)∈verticalDomain Ω (sample j):=by
    obtain ⟨j',hj',hr⟩:=mem_iUnion.1 (hMem t.val t.property)
    have he:j'=j:=by
      by_contra hne
      exact disjoint_left.1 (first_samples_disjoint Ω hne) hj' hj
    rwa[←he]
  let q(t:V):verticalDomain Ω (sample j):=⟨(x,t.val),hReach t⟩
  have hq:Continuous q:=(continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hEq(t:V):initialPoint Ω f j (q t)=initialPoint Ω f j (q ⟨t₀,ht₀⟩):=by
    unfold initialPoint physicalPath
    apply congrArg f
    apply Subtype.ext
    simp[physicalPoint,affine,q]
  obtain ⟨k,hk⟩:=chart_region_exists T hT (initialPoint Ω f j (q ⟨t₀,ht₀⟩))
  let a(t:V):stratum Ω f T j k:=⟨q t,hj,by rw[hEq];exact hk⟩
  have ha:Continuous a:=hq.subtype_mk _
  have hp:Continuous (fun t:V=>patchLift hP Ω f T j k i (a t)):=
    (patch_lift_continuous hP Ω f T hΩ j k i).comp ha
  convert hp using 1
  funext t
  have he:⟨(x,t.val),hMem t.val t.property⟩=patchEmbed Ω f T j k (a t):=Subtype.ext rfl
  rw[he,global_lift_patch]

end GeneralMultibrot.ActualPrimitivePseudoLiftRowContinuity
