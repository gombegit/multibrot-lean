/- Genuine characteristic ray pair of the positive sibling, in the
literal integer lifts of the selected actual parent word. -/
module
public import GeneralMultibrot.UnboundedSiblingCenterField
public import GeneralMultibrot.ActualSatelliteParRecord
public import GeneralMultibrot.ActualSatelliteCenterWakeRecord
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Disks)
open ParamRays (Full Par Wk)
open ActualSibling19 (Sb)
open UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder
open ActualParamRayExterior
open ActualParameterBoettcher
open ActualDynamicalBoettcher
open ActualSatelliteParRecord
open ActualSatelliteCenterWakeRecord
open ParameterRaysCore ActualParameterShiftedModel ActualParameterSectorSeparation ActualParameterRaySectors
open ActualCoLandingPeriod
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

lemma gam_phase_period {d n q:ℕ}(hd:2≤d)(hn:0<n)(hq:0<q)(A B:ℤ)(j:ℕ):
    (phaseAngle (gam d n A B q j))^(d^(n*q))=phaseAngle (gam d n A B q j):=by
  obtain ⟨M,hM⟩:=pow_sub_one_dvd (d:=d) (n:=n) q
  have hMR:(d:ℝ)^(n*q)-1=((d:ℝ)^n-1)*(M:ℝ):=by exact_mod_cast hM
  have hdn:((d:ℝ)^n-1)≠0:=by
    have h:=den_pos hd hn (show 0<(1:ℕ) by norm_num)
    simpa using h.ne'
  have hN:= (den_pos hd hn hq).ne'
  let k:ℤ:=A*M+(d:ℤ)^(n*(q-j))*(B-A)
  have h1:((d:ℝ)^(n*q)-1)*gam d n A B q j=(k:ℝ):=by
    unfold gam theta k
    push_cast
    rw [mul_add,mul_div_cancel₀ _ hN, mul_comm ((d:ℝ)^(n*q)-1) ((A:ℝ)/((d:ℝ)^n-1))]
    congr 1
    rw [hMR]
    field_simp [hdn]
  rw [←phaseAngle_pow,Nat.cast_pow]
  apply phaseAngle_eq_iff.mpr
  exact ⟨k,by linarith⟩

lemma gam_first_pair_order {d n q:ℕ}(hd:2≤d)(hn:0<n)(hq:2≤q)
    {A B:ℤ}(hAB:A<B)(hWidth:(B:ℝ)-A<(d:ℝ)^n-1):
    gam d n A B q q<gam d n A B q (q-1)∧
      gam d n A B q (q-1)<gam d n A B q q+1:=by
  obtain ⟨hlo,hHi,_⟩:=gam_bounds hd hn hAB hWidth hq (j:=q) (by omega) le_rfl
  obtain ⟨_,hHi',_⟩:=gam_bounds hd hn hAB hWidth hq (j:=q-1) (by omega) (by omega)
  have hBA:0<(B:ℝ)-A:=sub_pos.2 (by exact_mod_cast hAB)
  have hden:=den_pos hd hn (show 0<q by omega)
  have hdR:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  refine ⟨?_,?_⟩
  · unfold gam
    rw [Nat.sub_self,mul_zero,pow_zero,one_mul,show q-(q-1)=1 by omega,mul_one]
    apply add_lt_add_right
    exact (div_lt_div_iff_of_pos_right hden).2 (lt_mul_of_one_lt_left hBA hdR)
  · have hD:1≤(d:ℝ)^(n*(q-1-1)):=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    have hDiv:1/(d:ℝ)^(n*(q-1-1))≤1:=div_le_one₀ (by positivity) |>.2 hD
    linarith

theorem actual_literal_sibling_par_wake {X:Full C Λ}{D:Disks X.sat}(W:Sb X D)
    (Y:Full C Λ) (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hExt:ExtMap Deg.hd Φ)
    (hYn:Y.n=X.n*W.q)
    {b:ℂ}(hb:ExactPeriodicPoint Deg.d (Y.Y.ψ 1) b X.n)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (Y.Y.ψ 1) b X.n) W.q)
    (hInj:InjOn Y.Y.ψ (ball 1 (Real.exp Λ)))
    (hLA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle (W.ga W.q))) (𝓝[>]0) (𝓝 (Y.Y.ψ 1)))
    (hLB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle (W.ga (W.q-1)))) (𝓝[>]0) (𝓝 (Y.Y.ψ 1)))
    {c:ℂ}(hCont:ContinuousOn Y.Y.ψ (ball 0 1))
    (hSub:Y.Y.ψ '' ball 0 1⊆multibrotSet Deg.d)
    (hMem:c∈Y.Y.ψ '' ball 0 1)(hRoot:Y.Y.ψ 1∉Y.Y.ψ '' ball 0 1)
    (hInside:c∈connectedComponentIn
      (actualClosedParameterRay E (W.ga W.q) (Y.Y.ψ 1)∪actualClosedParameterRay E (W.ga (W.q-1)) (Y.Y.ψ 1))ᶜ
      (parameterStrip E (1,(W.ga W.q+W.ga (W.q-1))/2))):
    Par Y Φ (W.ga W.q) (W.ga (W.q-1))∧Wk Y Φ (W.ga W.q) (W.ga (W.q-1)) c:=by
  have hOrd:=gam_first_pair_order Deg.hd X.Y.n_pos W.q2 W.AB W.width
  have hAP (j:ℕ):=gam_phase_period (q:=W.q) Deg.hd X.Y.n_pos (show 0<W.q by have:=W.q2;omega) W.A W.B j
  have hP:=actual_par_for_lift_pair Y hExt E hE W.q2 hYn hb hPrim hInj hOrd.1 hOrd.2
    (hAP W.q) (hAP (W.q-1)) hLA hLB
  exact ⟨hP,actual_wake_record_from_physical_center hP E hE hCont hSub hMem hRoot hInside⟩

end GeneralMultibrot.ActualSibling21
