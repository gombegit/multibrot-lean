/-
Private general-degree Multibrot AL3.0. The actual normalized
global hybrid chart of the original tracked return provides
genuine arbitrarily small polynomial-like source/target
restrictions of the SAME iterate, with exactly the SAME
little filled set and the same noncritical locus. Both
physical domains are actual model equipotentials, and
all compact separation constraints can be enforced in O.
-/
module
public import GeneralMultibrot.ActualALModelGreenRestriction
public import GeneralMultibrot.ActualAKLSGlobalHybridChart

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualAKLSGlobalHybridChart
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALModelGreenRestriction
noncomputable section
namespace GeneralMultibrot.ActualALSmallLittleReturn
set_option maxHeartbeats 1900000

/-- Genuine model pullback to a new actual LittleReturn,
with compact closure and physical frontier avoidance derived
from the exact Green multiplication. The derivative
noncriticality is inherited from the original actual return. -/
theorem actual_AL_smaller_little_return {d n:ℕ}(hd:2≤d){c a:ℂ}
    (L:LittleReturn d c n)(ha:a∈multibrotSet d)(J:ℂ≃ₜℂ)
    {V₀ O:Set ℂ}(hImg:J '' littleFill L=filledJuliaSet d a)
    (hVo:IsOpen V₀)(hKV:littleFill L⊆V₀)(hVU:V₀⊆L.U)
    (hOo:IsOpen O)(hKO:littleFill L⊆O)
    (hConj:∀z∈V₀,J (((criticalIter d c)^[n]) z)=criticalIter d a (J z)):
    ∃H>0,∃R:LittleReturn d c n,
      R.U=J ⁻¹'{z:ℂ|greenPotential d a z<H/(d:ℝ)}∧
      R.V=J ⁻¹'{z:ℂ|greenPotential d a z<H}∧
      closure R.V⊆V₀∩O∧littleFill R=littleFill L∧R.U⊆V₀∧
      IsSimplyConnected R.U∧IsSimplyConnected R.V∧IsBounded R.V∧
      IsProperMap R.maps.restrict∧SurjOn ((criticalIter d c)^[n]) R.U R.V∧
      ∀w∈R.V,J w≠a→{z:ℂ|z∈R.U∧((criticalIter d c)^[n]) z=w}.ncard=d:=by
  obtain ⟨H,hH,X,Y,hX,hY,hKX,hCX,hCY,hXO,hYO,hXS,hYS,hXB,hYB,M,hProp,hSurj,hCard⟩:=
    actual_AL_small_model_restriction hd ha (return_continuous d c n) J hImg hVo hKV hOo hKO hConj
  have hXV:X⊆V₀:=fun z hz=>(hCX (subset_closure hz)).1
  have hG:Continuous (greenPotential d a):=(continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)
  have hClosedX:closure X⊆J ⁻¹'{z:ℂ|greenPotential d a z≤H/(d:ℝ)}:=by
    apply closure_minimal ?_ ((isClosed_le hG continuous_const).preimage J.continuous)
    rw [hX];exact fun _ hz=>hz.le
  have hDA:∀z∈frontier X,((criticalIter d c)^[n]) z∉Y:=by
    intro z hz hzY
    have hzX:z∉X:=by
      have hh:=hz.2
      rwa [hXO.interior_eq] at hh
    have hzG:greenPotential d a (J z)≤H/(d:ℝ):=hClosedX hz.1
    have hEq:greenPotential d a (J z)=H/(d:ℝ):=le_antisymm hzG (le_of_not_gt (by simpa [hX] using hzX))
    have hFY:greenPotential d a (J (((criticalIter d c)^[n]) z))<H:=by rwa [hY] at hzY
    rw [hConj _ (hCX hz.1).1,greenPotential_step d hd,hEq] at hFY
    have hdR:(d:ℝ)≠0:=by exact_mod_cast (show d≠0 by omega)
    have he:(d:ℝ)*(H/(d:ℝ))=H:=by field_simp
    rw [he] at hFY
    exact hFY.false
  let R:LittleReturn d c n:=
    ⟨X,Y,hXO,hYO,hXB.isCompact_closure,fun z hz=>(hCX hz).2,M,hDA,
      fun z hz hne=>L.noncritical _ (hVU (hXV hz)) hne⟩
  have hFill:littleFill R=littleFill L:=by
    ext z;constructor
    · intro hz j
      exact hVU (hXV (hz j))
    · intro hz j
      have hInv:∀j:ℕ,((criticalIter d c)^[n])^[j] z∈littleFill L:=by
        intro j;induction j with
        | zero=>simpa using hz
        | succ j ih=>rw [iterate_succ_apply'];exact littleFill_return_invariant L ih
      exact hKX (hInv j)
  exact ⟨H,hH,R,hX,hY,hCY,hFill,hXV,hXS,hYS,hYB,hProp,hSurj,hCard⟩

/-- True normalized model for every actual tracked return supplies
such a smaller genuine PL restriction inside any given allowed
open physical O. No extra hybrid existence hypothesis. -/
theorem actual_AL_tracked_return_small_model {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c n)
    {O:Set ℂ}(hO:IsOpen O)(hKO:littleFill T.L⊆O):
    ∃M:ModelChart T,∃J:ℂ≃ₜℂ,EqOn J M.J univ∧
      ∃H>0,∃R:LittleReturn d c n,
      R.U=J ⁻¹'{z:ℂ|greenPotential d M.a z<H/(d:ℝ)}∧
      R.V=J ⁻¹'{z:ℂ|greenPotential d M.a z<H}∧
      closure R.V⊆M.V0∩O∧littleFill R=littleFill T.L∧R.U⊆M.V0∧
      IsSimplyConnected R.U∧IsSimplyConnected R.V∧IsBounded R.V∧
      IsProperMap R.maps.restrict∧SurjOn ((criticalIter d c)^[n]) R.U R.V∧
      ∀w∈R.V,J w≠M.a→{z:ℂ|z∈R.U∧((criticalIter d c)^[n]) z=w}.ncard=d:=by
  obtain ⟨M,b,α,hQC,_,_⟩:=actual_global_normalized_model_chart_exists hd hn hc T
  let J:=hQC.1.1.homeomorph M.J
  have hJ:EqOn J M.J univ:=fun _ _=>rfl
  have ha:M.a∈multibrotSet d:=M.ha.1
  refine ⟨M,J,hJ,actual_AL_smaller_little_return hd T.L ha J ?_ M.Vo M.KV M.VU hO hKO ?_⟩
  · exact M.Img
  · exact M.Conj

end GeneralMultibrot.ActualALSmallLittleReturn
