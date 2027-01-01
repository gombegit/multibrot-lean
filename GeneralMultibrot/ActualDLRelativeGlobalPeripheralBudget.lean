/- The true original refined preimage peripheral degree is
bounded by the actual relative-period sewn old return degree.
Count the SAME regular physical point in the smaller and
larger compact cap; the whole polynomial's absolute degree
does not enter. This is the key d^s (not d^(sp)) Step3 budget. -/
module
public import GeneralMultibrot.ActualDLFilledCrossingReturnBudget
public import GeneralMultibrot.ActualSelectedDiskCapture
public import GeneralMultibrot.ActualDLSewnGlobalCrossingWidth
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledCapDegree GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLRelativeGlobalPeripheralBudget
set_option maxHeartbeats 2000000

/-- Exact original peripheral height comparison using a genuine
old larger marked return, and a true regular marked point in
the contained deeper target. -/
theorem actual_relative_global_peripheral_budget {d t e:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K K' Z Z' P Q:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (C:FilledEnd Z P)(D:FilledEnd Z' Q)
    (hP:P⊆K)(hQ:Q⊆K')
    (hPc:IsPreconnected P)(hPf:IsPreconnected Pᶜ)(hPn:P.Nontrivial)
    (hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hZ:IsOpen Z)(hFd:Differentiable ℂ ((criticalIter d c)^[t]))
    (hFn:∀z∈Z,deriv ((criticalIter d c)^[t]) z≠0)
    (hFM:MapsTo ((criticalIter d c)^[t]) Z Z')(hCov:IsCoveringMap hFM.restrict)
    (hFP:MapsTo ((criticalIter d c)^[t]) P Q)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hCV':Disjoint Z' (criticalValueSet d c t))
    {a:ℂ}(ha:a∈Q)(haNC:a∉criticalValueSet d c t):
    C.h⁻¹≤(e:ℝ)*D.h⁻¹:=by
  obtain ⟨m,hm,G,GM,Gd,Gprop,Gcap,Gann,Grel,Gcount⟩:=
    actual_return_between_filled_ends C D hZ hFd hFn hFM hCov hFP
  let S:MarkedReturn C D ((criticalIter d c)^[t]) m.toNat:=
    ⟨G,GM,Gd,Gprop,Gcap,Gann,Grel,Gcount⟩
  have heq:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A B hCV R.maps R.diff R.proper
    R.cap R.ann R.rel R.count (hQ ha) haNC
  have hmeq:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c C D hCV' S.maps S.diff S.proper
    S.cap S.ann S.rel S.count ha haNC
  have hSub:{z:ℂ|z∈P∧(criticalIter d c)^[t] z=a}⊆{z:ℂ|z∈K∧(criticalIter d c)^[t] z=a}:=
    fun z hz=>⟨hP hz.1,hz.2⟩
  have hFin:({z:ℂ|z∈K∧(criticalIter d c)^[t] z=a}:Set ℂ).Finite:=
    (GeneralMultibrot.ActualSelectedDiskCapture.actual_iterate_fiber_finite hd c a t).subset (fun z hz=>hz.2)
  have hmle:m.toNat≤e:=by rw[←hmeq,←heq];exact Set.ncard_le_ncard hSub hFin
  have hH:=actual_filled_return_exact_height hd c C D hPc hPf hPn hQc hQf hQn S hCV'
  have hmR:0<(m.toNat:ℝ):=by
    have hn:(m.toNat:ℝ)≠0:=fun hz=>by rw[hz,zero_mul] at hH;exact D.U.af.h_pos.ne' hH.symm
    exact lt_of_le_of_ne (by positivity) hn.symm
  have hEq:C.h⁻¹=(m.toNat:ℝ)*D.h⁻¹:=by rw[←hH];field_simp[hmR.ne',C.U.af.h_pos.ne']
  rw[hEq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmle) (inv_nonneg.mpr D.U.af.h_pos.le)

end GeneralMultibrot.ActualDLRelativeGlobalPeripheralBudget
