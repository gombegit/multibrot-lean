/- Actual canonical weight capacity of a physical star whose
incident phases are genuinely in a finite set of at most b
flowers. This uses exact original diagram incidence, not an
abstract per-star width bound. Fresh checker pending. -/
module
public import GeneralMultibrot.ActualALMeasuredStarSelection
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualALHorizontalMass
open GeneralMultibrot.ActualALMeasuredStarSelection
namespace GeneralMultibrot.ActualALStarWeightCapacity
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)

theorem actual_star_weight_le (J:Finset (Fin m))(C:Finset (Fin p))
    (hEnds:∀k∈J,∃i∈C,∃j∈C,(a k).e=some i∧(a k).f=some j)
    {K:ℝ}(hK:0≤K)(hScale:∀i∈C,1/h (some i)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h e):
    starWeight D J≤(C.card:ℝ)*K:=by
  have hSum:∀k∈J,∑i∈C,incid a k (some i)=2:=by
    intro k hk
    obtain ⟨i,hi,j,hj,he,hf⟩:=hEnds k hk
    simp only[incid,he,hf,Option.some.injEq]
    rw[Finset.sum_add_distrib]
    have h1:∑l∈C,(if i=l then (1:ℝ) else 0)=1:=by
      rw[Finset.sum_eq_single i]
      · simp
      · intro l hl hne;simp[Ne.symm hne]
      · exact fun h=>False.elim (h hi)
    have h2:∑l∈C,(if j=l then (1:ℝ) else 0)=1:=by
      rw[Finset.sum_eq_single j]
      · simp
      · intro l hl hne;simp[Ne.symm hne]
      · exact fun h=>False.elim (h hj)
    rw[h1,h2];norm_num
  have he:(2:ℝ)*starWeight D J=∑i∈C,∑k∈J,incid a k (some i)*D.X k:=by
    unfold starWeight
    rw[Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk=>by rw[←Finset.sum_mul,hSum k hk]
  have hLe:∑i∈C,∑k∈J,incid a k (some i)*D.X k≤∑i∈C,2*K:=by
    apply Finset.sum_le_sum
    intro i hi
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun k _ _=>mul_nonneg (incid_nonneg a k (some i)) (D.rect.nonneg k))).trans (hInc (some i))).trans (hScale i hi)
  rw[Finset.sum_const,nsmul_eq_mul] at hLe
  rw[←he] at hLe
  linarith

/-- The unordered physical phase-pair calibration can use any
injection into the b×b ordered pair set, hence at most b²
distinct wide classes. Orientation does not change the weight. -/
theorem actual_local_class_count {b:ℕ}(J:Finset (Fin m))
    (label:J→Fin b×Fin b)(hI:Injective label):
    J.card≤b*b:=by
  have H:=Fintype.card_le_of_injective label hI
  simpa using H

end GeneralMultibrot.ActualALStarWeightCapacity
