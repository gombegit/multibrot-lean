/- Exact arbitrary-set original transverse measure after selecting
one actual rectangle. The measure equality holds even for a
nonmeasurable geometric retained family. Source recovery only. -/
module
public import GeneralMultibrot.ActualALRetainedTwoDepthFamily
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALRetainedTransverseMass
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {m:ℕ}(X:Fin m→ℝ)

theorem actual_lm_outer_apply (R:Set (Fin m×ℝ)):
    lm X R=∑a:Fin m,volume ({x:ℝ|(a,x)∈R}∩Ioo 0 (X a)):=by
  rw[lm,FunLike.coe_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _=>?_
  rw[(measurableEmbedding_prodMk_left a).map_apply,Measure.restrict_apply' measurableSet_Ioo]
  rfl

def transverse (R:Set (Fin m×ℝ))(k:Fin m):Set ℝ:={x| (k,x)∈R}

theorem actual_transverse_subset {R:Set (Fin m×ℝ)}(k:Fin m)
    (hR:R⊆{ell|ell.1=k∧ell∈Lv X}):
    transverse R k⊆Ioo 0 (X k):=fun _ h=>(hR h).2

theorem actual_transverse_mass {R:Set (Fin m×ℝ)}(k:Fin m)
    (hR:R⊆{ell|ell.1=k∧ell∈Lv X}):
    lm X R=volume (transverse R k):=by
  rw[actual_lm_outer_apply X R,Finset.sum_eq_single k]
  · change volume (transverse R k∩Ioo 0 (X k))=volume (transverse R k)
    rw[inter_eq_left.mpr (actual_transverse_subset X k hR)]
  · intro j _ hj
    have he:{x:ℝ|(j,x)∈R}=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact hj (hR hx).1
    rw[he,empty_inter,measure_empty]
  · intro h
    exact False.elim (h (Finset.mem_univ k))

/-- The exact same labels from both depth exclusions, rather
than a separately measured vertical subfamily. -/
theorem actual_transverse_lower {R:Set (Fin m×ℝ)}(k:Fin m)
    (hR:R⊆{ell|ell.1=k∧ell∈Lv X}) {δ:ℝ}
    (hMass:(1-δ)*X k≤(lm X).real R):
    transverse R k⊆Ioo 0 (X k)∧ENNReal.ofReal ((1-δ)*X k)≤volume (transverse R k):=by
  refine ⟨actual_transverse_subset X k hR,?_⟩
  rw[←actual_transverse_mass X k hR]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (lm X) R)).2 hMass

end GeneralMultibrot.ActualALRetainedTransverseMass
