/-
SPDX-License-Identifier: Apache-2.0
Actual critical-value set of a unicritical iterate, counted separately
in disjoint physically marked phase regions. Repeated critical values
are not double-counted. This supplies the Base.card_idx capacity data
once a genuine orbit marking is supplied.
-/
module
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover

@[expose] public section
open Set Function
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.PrimitiveQuantitative
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoCriticalValues

/-- For an actual polynomial f and its actual τp-th iterate, the number
of distinct critical values in any phase disk is at most τ. No
hypothesis on the critical-value count itself is required. -/
theorem actual_pseudo_critical_values_per_phase {p τ : ℕ} (hp : 0<p) (F:ℂ→ℂ)
    (B : ZMod p→Set ℂ) (hDisj : Pairwise (Disjoint on B))
    (hphase : ∀ k<τ*p,F^[k+1] 0∈B ((k:ZMod p)+1))
    (i : ZMod p) :
    (actualPseudoValues F (τ*p) ∩ B i).encard ≤ τ := by
  let r := (Finset.range (τ*p)).filter fun k : ℕ=>(k:ZMod p)+1=i
  have hsub : actualPseudoValues F (τ*p)∩B i⊆
      (fun k : ℕ=>F^[k+1] 0) '' (↑r : Set ℕ) := by
    rintro z ⟨⟨k,hk,rfl⟩,hz⟩
    let j := k-1
    have hj : j+1=k := by have := hk.1;omega
    have hlt : j<τ*p := by have := hk.2;omega
    have hZ : F^[j+1] 0∈B ((j:ZMod p)+1) := hphase j hlt
    have he : (j:ZMod p)+1=i := by
      by_contra hne
      exact Set.disjoint_left.1 (hDisj hne) hZ (by simpa only [hj] using hz)
    refine ⟨j,?_,congrArg (fun k=>F^[k] 0) hj⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt,he⟩
  calc
    _≤((fun k : ℕ=>F^[k+1] 0) '' (↑r : Set ℕ)).encard := encard_le_encard hsub
    _≤(↑r : Set ℕ).encard := encard_image_le _ _
    _=(τ:ℕ∞) := by simp only [r,encard_coe_eq_coe_finsetCard,Tower.card_critical_values hp]

/-- All actual distinct iterate critical values lie in the union of the
marked phases, without silently appealing to monodromy cardinality. -/
theorem actual_pseudo_critical_values_in_union {p τ : ℕ} (F:ℂ→ℂ) (B : ZMod p→Set ℂ)
    (hphase : ∀ k<τ*p,F^[k+1] 0∈B ((k:ZMod p)+1)) :
    actualPseudoValues F (τ*p)⊆⋃ i,B i := by
  rintro z ⟨k,hk,rfl⟩
  let j := k-1
  have hj : j+1=k := by have := hk.1;omega
  have hlt : j<τ*p := by have := hk.2;omega
  exact mem_iUnion.2 ⟨(j:ZMod p)+1,by simpa only [hj] using hphase j hlt⟩

end GeneralMultibrot.ActualPrimitivePseudoCriticalValues
