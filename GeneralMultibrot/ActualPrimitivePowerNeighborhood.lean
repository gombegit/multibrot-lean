module
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Bornology
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitivePowerNeighborhood

theorem actual_power_compact_preimage {d : ℕ} (hd : 0 < d)
    {A : Set ℂ} (hA : IsCompact A) :
    IsCompact ((fun z : ℂ => z^d) ⁻¹' A) := by
  have hp : Continuous (fun z : ℂ => z^d) := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded (hA.isClosed.preimage hp) ?_
  obtain ⟨M,hM⟩ := hA.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨max 1 M,?_⟩
  intro z hz
  by_contra! h
  have h1 : 1 ≤ ‖z‖ := (le_max_left 1 M).trans h.le
  have h2 := le_self_pow₀ h1 hd.ne'
  have hm := hM _ hz
  rw [norm_pow] at hm
  exact (not_lt_of_ge (h2.trans (hm.trans (le_max_right 1 M)))) h

/-- A saturated compact core has arbitrarily small genuine saturated
compact neighborhoods in the d-th-power plane, inside a prescribed
open set even if the latter is not rotationally invariant. -/
theorem actual_power_core_neighborhood {d : ℕ} (hd : 0 < d)
    {K N : Set ℂ} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hComplete : (fun z : ℂ=>z^d) ⁻¹' ((fun z : ℂ=>z^d) '' K) = K) :
    ∃ O V : Set ℂ,
      IsOpen O ∧ IsOpen V ∧ ((fun z:ℂ=>z^d) '' K) ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ O ∧
      IsCompact (closure O) ∧ closure O ⊆ ((fun z:ℂ=>z^d) '' N) ∧
      ((fun z:ℂ=>z^d) ⁻¹' closure O) ⊆ N := by
  let P : ℂ→ℂ := fun z=>z^d
  let W : Set ℂ := (P '' Nᶜ)ᶜ
  have hPc : Continuous P := by unfold P;fun_prop
  have hWo : IsOpen W := ((isClosedMap_pow ℂ d) _ hN.isClosed_compl).isOpen_compl
  have hKW : P '' K ⊆ W := by
    rintro y ⟨z,hz,rfl⟩ hy
    obtain ⟨w,hw,he⟩ := hy
    have hwK : w ∈ K := by
      rw [←hComplete]
      exact ⟨z,hz,he.symm⟩
    exact hw (hKN hwK)
  have hPW : P ⁻¹' W ⊆ N := by
    intro z hz
    by_contra hn
    exact hz ⟨z,hn,rfl⟩
  have hWI : W ⊆ P '' N := by
    intro w hw
    obtain ⟨z,hz⟩ := criticalIter_surjective d hd 0 w
    have hz' : P z = w := by simpa [P,criticalIter] using hz
    exact ⟨z,hPW (by change P z∈W; rwa [hz']),hz'⟩
  have hPK : IsCompact (P '' K) := hK.image hPc
  obtain ⟨r,hr,hrW⟩ := hPK.exists_cthickening_subset_open hWo hKW
  let O := thickening r (P '' K)
  let V := thickening (r/2) (P '' K)
  have hOC : IsCompact (closure O) :=
    (hPK.cthickening (r:=r)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hVC : IsCompact (closure V) :=
    (hPK.cthickening (r:=r/2)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hVO : closure V ⊆ O :=
    (closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' hr (half_lt_self hr) _)
  have hOW : closure O ⊆ W := (closure_thickening_subset_cthickening _ _).trans hrW
  exact ⟨O,V,isOpen_thickening,isOpen_thickening,self_subset_thickening (half_pos hr) _,
    hVC,hVO,hOC,hOW.trans hWI,(preimage_mono hOW).trans hPW⟩
end GeneralMultibrot.ActualPrimitivePowerNeighborhood
