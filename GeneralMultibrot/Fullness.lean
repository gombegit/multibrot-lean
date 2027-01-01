module

public import GeneralMultibrot.Base
public import GeneralMultibrot.LowDegree
public import GeneralMultibrot.TopologyCore
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot

/-- The exterior of the radius-two disk is a connected parameter region. -/
theorem exterior_two_preconnected : IsPreconnected {c : ℂ | 2 < ‖c‖} := by
  let S : Set (ℝ × ℂ) := Ioi 2 ×ˢ sphere 0 1
  let g : ℝ × ℂ → ℂ := fun p => (p.1 : ℂ) * p.2
  have hS : IsPreconnected S := isPreconnected_Ioi.prod (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1)
  have hg : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hEq : g '' S = {c : ℂ | 2 < ‖c‖} := by
    ext c
    constructor
    · rintro ⟨⟨r,u⟩, h, rfl⟩
      have hr : 2 < r := h.1
      have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 h.2
      change 2 < ‖(r : ℂ) * u‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact hr
    · intro hc
      change 2 < ‖c‖ at hc
      have hn : 0 < ‖c‖ := by linarith
      have hnC : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      refine ⟨(‖c‖, c / (‖c‖ : ℂ)), ⟨hc, ?_⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.2
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']
      · dsimp [g]; field_simp
  rw [← hEq]
  exact hS.image _ hg.continuousOn

/-- The escape-slice polynomial P_{d,n+1}. -/
def escapeSlice (d n : ℕ) : Set ℂ := {c | 2 < ‖criticalOrbit d c (n+1)‖}

/-- Actual orbit polynomial is entire in c. -/
theorem differentiable_criticalOrbit (d n : ℕ) : Differentiable ℂ fun c => criticalOrbit d c n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [criticalOrbit_succ]
      exact (ih.pow d).add differentiable_id

/-- Any parameter outside radius two escapes at every positive stage. -/
theorem exterior_two_subset_escapeSlice {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    {c : ℂ | 2 < ‖c‖} ⊆ escapeSlice d n := by
  intro c hc
  have hdpos : 0 < d := by omega
  change 2 < ‖c‖ at hc
  have h := escape hd (c := c) (z := c) (r := 1) le_rfl le_rfl (by linarith) n
  have hOrbit : criticalOrbit d c (n+1) = (criticalIter d c)^[n] c := by
    unfold criticalOrbit
    rw [Function.iterate_succ_apply]
    congr 1
    simp [criticalIter, zero_pow hdpos.ne']
  change 2 < ‖criticalOrbit d c (n+1)‖
  rw [hOrbit]
  simp only [one_pow, one_mul] at h
  exact hc.trans_le h

/-- Each escape slice is open. -/
theorem isOpen_escapeSlice (d n : ℕ) : IsOpen (escapeSlice d n) :=
  isOpen_lt continuous_const (continuous_criticalOrbit d (n+1)).norm

/-- No connected component of a positive escape slice can be bounded:
    otherwise the maximum modulus theorem, with frontier level ≤2, contradicts
    the fact that all interior points have modulus >2. -/
theorem escapeSlice_component_unbounded {d : ℕ} (n : ℕ) {c : ℂ}
    (hc : c ∈ escapeSlice d n) :
    ¬ Bornology.IsBounded (connectedComponentIn (escapeSlice d n) c) := by
  let _ : LocallyConnectedSpace ℂ := complex_locallyConnected
  intro hbd
  let U := escapeSlice d n
  let V := connectedComponentIn U c
  have hU : IsOpen U := isOpen_escapeSlice d n
  have hV : IsOpen V := hU.connectedComponentIn
  have hcl : closure V ⊆ V ∪ Uᶜ := by
    simpa [V] using CutTopology.closure_comp (X := ℂ) hU.isClosed_compl c
  have hfront : ∀ z ∈ frontier V, ‖criticalOrbit d z (n+1)‖ ≤ 2 := by
    intro z hz
    rcases hcl (frontier_subset_closure hz) with hv | hu
    · have : z ∈ interior V := by rwa [hV.interior_eq]
      exact (hz.2 this).elim
    · change ¬ (2 < ‖criticalOrbit d z (n+1)‖) at hu
      exact not_lt.mp hu
  have hdc : DiffContOnCl ℂ (fun z => criticalOrbit d z (n+1)) V :=
    (differentiable_criticalOrbit d (n+1)).diffContOnCl
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hdc hfront
    (subset_closure (mem_connectedComponentIn hc))
  exact (not_le_of_gt hc) hmax

/-- Every escape slice is connected, since all its unbounded components meet
    the same connected exterior of the radius-two disk. -/
theorem escapeSlice_preconnected {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsPreconnected (escapeSlice d n) := by
  have hEt : (3 : ℂ) ∈ {c : ℂ | 2 < ‖c‖} := by norm_num
  refine isPreconnected_of_forall (3 : ℂ) ?_
  intro c hc
  let V := connectedComponentIn (escapeSlice d n) c
  have hb := escapeSlice_component_unbounded n hc
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ V, 2 < ‖z‖ := by
    by_contra h
    apply hb
    apply isBounded_iff_forall_norm_le.2
    refine ⟨2, ?_⟩
    intro z hz
    exact not_lt.mp (fun hlt => h ⟨z,hz,hlt⟩)
  have hside := exterior_two_preconnected.subset_connectedComponentIn hz'
    (exterior_two_subset_escapeSlice hd n)
  have h3 : (3 : ℂ) ∈ V := by
    change (3 : ℂ) ∈ connectedComponentIn (escapeSlice d n) c
    rw [connectedComponentIn_eq hz]
    exact hside hEt
  exact ⟨V, connectedComponentIn_subset _ _, h3, mem_connectedComponentIn hc,
    isPreconnected_connectedComponentIn⟩

/-- The complement of the actual bounded-orbit parameter locus is connected.
    This is fullness, NOT connectedness of the Multibrot set itself. -/
theorem multibrotSet_compl_connected {d : ℕ} (hd : 2 ≤ d) : IsConnected (multibrotSet d)ᶜ := by
  have hEq : (multibrotSet d)ᶜ = ⋃ n : ℕ, escapeSlice d n := by
    ext c
    simp only [mem_compl_iff, mem_multibrotSet_iff hd, mem_iUnion]
    push Not
    constructor
    · rintro ⟨n,h⟩
      cases n with
      | zero => norm_num at h
      | succ n => exact ⟨n,h⟩
    · rintro ⟨n,h⟩; exact ⟨n+1,h⟩
  rw [hEq]
  have hEt : (3 : ℂ) ∈ {c : ℂ | 2 < ‖c‖} := by norm_num
  have h3 : (3 : ℂ) ∈ ⋂ n : ℕ, escapeSlice d n := mem_iInter.2 fun n =>
    exterior_two_subset_escapeSlice hd n hEt
  refine ⟨⟨3, mem_iUnion.2 ⟨0, mem_iInter.1 h3 0⟩⟩,
    isPreconnected_iUnion ⟨3,h3⟩ (escapeSlice_preconnected hd)⟩

end GeneralMultibrot
