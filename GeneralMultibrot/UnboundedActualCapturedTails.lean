/- Actual arbitrary-depth extension of a captured periodic ray pair.
Adapted from pinned Kurik Transport123 §5 (Apache-2.0).
The physical capture and finite-depth marked avoidance are inputs;
all deeper return and continuation identities are proved. -/
module
public import GeneralMultibrot.UnboundedActualRayCapture
public import GeneralMultibrot.UnboundedActualCapturePersist
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCapturePersist
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCapturedTails
set_option maxHeartbeats 2200000

structure TailInput (D n N M j:ℕ) (S:Set ℂ) (c α:ℂ→ℂ) (y:Bool→ℝ→ℂ→ℂ)
    (U:ℂ→Set ℂ) (g:ℂ→ℂ→ℂ):Prop where
  hd:0<D
  hn:0<n
  hj:j≤N
  hnM:n≤M
  c_holo:DifferentiableOn ℂ c S
  rays:∀ μ∈S,RaysAt D (c μ) n (fun σ s=>y σ s μ) ((N+2)*n:ℕ)
  capture:∀ μ∈S,Captures (criticalIter D (c μ))^[n] n (α μ)
    (fun σ s=>y σ s μ) (U μ) j (g μ)
  y_holo:∀ σ z, z∈Icc (0:ℝ) ((N+2)*n:ℕ)→DifferentiableOn ℂ (y σ z) S
  y_joint:∀ σ,ContinuousOn (fun q:ℂ×ℝ=>y σ q.2 q.1) (S ×ˢ Icc (0:ℝ) ((N+2)*n:ℕ))
  y_avoid:∀ μ∈S,∀ σ z, z∈Icc (0:ℝ) ((N+2)*n:ℕ)→
    ∀ i,0 < i → i ≤ M →y σ z μ≠criticalOrbit D (c μ) i
  U_avoid:∀ μ∈S,∀ i,0 < i → i ≤ M →criticalOrbit D (c μ) i∉U μ

noncomputable def tail (n:ℕ)(y:Bool→ℝ→ℂ→ℂ)(g:ℂ→ℂ→ℂ)(j:ℕ)(σ:Bool)(d:ℝ)(μ:ℂ):ℂ :=
  if d ≤ ((j + 2) * n : ℕ) then y σ d μ else
    (g μ)^[⌈(d - ((j + 2) * n : ℕ)) / n⌉₊] (y σ (d - ⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ * n) μ)

section Tail
variable {D n N M j:ℕ} {S:Set ℂ} {c α:ℂ→ℂ} {y:Bool→ℝ→ℂ→ℂ}
  {U:ℂ→Set ℂ} {g:ℂ→ℂ→ℂ}

lemma tail_ceil (hn₀:0<n) {d : ℝ} (hd : ((j + 2) * n : ℕ) < d) :
    1 ≤ ⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ ∧ ((j + 1 : ℕ) : ℝ) * n < d - ⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ * n ∧
      d - ⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ * n ≤ ((j + 2 : ℕ) : ℝ) * n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn₀
  have h0 : 0 < (d - ((j + 2) * n : ℕ)) / n := div_pos (by linarith) hn
  have h2 := Nat.le_ceil ((d - ((j + 2) * n : ℕ)) / n)
  have h3 := Nat.ceil_lt_add_one h0.le
  refine ⟨Nat.one_le_ceil_iff.2 h0, ?_, ?_⟩
  · have h4 : (⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ : ℝ) - 1 < (d - ((j + 2) * n : ℕ)) / n := by linarith
    rw [lt_div_iff₀ hn] at h4; push_cast at h4 ⊢; linarith
  · rw [div_le_iff₀ hn] at h2; push_cast at h2 ⊢; linarith


variable (B:TailInput D n N M j S c α y U g)
include B

/-- the equation for `g` on the whole tail -/
lemma tail_succ (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : ((j * n : ℕ) : ℝ) ≤ d) : tail n y g j σ (d + n) μ = g μ (tail n y g j σ d μ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast B.hn
  have C := B.capture μ hμ
  rcases le_or_gt (d + n) ((j + 2) * n : ℕ) with h1 | h1
  · have h2 : d ≤ ((j + 2) * n : ℕ) := by linarith
    rw [tail, ite_eq_left h1, tail, ite_eq_left h2]
    exact (C.eqn σ d ⟨hd, by push_cast at h1 ⊢; linarith⟩).symm
  · rcases le_or_gt d ((j + 2) * n : ℕ) with h2 | h2
    · have h3 : ⌈(d + n - ((j + 2) * n : ℕ)) / n⌉₊ = 1 := by
        rw [Nat.ceil_eq_iff one_ne_zero, div_le_iff₀ hn, lt_div_iff₀ hn]
        push_cast at h1 h2 ⊢; constructor <;> linarith
      rw [tail, ite_eq_right (not_le.2 h1), h3, tail, ite_eq_left h2, Function.iterate_one]
      congr 2; push_cast; ring
    · have h3 : (d + n - ((j + 2) * n : ℕ)) / n = (d - ((j + 2) * n : ℕ)) / n + 1 := by field_simp; ring
      have h4 : 0 ≤ (d - ((j + 2) * n : ℕ)) / n := div_nonneg (by linarith) hn.le
      rw [tail, ite_eq_right (not_le.2 h1), h3, Nat.ceil_add_one h4, Function.iterate_succ_apply', tail, ite_eq_right (not_le.2 h2)]
      congr 3; push_cast; ring

/-- the tails lie in the capturing domains -/
lemma tail_mem (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : ((j * n : ℕ) : ℝ) ≤ d) : tail n y g j σ d μ ∈ U μ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast B.hn
  have C := B.capture μ hμ
  rcases le_or_gt d ((j + 2) * n : ℕ) with h1 | h1
  · rw [tail, ite_eq_left h1]; exact C.arcs σ d ⟨hd, h1⟩
  · obtain ⟨-, h2, h3⟩ := tail_ceil B.hn h1
    rw [tail, ite_eq_right (not_le.2 h1)]
    refine C.maps.iterate _ (C.arcs σ _ ⟨?_, by push_cast at h3 ⊢; exact h3⟩)
    push_cast at h2 ⊢; linarith


/-- the new tails agree with the arcs that are already known -/
lemma tail_known (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : d ≤ ((N + 2) * n : ℕ)) : tail n y g j σ d μ = y σ d μ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast B.hn
  rcases le_or_gt d ((j + 2) * n : ℕ) with h1 | h1
  · rw [tail, ite_eq_left h1]
  · obtain ⟨-, h2, h3⟩ := tail_ceil B.hn h1
    rw [tail, ite_eq_right (not_le.2 h1)]
    set i := ⌈(d - ((j + 2) * n : ℕ)) / n⌉₊ with hi
    have h4 : i ≤ N - j := by
      rw [hi, Nat.ceil_le, div_le_iff₀ hn, Nat.cast_sub B.hj]; push_cast at hd ⊢; linarith
    have hjN:=B.hj
    have h5 := (B.capture μ hμ).shift B.hd (B.rays μ hμ) le_rfl σ i (by omega) (d - i * n) ⟨by push_cast at h2 ⊢; linarith, by push_cast at h3 ⊢; exact h3⟩
    simp only [sub_add_cancel] at h5
    exact h5.symm


lemma tail_back (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) : (criticalIter D (c μ))^[n] (tail n y g j σ (d + n) μ) = tail n y g j σ d μ := by
  have hjN:=B.hj
  rcases le_or_gt ((j * n : ℕ) : ℝ) d with h1 | h1
  · rw [tail_succ B σ hμ h1]; exact (B.capture μ hμ).inv _ (tail_mem B σ hμ h1)
  · have h2 : d + n ≤ ((N + 2) * n : ℕ) := by
      have : ((j * n : ℕ) : ℝ) + n ≤ ((N + 2) * n : ℕ) := by exact_mod_cast (by nlinarith : j * n + n ≤ (N + 2) * n)
      linarith
    rw [tail_known B σ hμ h2, tail_known B σ hμ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
    exact (B.rays μ hμ).back σ d hd.le h2




/-- the tails avoid the marks -/
lemma tail_ne_z (σ : Bool) {μ : ℂ} (hμ : μ ∈ S) {d : ℝ} (hd : 0 < d) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ M) : tail n y g j σ d μ ≠ criticalOrbit D (c μ) i := fun e => by
  have hjN:=B.hj
  rcases le_or_gt d ((N + 2) * n : ℕ) with h3 | h3
  · rw [tail_known B σ hμ h3] at e
    exact B.y_avoid μ hμ σ d ⟨hd.le,h3⟩ i (by omega) h2 e
  · refine B.U_avoid μ hμ i (by omega) h2 ?_
    rw [← e]
    refine tail_mem B σ hμ (le_trans ?_ h3.le)
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)


end Tail
end GeneralMultibrot.UnboundedActualCapturedTails
