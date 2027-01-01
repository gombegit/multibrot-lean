/- Actual Green potential and collision-free labelled boundaries
for captured ray tails. Adapted from pinned Kurik Transport123 §4,
with the true degree as base throughout. -/
module
public import GeneralMultibrot.UnboundedActualCapturedTailContinuity
public import GeneralMultibrot.ActualMovingDepthFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCapturedTailContinuity
open GeneralMultibrot.ActualMovingDepthFamily
namespace GeneralMultibrot.UnboundedActualTailBoundary
set_option maxHeartbeats 2200000

lemma depth_split {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    ∃ (i : ℕ) (s₀ : ℝ), 0 < s₀ ∧ s₀ ≤ n ∧ s = s₀ + i * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 ≤ ⌈s / n⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have h2 := Nat.le_ceil (s / n)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ s / n by positivity)
  rw [div_le_iff₀ hn'] at h2
  refine ⟨⌈s / n⌉₊ - 1, s - (⌈s / n⌉₊ - 1 : ℕ) * n, ?_, ?_, by ring⟩ <;> rw [Nat.cast_sub h1] <;> push_cast
  · have : (⌈s / n⌉₊ : ℝ) - 1 < s / n := by linarith
    rw [lt_div_iff₀ hn'] at this; linarith
  · linarith

section Tail
variable {d n N M j:ℕ}{S:Set ℂ}{c α:ℂ→ℂ}{y:Bool→ℝ→ℂ→ℂ}
  {U:ℂ→Set ℂ}{g:ℂ→ℂ→ℂ}
variable (B:TailInput d n N M j S c α y U g)
include B

lemma tail_back_iter (σ:Bool){μ:ℂ}(hμ:μ∈S){s:ℝ}(hs:0<s)(i:ℕ):
    (criticalIter d (c μ))^[i*n] (tail n y g j σ (s+i*n) μ)=tail n y g j σ s μ:=by
  induction i with
  |zero=>simp
  |succ i ih=>
    have h1:=tail_back B σ hμ (d:=s+i*n) (by positivity)
    rw [Nat.succ_mul,Function.iterate_add_apply,show s+((i+1:ℕ):ℝ)*n=s+i*n+n by push_cast;ring]
    rw [h1,ih]

/-- Exact actual Green height at arbitrary incoming depth. -/
theorem tail_green (hd:2≤d)
    (hG:∀μ∈S,∀ (σ : Bool) (s : ℝ), 0<s → s≤n → greenPotential d (c μ) (y σ s μ)=(d:ℝ)^(-s))
    (σ:Bool){μ:ℂ}(hμ:μ∈S){s:ℝ}(hs:0<s):
    greenPotential d (c μ) (tail n y g j σ s μ)=(d:ℝ)^(-s):=by
  obtain ⟨i,s₀,h0,h1,rfl⟩:=depth_split B.hn hs
  have h3:s₀≤((N+2)*n:ℕ):=h1.trans (by exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0<N+2))
  have h4:=congrArg (greenPotential d (c μ)) (tail_back_iter B σ hμ h0 i)
  rw [greenPotential_iterate d hd,tail_known B σ hμ h3,hG μ hμ σ s₀ h0 h1] at h4
  have hD:(0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
  have h5:(d:ℝ)^(-(s₀+i*n))=(d:ℝ)^(-s₀)/(d:ℝ)^(i*n):=by
    rw [neg_add,Real.rpow_add hD,div_eq_mul_inv,Real.rpow_neg hD.le ((i:ℝ)*n),←Nat.cast_mul,Real.rpow_natCast]
  rw [h5,←h4]
  field_simp

/-- Distinct side/depth labels never collide, including arbitrarily
deep portions beyond the actual outer chart. -/
theorem tail_labels_injective (hd:2≤d)
    (hG:∀μ∈S,∀ (σ : Bool) (s : ℝ), 0<s → s≤n → greenPotential d (c μ) (y σ s μ)=(d:ℝ)^(-s))
    (hI:∀μ∈S,∀ (σ σ' : Bool) (s : ℝ), 0<s → s≤n → y σ s μ=y σ' s μ → σ=σ')
    {μ:ℂ}(hμ:μ∈S){σ σ':Bool}{s s':ℝ}(hs:0<s)(hs':0<s')
    (he:tail n y g j σ s μ=tail n y g j σ' s' μ):σ=σ'∧s=s':=by
  have h1:=congrArg (greenPotential d (c μ)) he
  rw [tail_green B hd hG σ hμ hs,tail_green B hd hG σ' hμ hs'] at h1
  have hD:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hEq:s=s':=by
    have h2:=congrArg (Real.logb (d:ℝ)) h1
    rwa [Real.logb_rpow (by linarith) (by linarith),Real.logb_rpow (by linarith) (by linarith),neg_inj] at h2
  subst s'
  refine ⟨?_,rfl⟩
  obtain ⟨i,s₀,h0,h5,rfl⟩:=depth_split B.hn hs
  have h3:s₀≤((N+2)*n:ℕ):=h5.trans (by exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0<N+2))
  have h4:=tail_back_iter B σ hμ h0 i
  rw [he,tail_back_iter B σ' hμ h0 i,tail_known B σ' hμ h3,tail_known B σ hμ h3] at h4
  exact hI μ hμ σ σ' s₀ h0 h5 h4.symm

end Tail
end GeneralMultibrot.UnboundedActualTailBoundary
