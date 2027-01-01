/- Shared normalized hyperbolic-metric density of Lemma A.2 §17.
Kurik mandelbrot-mlc pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0 license retained. Metric normalization is degree independent.
-/
module
public import GeneralMultibrot.UnboundedA2SecondDomain

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.UnboundedA2
variable [Deg : CuspDegree] {c : ℕ→ℂ} {p : ℕ→ℕ} [∀ n,NeZero (p n)]
/-- Actual hyperbolic metric density in normalized coordinates. -/
noncomputable def dens (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ→ℕ) (Y : ℕ→Finset ℂ) (n : ℕ)
    (x : ℂ) : ℝ := ‖ell (B n) (j n)‖ * T.lam (Y n) (Psi (B n) (j n) 0 x)
end GeneralMultibrot.UnboundedA2
