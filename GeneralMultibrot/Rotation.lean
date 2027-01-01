module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace GeneralMultibrot

/-! Degree-general rotational marking identities. These are algebraic inputs to
      the marking and parameter-chart proofs, not a local connectivity theorem. -/

theorem root_rotation_pow {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : ω ^ (d - 1) = 1) : ω ^ d = ω := by
  calc
    ω ^ d = ω ^ (d - 1 + 1) := by rw [Nat.sub_add_cancel hd]
    _ = ω ^ (d - 1) * ω := pow_succ ω (d - 1)
    _ = ω := by rw [hω, one_mul]

theorem rotation_step {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : ω ^ (d - 1) = 1) (c z : ℂ) :
    (ω * z) ^ d + ω * c = ω * (z ^ d + c) := by
  rw [mul_pow, root_rotation_pow hd hω, mul_add]

theorem rotation_iterate {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : ω ^ (d - 1) = 1) (c z : ℂ) (n : ℕ) :
    (fun w : ℂ => w ^ d + ω * c)^[n] (ω * z) =
      ω * (fun w : ℂ => w ^ d + c)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact rotation_step hd hω c ((fun w : ℂ => w ^ d + c)^[n] z)

theorem fixed_parameter_eq (d : ℕ) (c z : ℂ) :
    z ^ d + c = z ↔ c = z - z ^ d := by
  constructor
  · intro h
    exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using h)
  · intro h
    have h' := (eq_sub_iff_add_eq).1 h
    simpa [add_comm] using h'

end GeneralMultibrot
