/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Invertible

-- Restore Tau Ceti package default; the enclosing project sets it to false.
set_option autoImplicit true

/-!
# Doubling when two is a unit

If `2` is a unit in a semiring, zero is the only element that doubles to zero.
-/

public section

/-- If `2` is a unit, only zero doubles to zero. -/
theorem IsUnit.eq_zero_of_add_self_eq_zero {R : Type*} [Semiring R] (h2 : IsUnit (2 : R)) :
    ∀ x : R, x + x = 0 → x = 0 := by
  intro x hx
  exact h2.mul_right_eq_zero.mp (by rwa [two_mul])


-- NOTICE OF MODIFICATION: Modified for this Multibrot formalization. See ported/CHANGES.md.
