module

public import GeneralMultibrot.Base
public import GeneralMultibrot.Rotation

@[expose] public section

namespace GeneralMultibrot

/-- The (d−1)-fold parameter symmetry preserves the actual critical orbit. -/
theorem criticalOrbit_rotation {d : ℕ} (hd : 2 ≤ d) {ω : ℂ}
    (hω : ω ^ (d - 1) = 1) (c : ℂ) (n : ℕ) :
    criticalOrbit d (ω * c) n = ω * criticalOrbit d c n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [criticalOrbit_succ, criticalOrbit_succ, ih]
      exact rotation_step (d := d) (by omega) hω c (criticalOrbit d c n)

/-- The degree-general bounded-orbit parameter set is invariant under every
    actual (d−1)-st root of unity. -/
theorem mem_multibrotSet_rotation_iff {d : ℕ} (hd : 2 ≤ d) {ω : ℂ}
    (hω : ω ^ (d - 1) = 1) (c : ℂ) :
    ω * c ∈ multibrotSet d ↔ c ∈ multibrotSet d := by
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  rw [mem_multibrotSet_iff hd, mem_multibrotSet_iff hd]
  simp only [criticalOrbit_rotation hd hω, norm_mul, hnorm, one_mul]

/-- Reflection across the real axis conjugates every critical orbit. -/
theorem criticalOrbit_conj (d : ℕ) (c : ℂ) (n : ℕ) :
    criticalOrbit d ((starRingEnd ℂ) c) n = (starRingEnd ℂ) (criticalOrbit d c n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [criticalOrbit_succ, criticalOrbit_succ, ih, map_add, map_pow]

/-- Reflection preserves membership in the actual bounded-orbit locus. -/
theorem mem_multibrotSet_conj_iff {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    (starRingEnd ℂ) c ∈ multibrotSet d ↔ c ∈ multibrotSet d := by
  rw [mem_multibrotSet_iff hd, mem_multibrotSet_iff hd]
  simp only [criticalOrbit_conj, Complex.norm_conj]

end GeneralMultibrot
