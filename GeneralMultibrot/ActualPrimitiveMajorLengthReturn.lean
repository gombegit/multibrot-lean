/- Elementary central-strip length estimate for an actual unicritical
cycle of angular convex hulls. On the critical phase, major hole length
is (1-width)/d; every nonmajor hole has length at most width/d. An
image chord whose endpoints are in a complementary arc to the critical
phase has short length at most the major. This estimate shows that
the image of a critical major can only return to a critical major. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.NormCast
public meta import Lean.Elab.Tactic.Omega
@[expose] public section
open Set Filter Topology Metric
namespace GeneralMultibrot.ActualPrimitiveMajorLengthReturn

theorem actual_major_length_return {d:ℕ}(hd:2≤d){p:ℕ}
    {t:ℝ}(ht:0<t)(htD:t<1/(d:ℝ))
    (L:ℕ→ℝ)(h0:L 0=t)(hBound:∀i≤p,L i≤t)
    (hStep:∀i<p,L (i+1)=min ((d:ℝ)*L i) (1-(d:ℝ)*L i))
    (hLast:L p=t∨L p≤1/(d:ℝ)-t):
    L p=t:=by
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hdp:0<(d:ℝ):=by linarith
  have htpos:0<1/(d:ℝ)-t:=sub_pos.mpr htD
  by_cases hp:p=0
  · simpa [hp] using h0
  have hT:1/(d:ℝ)-t<t:=by
    have h1:=hBound 1 (by omega)
    rw[hStep 0 (by omega),h0] at h1
    have hMul:t<(d:ℝ)*t:=by nlinarith
    have hMN:1-(d:ℝ)*t≤t:=by
      rcases le_total ((d:ℝ)*t) (1-(d:ℝ)*t) with h|h
      · rw[min_eq_left h] at h1
        linarith
      · rwa[min_eq_right h] at h1
    have hprod:1<(d:ℝ)*(2*t):=by
      nlinarith [mul_pos (show 0<(d:ℝ)-1 by linarith) ht]
    exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hdp).2 (by nlinarith))
  have hUniform:∀i≤p,1/(d:ℝ)-t<L i:=by
    intro i
    induction i with
    | zero=>intro _; rwa[h0]
    | succ i ih=>
      intro hi
      have hPrev:=ih (by omega)
      have hMax:=hBound i (by omega)
      rw[hStep i (by omega)]
      apply lt_min
      · calc
          1/(d:ℝ)-t < (d:ℝ)*(1/(d:ℝ)-t) := by
            nlinarith [mul_pos (show 0<(d:ℝ)-1 by linarith) htpos]
          _ ≤ (d:ℝ)*L i := mul_le_mul_of_nonneg_left hPrev.le hdp.le
      · have hMul:=mul_le_mul_of_nonneg_left hMax hdp.le
        have he:1-(d:ℝ)*t=(d:ℝ)*(1/(d:ℝ)-t):=by
          field_simp <;> ring
        calc
          1/(d:ℝ)-t < (d:ℝ)*(1/(d:ℝ)-t) := by
            nlinarith [mul_pos (show 0<(d:ℝ)-1 by linarith) htpos]
          _ = 1-(d:ℝ)*t := he.symm
          _ ≤ 1-(d:ℝ)*L i := by linarith
  exact hLast.resolve_right (not_le_of_gt (hUniform p le_rfl))

end GeneralMultibrot.ActualPrimitiveMajorLengthReturn
