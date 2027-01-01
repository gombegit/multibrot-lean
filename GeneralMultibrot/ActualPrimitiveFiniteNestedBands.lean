/- Arbitrarily many finite nested projector caps in one physical
Green gap. Each next upper seed band fits strictly in previous
fixed output domain; every pair retains a common high exterior
and strict inner comparison room. Constants depend only on the
finite number of nesting steps, never on a renormalization period.
SOURCE ONLY. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public meta import Lean.Elab.Tactic.NormCast
@[expose] public section
namespace GeneralMultibrot.ActualPrimitiveFiniteNestedBands
set_option autoImplicit false

theorem actual_finite_nested_bands {d:ℕ}(hd:2≤d)(m:ℕ){H:ℝ}(hH:0<H):
    ∃ e h b c:ℕ→ℝ,
      (∀j≤m,0<e j∧e j<h j∧h j<b j∧b j<c j)∧
      (∀j<m,c (j+1)<e j)∧(∀j,c j≤H)∧
      (∀i≤m,∀j≤m,c i<(d:ℝ)*h j∧
        c i/(d:ℝ)<(c j/(d:ℝ)+e j)/2):=by
  let δ:ℝ:=H/(20*((m:ℝ)+1))
  have hδ:0<δ:=by dsimp[δ];positivity
  let e:ℕ→ℝ:=fun j=>H-(4*(j:ℝ)+3)*δ
  let h:ℕ→ℝ:=fun j=>H-(4*(j:ℝ)+2)*δ
  let b:ℕ→ℝ:=fun j=>H-(4*(j:ℝ)+1)*δ
  let c:ℕ→ℝ:=fun j=>H-4*(j:ℝ)*δ
  have hN:20*((m:ℝ)+1)*δ=H:=by
    dsimp[δ];field_simp
  have hδbound(j:ℕ)(hj:j≤m):(4*(j:ℝ)+3)*δ≤H/5:=by
    have hjR:(j:ℝ)≤m:=by exact_mod_cast hj
    nlinarith
  have hLow(j:ℕ)(hj:j≤m):4*H/5≤e j:=by dsimp[e];linarith[hδbound j hj]
  have hHigh(j:ℕ):c j≤H:=by
    dsimp[c]
    have hJ:0≤4*(j:ℝ)*δ:=by positivity
    linarith
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  refine ⟨e,h,b,c,?_,?_,hHigh,?_⟩
  · intro j hj
    have he0:0<e j:=by linarith[hLow j hj]
    exact ⟨he0,by dsimp[e,h];linarith,by dsimp[h,b];linarith,by dsimp[b,c];linarith⟩
  · intro j hj
    dsimp[c,e]
    push_cast
    linarith
  · intro i hi j hj
    have hc_i:c i≤H:=hHigh i
    have he_j:4*H/5≤e j:=hLow j hj
    have hhc_j:e j<h j:=by dsimp[e,h];linarith
    have hec_j:e j<c j:=by dsimp[e,c];linarith
    have hmul:2*e j≤(d:ℝ)*e j:=mul_le_mul_of_nonneg_right hdR (by linarith)
    have h1:c i<(d:ℝ)*h j:=by
      have hJ:(d:ℝ)*e j<(d:ℝ)*h j:=mul_lt_mul_of_pos_left hhc_j hd0
      linarith
    have h2:(2*c i-c j)/(d:ℝ)<e j:=by
      apply (div_lt_iff₀ hd0).2
      linarith
    rw[sub_div,mul_div_assoc] at h2
    exact ⟨h1,by linarith⟩
end GeneralMultibrot.ActualPrimitiveFiniteNestedBands
