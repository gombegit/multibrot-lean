/- A complete finite round cycle with one genuinely critical
step. The closing turn error is separate from every local step.
No dependence on the absolute renormalization period. -/
module
public import GeneralMultibrot.ActualMarkedCycleContraction
@[expose] public section
noncomputable section
open scoped Real
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_marked_rounds_chain_bound {q:ℕ}(hq:0<q)
    {C B:ℝ}(hC:0≤C)(hB:0≤B)(x:ℕ→ℝ)(e:ℕ→ℕ)
    (hE:∀i<q,1≤e i)(hCrit:∃i<q,2≤e i)
    (hStep:∀i<q,|x (i+1)-x i/(e i:ℝ)|≤C)
    (hClose:|x q-x 0|≤B):
    ∀i≤q,|x i|≤3*((q:ℝ)*C+B):=by
  let u:=fun i:ℕ=>|x i|
  have hu:∀i,0≤u i:=fun i=>abs_nonneg _
  have hOne:∀i<q,u (i+1)≤u i+C:=by
    intro i hi
    have he:1≤(e i:ℝ):=by exact_mod_cast hE i hi
    have he0:0<(e i:ℝ):=by linarith
    have h:=abs_add_le (x (i+1)-x i/(e i:ℝ)) (x i/(e i:ℝ))
    rw[sub_add_cancel,abs_div,abs_of_pos he0] at h
    have hDiv:u i/(e i:ℝ)≤u i:=div_le_self (hu i) he
    dsimp[u] at *
    linarith[hStep i hi]
  obtain ⟨j,hj,hj2⟩:=hCrit
  have hStrong:u (j+1)≤u j/2+C:=by
    have he:2≤(e j:ℝ):=by exact_mod_cast hj2
    have he0:0<(e j:ℝ):=by linarith
    have h:=abs_add_le (x (j+1)-x j/(e j:ℝ)) (x j/(e j:ℝ))
    rw[sub_add_cancel,abs_div,abs_of_pos he0] at h
    have hDiv:u j/(e j:ℝ)≤u j/2:=div_le_div_of_nonneg_left (hu j) (by norm_num) he
    dsimp[u] at *
    linarith[hStep j hj]
  have hChain:∀n≤q,u n≤u 0+(n:ℝ)*C-(if j<n then u j/2 else 0):=by
    intro n
    induction n with
    | zero=>intro _;simp
    | succ n ih=>
      intro hn
      have hnlt:n<q:=by omega
      have hprev:=ih (by omega)
      by_cases he:n=j
      · subst n
        rw[if_pos (by omega)]
        rw[if_neg (by omega)] at hprev
        push_cast
        linarith
      · by_cases hlt:j<n
        · rw[if_pos (by omega)]
          rw[if_pos hlt] at hprev
          push_cast
          linarith[hOne n hnlt]
        · rw[if_neg (by omega)]
          rw[if_neg hlt] at hprev
          push_cast
          linarith[hOne n hnlt]
  have hQ:=hChain q le_rfl
  rw[if_pos hj] at hQ
  have hClose':u 0≤u q+B:=by
    have H:=abs_add_le (x 0-x q) (x q)
    rw[sub_add_cancel,abs_sub_comm (x 0) (x q)] at H
    exact H.trans (by dsimp[u];linarith)
  have hJ:u j≤2*((q:ℝ)*C+B):=by linarith
  have hProp:∀n k,k+n≤q→u (k+n)≤u k+(n:ℝ)*C:=by
    intro n
    induction n with
    | zero=>intro k hk;simp
    | succ n ih=>
      intro k hk
      have H:=ih k (by omega)
      have Hstep:=hOne (k+n) (by omega)
      rw[show k+n.succ=k+n+1 by omega]
      push_cast
      linarith
  intro i hi
  by_cases hji : j ≤ i
  · have H:=hProp (i-j) j (by omega)
    rw[Nat.add_sub_of_le hji] at H
    have hN:((i-j:ℕ):ℝ)≤q:=by exact_mod_cast (show i-j≤q by omega)
    have Hc:=mul_le_mul_of_nonneg_right hN hC
    dsimp[u] at *
    linarith
  · have Hq:=hProp (q-j) j (by omega)
    rw[Nat.add_sub_of_le hj.le] at Hq
    have Hi:=hProp i 0 (by omega)
    rw[zero_add] at Hi
    have hN:((q-j:ℕ):ℝ)+(i:ℝ)≤q:=by
      have H:q-j+i≤q:=by omega
      exact_mod_cast H
    have Hc:=mul_le_mul_of_nonneg_right hN hC
    dsimp[u] at *
    nlinarith

end GeneralMultibrot.ActualNormalizedFilledEnd
