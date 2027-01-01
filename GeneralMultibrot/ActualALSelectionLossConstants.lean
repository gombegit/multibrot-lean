/- Finite loss tolerances for the actual AL star selection.
The multiplicative local sheet bound C is chosen BEFORE the lag;
additive budgets may depend on the subsequent fixed lag. This
is purely scalar, not a physical S4 theorem. -/
module
public import GeneralMultibrot.ActualALStarSelectionScalar
@[expose] public section
noncomputable section
namespace GeneralMultibrot.ActualALSelectionLossConstants
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem actual_local_loss_constants {b:ℕ}(hb:0<b){C δ:ℝ}(hC:0≤C)(hδ:0<δ)(hδ':δ<1/8):
    ∃θ «λ»:ℝ,0<θ∧θ≤1∧0<«λ»∧«λ»≤1/16∧
      2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*C)≤δ:=by
  have hbR:1≤(b:ℝ):=by exact_mod_cast (show 1≤b by omega)
  have hb2:1≤(b:ℝ)^2:=by nlinarith
  let θ:=δ/(16*(b:ℝ)^2*(C+1))
  have hd:0<16*(b:ℝ)^2*(C+1):=by positivity
  have hθ:0<θ:=div_pos hδ hd
  have hDen:16≤16*(b:ℝ)^2*(C+1):=by
    have hM:16≤16*(b:ℝ)^2:=by linarith
    calc
      16≤16*(b:ℝ)^2:=hM
      _=16*(b:ℝ)^2*1:=by ring
      _≤16*(b:ℝ)^2*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hθ':θ≤1:=(div_le_one hd).2 (by linarith)
  have eθ:θ*(16*(b:ℝ)^2*(C+1))=δ:=div_mul_cancel₀ δ hd.ne'
  let «λ»:=δ*θ/(256*(b:ℝ)^2)
  have he:0<256*(b:ℝ)^2:=by positivity
  have hLam:0<«λ»:=div_pos (mul_pos hδ hθ) he
  have eLam:«λ»*(256*(b:ℝ)^2)=δ*θ:=div_mul_cancel₀ _ he.ne'
  have hLamUpper:«λ»≤1/16:=by
    apply (div_le_iff₀ he).2
    have hn:=mul_le_mul_of_nonneg_left hθ' hδ.le
    linarith
  have eDiv:(«λ»/θ)*(256*(b:ℝ)^2)=δ:=by
    rw[div_mul_eq_mul_div,eLam,mul_div_cancel_right₀ _ hθ.ne']
  have hA:2*(b:ℝ)^2*(7*«λ»)≤7*δ/128:=by
    have hMul:=mul_le_mul_of_nonneg_left hθ' hδ.le
    nlinarith only[eLam,hMul]
  have hB:2*(b:ℝ)^2*(4*«λ»/θ)=δ/32:=by
    rw[show 4*«λ»/θ=4*(«λ»/θ) by ring]
    nlinarith only[eDiv]
  have hC':2*(b:ℝ)^2*(θ*C)≤δ/8:=by
    have hm:=mul_nonneg (show 0≤2*(b:ℝ)^2 by positivity) hθ.le
    nlinarith only[eθ,hm]
  refine ⟨θ,«λ»,hθ,hθ',hLam,hLamUpper,?_⟩
  rw[show 2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*C)=
    2*(b:ℝ)^2*(7*«λ»)+2*(b:ℝ)^2*(4*«λ»/θ)+2*(b:ℝ)^2*(θ*C) by ring]
  linarith

/-- The finite S6 pruning horizon, with the actual whole diagram
count m≤14p. The bound is linear in the relative period p. -/
theorem actual_pruning_horizon {m p b:ℕ}(hm:m≤14*p)(hp:0<p):
    18*m*b^2+3*(p+1)*b^2≤258*b^2*p:=by
  have h:18*m+3*(p+1)≤258*p:=by omega
  calc
    _=(18*m+3*(p+1))*b^2:=by ring
    _≤258*p*b^2:=Nat.mul_le_mul_right _ h
    _=258*b^2*p:=by ring

/-- The weaker constant supplied by b² actual incident ordered
classes suffices in the scalar record theorem. dEff is a scalar
normalization only and never a physical polynomial degree. -/
theorem actual_record_width_normalization {d b:ℕ}(hd:2≤d)(hb:0<b)
    {K W R:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hR:W/(2*(b:ℝ)^2)≤R):
    2≤4*d*b^2∧K/(8*((4*d*b^2:ℕ):ℝ))≤R:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  have hb1:1≤b^2:=pow_pos hb 2
  have hD:d≤4*d*b^2:=by
    calc
      d≤4*d:=by omega
      _=4*d*1:=by simp
      _≤4*d*b^2:=Nat.mul_le_mul_left (4*d) hb1
  refine ⟨hd.trans hD,?_⟩
  have hh:=div_le_div_of_nonneg_right hW (show 0≤2*(b:ℝ)^2 by positivity)
  have he:(K/(16*(d:ℝ)))/(2*(b:ℝ)^2)=K/(8*((4*d*b^2:ℕ):ℝ)):=by
    push_cast
    field_simp [hdR.ne',hbR.ne'] <;> ring
  rw[←he]
  exact hh.trans hR

end GeneralMultibrot.ActualALSelectionLossConstants
