/- Actual finite-lag additive corner cutoff. The normalized
period p is bounded above by b^L for the chosen finite lag L.
No absolute orbit period or index appears in the cutoff.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALNoncircularConstants
@[expose] public section
noncomputable section
open scoped Classical
open GeneralMultibrot.ActualALNoncircularConstants GeneralMultibrot.ActualALBoundedLagLightBudget
namespace GeneralMultibrot.ActualALFixedLagCornerCut
set_option autoImplicit false

theorem actual_AL_fixed_lag_corner_bound {d b p m:ℕ}{δ:ℝ}
    (hd:2≤d)(Par:Parameters d b δ)
    (hp:p≤lagPeriodBound Par)(hm:m≤14*p)
    (I:Finset (Fin m))(t:ℕ)(ht:t≤Par.S*p):
    6*(I.card:ℝ)*(d:ℝ)^t≤additiveCorner Par:=by
  have hm':I.card≤14*lagPeriodBound Par:=(show I.card≤m by simpa using Finset.card_le_univ I).trans (hm.trans (Nat.mul_le_mul_left _ hp))
  have hD:(d:ℝ)^t≤(additiveDegree Par:ℝ):=by
    unfold additiveDegree
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega))
      (ht.trans (Nat.mul_le_mul_left _ hp))
  have hI:(I.card:ℝ)≤14*(lagPeriodBound Par:ℝ):=by exact_mod_cast hm'
  calc
    _≤6*(14*(lagPeriodBound Par:ℝ))*(additiveDegree Par:ℝ):=
      mul_le_mul (mul_le_mul_of_nonneg_left hI (by norm_num)) hD (by positivity) (by positivity)
    _=additiveCorner Par:=by unfold additiveCorner;ring

/-- Strengthen the LAST width cutoff to pay the outer test's
corner mask as well. This does not feed into the chosen lag
or local-loss constants; it is one additional finite cutoff
depending only on d,b,δ and the already fixed Par. -/
theorem actual_AL_extended_width_cut {d b:ℕ}(hd:2≤d)(hb:2≤b){δ:ℝ}(hδ:0<δ)
    (Par:Parameters d b δ):
    ∃K₀:ℝ,0<K₀∧∀K≥K₀,
      0<K∧4*Par.C/Par.ε≤K∧424*(d:ℝ)≤K∧
      additiveLight Par≤Par.ε*K∧
      additiveCorner Par≤Par.«λ»*wideFraction d*K∧
      additiveCorner Par≤Par.ε*K∧
      6/δ≤wideFraction d*K/(2*(b:ℝ)^2):=by
  obtain ⟨K₀,hK,hCut⟩:=actual_last_width_cut hd hb hδ Par
  let B:=max K₀ (additiveCorner Par/Par.ε)
  refine ⟨B,hK.trans_le (le_max_left _ _),?_⟩
  intro K hBK
  obtain ⟨hK',h₁,h₂,h₃,h₄,_,h₆⟩:=hCut K ((le_max_left _ _).trans hBK)
  have h₅:additiveCorner Par≤Par.ε*K:=by
    have h:= (div_le_iff₀ Par.εpos).1 ((le_max_right K₀ _).trans hBK)
    simpa [mul_comm] using h
  exact ⟨hK',h₁,h₂,h₃,h₄,h₅,h₆⟩

end GeneralMultibrot.ActualALFixedLagCornerCut
