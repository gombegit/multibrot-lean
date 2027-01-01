/- Actual expanding degree-d angular arithmetic: a positive angular
interval at sufficiently small positive heights covers every direction
at any fixed positive height strictly inside the conjugacy collar. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
open Set Filter Topology Real
namespace GeneralMultibrot.ActualPrimitiveRoundSectorPropagation
noncomputable section

/-- No boundary landing/continuity is assumed for the model exterior
coordinate Q. Only its integer angle periodicity and true degree-d
forward relation in the strict positive collar enter. -/
theorem actual_round_sector_propagation {d:ℕ}(hd:2≤d)
    {C:Set ℂ}{Q:ℝ→ℝ→ℂ}{h e η θ₀:ℝ}
    (hh:0<h)(he:0<e)(hη:0<η)
    (hPeriod:∀t θ:ℝ,∀k:ℤ,Q t (θ+k)=Q t θ)
    (hForward:∀t θ:ℝ,0<t→t<h→Q t θ∈C→Q ((d:ℝ)*t) ((d:ℝ)*θ)∈C)
    (hSector:∀t θ:ℝ,0<t→t<e→θ₀-η<θ→θ<θ₀+η→Q t θ∈C)
    {T:ℝ}(hT:0<T)(hTh:T<h) :
    ∀θ:ℝ,Q T θ∈C:=by
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (max (T/e) (1/η)) hdR
  let D:ℝ:=(d:ℝ)^N
  have hD:0<D:=pow_pos (by linarith) _
  have hDte:T/e<D:=(le_max_left _ _).trans_lt hN
  have hDη:1/η<D:=(le_max_right _ _).trans_lt hN
  have hte:T/D<e:=(div_lt_iff₀ hD).2 (by
    have :=(div_lt_iff₀ he).1 hDte
    linarith)
  have hηD:1/D<η:=(div_lt_iff₀ hD).2 (by
    have :=(div_lt_iff₀ hη).1 hDη
    linarith)
  intro θ
  let k:ℤ:=⌊D*θ₀-θ⌋
  let α:ℝ:=(θ+k)/D
  have hlow:θ₀-η<α:=by
    have hf:=Int.lt_floor_add_one (D*θ₀-θ)
    have hb:(D*θ₀-θ)-1<(k:ℝ):=by dsimp[k];linarith
    have hηmul:1<η*D:=(div_lt_iff₀ hD).1 hηD
    apply (lt_div_iff₀ hD).2
    nlinarith
  have hhi:α<θ₀+η:=by
    have hf:=Int.floor_le (D*θ₀-θ)
    have hb:(k:ℝ)≤D*θ₀-θ:=hf
    apply (div_lt_iff₀ hD).2
    nlinarith [mul_pos hη hD]
  have hstart:=hSector (T/D) α (div_pos hT hD) hte hlow hhi
  have hIter:∀j≤N,Q ((d:ℝ)^j*(T/D)) ((d:ℝ)^j*α)∈C:=by
    intro j
    induction j with
    | zero=>intro _;simpa only [pow_zero,one_mul] using hstart
    | succ j ih=>
      intro hj
      have hjN:j≤N:=by omega
      have hpos:0<(d:ℝ)^j*(T/D):=mul_pos (pow_pos (by linarith) _) (div_pos hT hD)
      have hle:(d:ℝ)^j*(T/D)≤T:=by
        have hp:(d:ℝ)^j≤D:=pow_le_pow_right₀ hdR.le hjN
        calc
          (d:ℝ)^j*(T/D)≤D*(T/D):=mul_le_mul_of_nonneg_right hp (div_nonneg hT.le hD.le)
          _=T:=by field_simp
      have hnext:=hForward _ _ hpos (hle.trans_lt hTh) (ih hjN)
      simpa only [pow_succ',mul_assoc] using hnext
  have hEnd:=hIter N le_rfl
  change Q (D*(T/D)) (D*((θ+(k:ℝ))/D))∈C at hEnd
  rw [show D*(T/D)=T by field_simp,show D*((θ+(k:ℝ))/D)=θ+k by field_simp,
      hPeriod T θ k] at hEnd
  exact hEnd
end
end GeneralMultibrot.ActualPrimitiveRoundSectorPropagation
