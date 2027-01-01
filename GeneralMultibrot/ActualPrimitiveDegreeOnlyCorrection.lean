/- Explicit degree-only finite-horizon correction threshold.
The actual first-return distortion is not confused with the
distortion over the whole marked Kahn horizon. The width diagram
can be reindexed at the latter larger factor without changing a
single arc, phase label, horizontal weight, or physical local width. -/
module
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
set_option autoImplicit false
set_option maxHeartbeats 600000

def correctionHorizon (d:ℕ):ℕ:=max 2 (horizon d)
def correctionCap (d:ℕ):ℝ:=min (1/1000) (1/(400*(correctionHorizon d:ℝ)))

theorem actual_correction_horizon_pos (d:ℕ):0<correctionHorizon d:=
  lt_of_lt_of_le (by decide:0<2) (le_max_left _ _)

theorem actual_correction_cap_pos (d:ℕ):0<correctionCap d:=by
  have hH:0<(correctionHorizon d:ℝ):=by exact_mod_cast actual_correction_horizon_pos d
  exact lt_min (by norm_num) (one_div_pos.mpr (mul_pos (by norm_num) hH))

/-- Elementary reciprocal majorant, with no dependence on any orbit
or absolute period. The inequality holds even when the final linear
factor is nonpositive. -/
theorem actual_pow_linear_majorant (n:ℕ){x:ℝ}(hx:0≤x):
    (1+x)^n*(1-(n:ℝ)*x)≤1:=by
  induction n with
  |zero=>simp
  |succ n ih=>
    rw [pow_succ,Nat.cast_succ]
    calc
      (1+x)^n*(1+x)*(1-((n:ℝ)+1)*x)
        =(1+x)^n*((1+x)*(1-((n:ℝ)+1)*x)):=by ring
      _≤(1+x)^n*(1-(n:ℝ)*x):=mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (sq_nonneg x)]) (by positivity)
      _≤1:=ih

/-- A single chosen correction threshold works for the whole genuine
horizon τ=horizon d, with room to spare below 1.05. -/
theorem actual_degree_only_correction_bound (d:ℕ){e:ℝ}(he:0≤e)(hCap:e≤correctionCap d):
    let H:=correctionHorizon d
    let κ:ℝ:=(1+e)^2/(1-2*e)
    let Λ:ℝ:=κ^H
    e≤1/1000∧1≤κ∧0<Λ∧κ^2≤Λ∧Λ≤400/391∧Λ≤1.05:=by
  intro H κ Λ
  have he1000:e≤1/1000:=hCap.trans (min_le_left _ _)
  have hHp:0<(H:ℝ):=by exact_mod_cast actual_correction_horizon_pos d
  have hH2:2≤H:=le_max_left _ _
  have hDen:0<1-2*e:=by linarith
  have hκ:1≤κ:=by
    dsimp [κ]
    rw [le_div_iff₀ hDen]
    nlinarith [sq_nonneg e]
  have hκ9:κ≤1+9*e:=by
    dsimp [κ]
    rw [div_le_iff₀ hDen]
    nlinarith [mul_nonneg he (show 0≤5-19*e by linarith)]
  have hHe:(H:ℝ)*(9*e)≤9/400:=by
    have heH:e≤1/(400*(H:ℝ)):=hCap.trans (min_le_right _ _)
    have hh: e*(400*(H:ℝ))≤1:=(le_div_iff₀ (by positivity)).1 heH
    nlinarith only [hh]
  have h391:(391/400:ℝ)≤1-(H:ℝ)*(9*e):=by linarith
  have hLin:=actual_pow_linear_majorant H (show 0≤9*e by positivity)
  have hPow:(1+9*e)^H≤400/391:=by
    have hh:= (mul_le_mul_of_nonneg_left h391 (show 0≤(1+9*e)^H by positivity)).trans hLin
    linarith only [hh]
  have hΛ:Λ≤400/391:=((pow_le_pow_left₀ (zero_le_one.trans hκ) hκ9 H)).trans hPow
  exact ⟨he1000,hκ,pow_pos (zero_lt_one.trans_le hκ) H,pow_le_pow_right₀ hκ hH2,hΛ,
    hΛ.trans (by norm_num)⟩

/-- Enlarge only the allowable uniform factor in the *same* actual
diagram. This is no re-selection of classes or geometric data. -/
def actual_widen_arcs {p:ℕ}[NeZero p]{κ₀ κ₁ w Wout Cerr:ℝ}(A:Arcs p κ₀ w Wout Cerr)
    (hκ:κ₀≤κ₁)(hκ₁:κ₁≤1.05):Arcs p κ₁ w Wout Cerr where
  Arc:=A.Arc
  fin:=A.fin
  rev:=A.rev
  asrc:=A.asrc
  atgt:=A.atgt
  X:=A.X
  V:=A.V
  lw:=A.lw
  rev_rev:=A.rev_rev
  asrc_rev:=A.asrc_rev
  X_rev:=A.X_rev
  X_nonneg:=A.X_nonneg
  V_nonneg:=A.V_nonneg
  card_arc:=A.card_arc
  w_pos:=A.w_pos
  κ_ge:=A.κ_ge.trans hκ
  κ_le:=hκ₁
  inc_le:=A.inc_le
  lw_le:=fun i=>(A.lw_le i).trans (mul_le_mul_of_nonneg_right hκ A.w_pos.le)
  err:=A.err
  vert:=A.vert

theorem actual_widen_arcs_exact {p:ℕ}[NeZero p]{κ₀ κ₁ w Wout Cerr:ℝ}(A:Arcs p κ₀ w Wout Cerr)
    (hκ:κ₀≤κ₁)(hκ₁:κ₁≤1.05):
    let B:=actual_widen_arcs A hκ hκ₁
    B.Arc=A.Arc∧B.horiz=A.horiz∧
    (∀α:A.Arc,B.rev α=A.rev α∧B.asrc α=A.asrc α∧B.atgt α=A.atgt α∧B.X α=A.X α)∧
    ∀i:ZMod p,B.lw i=A.lw i∧B.V i=A.V i:=by
  exact ⟨rfl,rfl,fun α=>⟨rfl,rfl,rfl,rfl⟩,fun i=>⟨rfl,rfl⟩⟩

/-- A width amplification with constant C and one uniformly bounded
outer width gives a lower bound for the actual central height h₀;
neither p nor the depth appears in the lower bound. -/
theorem actual_height_from_uniform_width_amplification {p:ℕ}(hp:0<p)
    {C w Wout Wcap κ h₀:ℝ}(hC:0<C)(hw:0<w)(hcap:0≤Wcap)(hW:Wout≤Wcap)
    (hκ:1≤κ)(hκ':κ≤1.05)(hh:0<h₀)(hScale:h₀*(κ*w)=1)
    (hAmp:C*((p:ℝ)*w)-(p:ℝ)≤Wout):
    C/(1.05*(1+Wcap))≤h₀:=by
  have hp1:1≤(p:ℝ):=by exact_mod_cast hp
  have hWbound:C*w≤1+Wcap:=by
    by_contra! h
    have hPos:0≤C*w-1:=by linarith
    have hM:=mul_le_mul_of_nonneg_right hp1 hPos
    nlinarith only [hAmp,hW,hM,h]
  have hKbound:κ*(C*w)≤1.05*(1+Wcap):=
    (mul_le_mul_of_nonneg_left hWbound (zero_le_one.trans hκ)).trans
      (mul_le_mul_of_nonneg_right hκ' (by positivity))
  have hMult:=mul_le_mul_of_nonneg_left hKbound hh.le
  have he:h₀*(κ*(C*w))=C:=by
    calc _=C*(h₀*(κ*w)):=by ring
      _=C:=by rw [hScale,mul_one]
  rw [he] at hMult
  exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hMult)

end GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
