/- The final nonoptimized universal Drach/KL coefficient.
Every geometric term is exposed: actual inner finite degree,
normalized collar height, actual physical loop length lower bound,
and the finite outer puncture area. Constants are independent of
degree or iterate, except the permitted smallness threshold. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace GeneralMultibrot.ActualDrachCoveringNumerics

/-- A fixed universal positive L bounds the chosen C∞ transition.
The local ball area coefficient and loop-charging coefficient are
made explicit, without attempting to optimize either. -/
def widthConstant(L:ℝ):ℝ:=256*Real.pi*L^2
def lengthConstant(L:ℝ):ℝ:=1/(40*L*widthConstant L)
def areaConstant(L:ℝ):ℝ:=64*L^2
def finalCoefficient(L:ℝ):ℕ:=max 2 ⌈4*areaConstant L/(lengthConstant L)^2⌉₊

theorem widthConstant_pos {L:ℝ}(hL:0<L):0<widthConstant L:=by unfold widthConstant;positivity
theorem lengthConstant_pos {L:ℝ}(hL:0<L):0<lengthConstant L:=by unfold lengthConstant;positivity [widthConstant_pos hL]
theorem areaConstant_pos {L:ℝ}(hL:0<L):0<areaConstant L:=by unfold areaConstant;positivity

/-- Finite global width estimate from the actual ball separator
gives a linear lower bound on each regular level's physical length. -/
theorem lower_level_length {L μ ℓ:ℝ}(hL:0<L)(hμ:0<μ){D e:ℕ}(hD:0<D)(he:e≤D)
    (hSmall:μ<1/(2*widthConstant L*(D:ℝ)))
    (hWidth:1/μ≤widthConstant L*(20*L*ℓ+(e:ℝ))):
    lengthConstant L/μ≤ℓ:=by
  have hC:=widthConstant_pos hL
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  have hER:(e:ℝ)≤D:=by exact_mod_cast he
  have h1:= (lt_div_iff₀ (by positivity:0<2*widthConstant L*(D:ℝ))).1 hSmall
  have h2:widthConstant L*(e:ℝ)<1/(2*μ):=by
    apply (lt_div_iff₀ (by positivity:0<2*μ)).2
    nlinarith [mul_le_mul_of_nonneg_left hER (by positivity:0≤widthConstant L*(2*μ))]
  unfold lengthConstant
  apply (div_le_iff₀ hμ).2
  apply (div_le_iff₀ (by positivity:0<40*L*widthConstant L)).2
  have h3:= (div_le_iff₀ hμ).1 hWidth
  have h4:= (lt_div_iff₀ (by positivity:0<2*μ)).1 h2
  nlinarith [h3,h4]

/-- The actual Drach area/length inequality, after absorbing the
true finite puncture cost, gives a universal relaxed Covering
constant and a threshold depending only on eta and D. -/
theorem covering_numerical_finish {L η:ℝ}(hL:0<L)(hη:0<η){D:ℕ}(hD:0<D):
    ∃eps:ℝ,0<eps∧∀(μ ν β:ℝ)(e N:ℕ),
      0<μ→0<ν→e≤D→e≤N→η*μ<β→μ<eps→
      (lengthConstant L/μ)^2*(β/2)≤
        (e:ℝ)^2*(areaConstant L/ν+2*Real.pi*(D:ℝ))→
      ν<((finalCoefficient L:ℝ)/η)*(N:ℝ)^2*μ:=by
  let c:=lengthConstant L
  let B:=areaConstant L
  have hc:0<c:=lengthConstant_pos hL
  have hB:0<B:=areaConstant_pos hL
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  let eps:=min (1/(2*widthConstant L*(D:ℝ))) (c^2*η/(8*Real.pi*(D:ℝ)^3))
  have heps:0<eps:=lt_min (by positivity [widthConstant_pos hL]) (by positivity)
  refine ⟨eps,heps,?_⟩
  intro μ ν β e N hμ hν he hN hColl hμeps hArea
  have heR:(e:ℝ)≤D:=by exact_mod_cast he
  have hNR:(e:ℝ)≤N:=by exact_mod_cast hN
  have hSmall:μ<c^2*η/(8*Real.pi*(D:ℝ)^3):=hμeps.trans_le (min_le_right _ _)
  have hCost:(e:ℝ)^2*(2*Real.pi*(D:ℝ))<c^2*η/(4*μ):=by
    have hs:μ*(8*Real.pi*(D:ℝ)^3)<c^2*η:=(lt_div_iff₀ (by positivity)).1 hSmall
    apply (lt_div_iff₀ (by positivity:0<4*μ)).2
    have hE:(e:ℝ)^2≤(D:ℝ)^2:=pow_le_pow_left₀ (by positivity) heR 2
    have HH:=mul_le_mul_of_nonneg_left hE (show 0≤(8*Real.pi*(D:ℝ)*μ) by positivity)
    nlinarith
  have hLow:c^2*η/(2*μ)<(c/μ)^2*(β/2):=by
    have hPos:0<(c/μ)^2:=sq_pos_of_pos (div_pos hc hμ)
    calc _=(c/μ)^2*(η*μ/2):=by field_simp [hμ.ne'] <;> ring
         _<_:=mul_lt_mul_of_pos_left (by linarith) hPos
  change (c/μ)^2*(β/2)≤(e:ℝ)^2*(B/ν+2*Real.pi*(D:ℝ)) at hArea
  have hGain:c^2*η/(4*μ)<(e:ℝ)^2*(B/ν):=by
    have H:=hLow.trans_le hArea
    have hh:c^2*η/(2*μ)=2*(c^2*η/(4*μ)):=by ring
    rw [hh] at H
    nlinarith [H,hCost]
  have hCoeff:(4*B/c^2)≤(finalCoefficient L:ℝ):=by
    have H:4*B/c^2≤(⌈4*B/c^2⌉₊:ℝ):=Nat.le_ceil _
    exact H.trans (by
      unfold finalCoefficient B c
      exact_mod_cast (le_max_right (2:ℕ) ⌈4*areaConstant L/(lengthConstant L)^(2:ℕ)⌉₊))
  have hFinish:ν<(4*B/c^2)/η*(e:ℝ)^2*μ:=by
    have H:= (div_lt_iff₀ (by positivity:0<4*μ)).1 hGain
    have HH:=mul_lt_mul_of_pos_right H hν
    have hK:((e:ℝ)^2*(B/ν)*(4*μ))*ν=4*B*(e:ℝ)^2*μ:=by
      field_simp [hν.ne'] <;> ring
    rw [hK] at HH
    have hDen:0<c^2*η:=by positivity
    have hh:(4*B/c^2)/η*(e:ℝ)^2*μ=(4*B*(e:ℝ)^2*μ)/(c^2*η):=by ring
    rw [hh]
    apply (lt_div_iff₀ hDen).2
    nlinarith
  refine hFinish.trans_le ?_
  gcongr

end GeneralMultibrot.ActualDrachCoveringNumerics
