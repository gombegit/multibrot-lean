/-
SPDX-License-Identifier: Apache-2.0
Degree-general width amplification consumes the actual marked
Kahn alignment directly, without invoking center-only coordinate
construction. This is an additive logical interface; the physical
noncenter Kahn model and actual measured segments still have to be
supplied with their true hypotheses.
-/
module
public import GeneralMultibrot.PrimitiveWalkRetentionFull
@[expose] public section
open Set Finset MeasureTheory ENNReal Filter Topology
open scoped Classical BigOperators
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitiveRetainedAlignment GeneralMultibrot.PrimitiveMeasuredRetention
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.PrimitiveWalkRetentionFull
namespace GeneralMultibrot.ActualPrimitiveNonemptyAlignmentAmplification
noncomputable section
set_option maxHeartbeats 5000000
/-- Degree-uniform actual primitive marked width amplification, with
the exact source four losses derived (not scalar hypotheses). The only
remaining assumptions are geometric input records for the actual
branched/Galois cover, actual measured leaves and physical class marking.
The constants are chosen before the period p. -/
theorem actual_primitive_amplification_from_nonempty_alignment (d : ℕ) (hd : 2≤d)
    (T : ℕ→ ℕ→ ℕ→ ℕ) {Cerr : ℝ} (hCerr : 0≤Cerr) :
    ∃ C₀>0,∀ (p : ℕ) [NeZero p] (hp : 2≤p)
      (κ w Wout : ℝ) (B : PrimitiveWalkLossFull.Base p (horizon d) (islandDegreeBound d) κ w Wout Cerr)
      (_ : PrimitiveLeafExtra d B) (_ : Cover B T),
      (∀ (C' r : ℕ) (c am : ℝ) (R : Set B.Leaf),Retained B C' r c am R→R.Nonempty→100≤c*w→
        ∃ A:SegmentAlign B.toArcs B.Leaf (p*horizon d),Nonempty (RawMeasuredSegments B A R))→
      C₀*((p:ℝ)*w)-(p:ℝ)≤Wout := by
  have hd₀ : 0<d := by omega
  have hD : 0 < islandDegreeBound d := by unfold islandDegreeBound;positivity
  obtain ⟨C',r,c,am,K,hc,ham,hK,hret⟩ :=
    prop_3_11 (horizon d) (islandDegreeBound d) d hD hd₀ T hCerr (η:=eta d) (eta_pos hd₀)
  let w₀ := max 1 (100/c)
  have hw₀ : 0<w₀ := zero_lt_one.trans_le (le_max_left _ _)
  let C₀ := min (1/w₀) (widthConstant d K)
  refine ⟨C₀,lt_min (by positivity) (widthConstant_pos hd₀ hK),?_⟩
  intro p _ hp κ w Wout B E C hData
  have hκ := B.κ_ge
  have hκ' : κ≤21/20 := by linarith [B.κ_le]
  have hW : 0≤Wout := (Finset.sum_nonneg fun i _=>B.V_nonneg i).trans B.vert
  have hpw : 0≤(p:ℝ)*w := by have:=B.w_pos;positivity
  rcases le_or_gt w₀ w with hw|hw
  · have hw1 : 1≤w := (le_max_left _ _).trans hw
    have hw2 : 100≤c*w := by
      have hh : 100/c≤w := (le_max_right _ _).trans hw
      nlinarith [(div_le_iff₀ hc).1 hh]
    obtain ⟨R,hR,hLow⟩ := hret p κ w Wout B E C hw1
    have he : 1≤flagDepth d := by
      by_contra h
      have he' : flagDepth d=0 := by omega
      have h' := flagDepth_enough d
      rw [he',pow_zero] at h'
      omega
    have hN : p*flagDepth d+3*p≤p*horizon d := by
      unfold horizon
      rw [Nat.mul_add];omega
    have hu:B.μ.real R≤(p:ℝ)*w*(6*κ/(2:ℝ)^flagDepth d):=by
      by_cases hNE:R.Nonempty
      · obtain ⟨A,⟨Q⟩⟩ := hData C' r c am R hR hNE hw2
        exact actual_retained_upper B A R Q hR hc hw2 (flagDepth d) he hN
      · have hR0:R=∅:=Set.not_nonempty_iff_eq_empty.1 hNE
        rw[hR0]
        simp only[Measure.real,measure_empty,ENNReal.toReal_zero]
        positivity
    have hl : (p:ℝ)*w*(1/(2*(d:ℝ)*κ)-4*eta d)-K*((p:ℝ)+Wout)≤B.μ.real R := by
      convert hLow using 1 <;> ring
    have hw' := width_lower_from_interfaces (W:=Wout) (K:=K) hd₀ hκ hκ' hpw hK hl hu le_rfl
    exact ((sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hpw) _)).trans hw'
  · have hCw : C₀*w≤1 := by
      calc C₀*w≤(1/w₀)*w := mul_le_mul_of_nonneg_right (min_le_left _ _) B.w_pos.le
        _≤(1/w₀)*w₀ := mul_le_mul_of_nonneg_left hw.le (by positivity)
        _=1 := by field_simp
    have hh := mul_le_mul_of_nonneg_right hCw (Nat.cast_nonneg p)
    nlinarith


end
end GeneralMultibrot.ActualPrimitiveNonemptyAlignmentAmplification
