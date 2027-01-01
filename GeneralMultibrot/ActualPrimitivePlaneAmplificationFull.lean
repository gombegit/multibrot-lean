/- Additive full-global-monodromy actual primitive amplification using
the literal center SegmentAlign built from checked physical plane
Conc/Hom rather than redundant parametrized cuts. The quantitative
argument and constants are unchanged; R=∅ contributes zero mass.
SOURCE-ONLY until the complete actual center and Full retention cone. -/
module
public import GeneralMultibrot.PrimitiveWalkRetentionFull
public import GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
@[expose] public section
noncomputable section
open Set Finset MeasureTheory ENNReal Filter Topology
open scoped Classical BigOperators
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitiveRetainedAlignment GeneralMultibrot.PrimitiveMeasuredRetention
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.PrimitiveWalkRetentionFull
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
namespace GeneralMultibrot.ActualPrimitivePlaneAmplificationFull
set_option maxHeartbeats 5000000
variable {p:ℕ}[NeZero p]{κ w Wout Cerr:ℝ}
def HasPlanePhysicalRetainedData {d:ℕ}(hd:2≤d){a:ℂ}(hcent:IsCenter d a p)
    (M:MarkedCoordinates d p a)(hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d a i)) (closure (U d a j)))
    (hp:2≤p)(B:PrimitiveWalkLossFull.Base p (horizon d) (islandDegreeBound d) κ w Wout Cerr):Prop:=
  ∀(C' r:ℕ)(c am:ℝ)(R:Set B.Leaf),Retained B C' r c am R→100≤c*w→∀hNon:R.Nonempty,
    ∃P:RetainedPlaneGeometry (d:=d) (c:=a) B.toArcs (p*horizon d) R,
      Nonempty (RawMeasuredSegments B (actual_plane_segment_alignment hd hcent M hDisj hp B.toArcs (p*horizon d) R P hNon) R)
/-- Degree-uniform actual primitive marked width amplification, with
the exact source four losses derived (not scalar hypotheses). The only
remaining assumptions are geometric input records for the actual
branched/Galois cover, actual measured leaves and physical class marking.
The constants are chosen before the period p. -/
theorem actual_marked_primitive_amplification_plane (d : ℕ) (hd : 2≤d)
    (T : ℕ→ ℕ→ ℕ→ ℕ) {Cerr : ℝ} (hCerr : 0≤Cerr) :
    ∃ C₀>0,∀ (p : ℕ) [NeZero p] (hp : 2≤p) {a : ℂ} (hcent : IsCenter d a p)
      (M : MarkedCoordinates d p a)
      (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d a i)) (closure (U d a j)))
      (κ w Wout : ℝ) (B : PrimitiveWalkLossFull.Base p (horizon d) (islandDegreeBound d) κ w Wout Cerr)
      (_ : PrimitiveLeafExtra d B) (_ : Cover B T),
      HasPlanePhysicalRetainedData hd hcent M hDisj hp B→ C₀*((p:ℝ)*w)-(p:ℝ)≤Wout := by
  have hd₀ : 0<d := by omega
  have hD : 0 < islandDegreeBound d := by unfold islandDegreeBound;positivity
  obtain ⟨C',r,c,am,K,hc,ham,hK,hret⟩ :=
    prop_3_11 (horizon d) (islandDegreeBound d) d hD hd₀ T hCerr (η:=eta d) (eta_pos hd₀)
  let w₀ := max 1 (100/c)
  have hw₀ : 0<w₀ := zero_lt_one.trans_le (le_max_left _ _)
  let C₀ := min (1/w₀) (widthConstant d K)
  refine ⟨C₀,lt_min (by positivity) (widthConstant_pos hd₀ hK),?_⟩
  intro p _ hp a hcent M hDisj κ w Wout B E C hData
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
      by_cases hNon:R.Nonempty
      · obtain ⟨P,⟨Q⟩⟩ := hData C' r c am R hR hw2 hNon
        exact actual_retained_upper B (actual_plane_segment_alignment hd hcent M hDisj hp B.toArcs (p*horizon d) R P hNon) R Q hR hc hw2 (flagDepth d) he hN
      · have hEmpty:R=∅:=Set.not_nonempty_iff_eq_empty.mp hNon
        rw [hEmpty,measureReal_empty]
        exact mul_nonneg hpw (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hκ)) (by positivity))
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

end GeneralMultibrot.ActualPrimitivePlaneAmplificationFull
#print axioms GeneralMultibrot.ActualPrimitivePlaneAmplificationFull.actual_marked_primitive_amplification_plane
