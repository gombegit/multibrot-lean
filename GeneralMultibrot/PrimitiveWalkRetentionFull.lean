/-
SPDX-License-Identifier: Apache-2.0
Additive full-global-monodromy variant of our checked same physical
retained-walk integration. The original theorem remains unchanged.
Direct integration of generic CtA–CtC lower retention and genuine
arbitrary-degree physical Kahn-model upper retention. The projection
heavy cutoff is the selected retained class mass c, not the global
discard tolerance eta d. The final width constant depends on d and
fixed geometric counting constants, never on the period.
-/
module
public import GeneralMultibrot.PrimitiveWalkLossFullD
public import GeneralMultibrot.PrimitiveMeasuredRetention
public import GeneralMultibrot.CenterPrimitivePhysicalMarking

@[expose] public section
open Set Finset MeasureTheory ENNReal Filter Topology
open scoped Classical BigOperators
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitiveRetainedAlignment GeneralMultibrot.PrimitiveMeasuredRetention
open GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitivePhysicalMarking
namespace GeneralMultibrot.PrimitiveWalkRetentionFull
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

variable {p : ℕ} [NeZero p] {τ D : ℕ} {κ w Wout Cerr : ℝ}
variable (B : PrimitiveWalkLossFull.Base p τ D κ w Wout Cerr)
variable {N : ℕ} (A : SegmentAlign B.toArcs B.Leaf N) (R : Set B.Leaf)

/-- Raw measured actual segment inputs. The class weight lower bound
and the existence of a positive-weight projected class are not assumed;
they are proved from positive retained mass and the zero-class alternative.
-/
structure RawMeasuredSegments where
  arc_or : ∀ ℓ∈R,∀ ℓ'∈R,A.arc ℓ'≠B.rev (A.arc ℓ)
  tpiece : ℕ→ B.Leaf→ ℕ→ Set ℝ
  tpiece_meas : ∀ t ℓ n,MeasurableSet (tpiece t ℓ n)
  tpiece_sub : ∀ t ℓ n,tpiece t ℓ n⊆Ioo 0 1
  tpiece_disj : ∀ t ℓ n n',n<A.tlen t ℓ→ n'<A.tlen t ℓ→ n≠n'→
    Disjoint (tpiece t ℓ n) (tpiece t ℓ n')
  W : ℕ→ B.Leaf→ ℕ→ ℝ
  W_nonneg : ∀ t ℓ n,0≤W t ℓ n
  same : ∀ t≤N,∀ ℓ∈R,∀ ℓ'∈R,B.walk ℓ'=B.walk ℓ→
    A.tlen t ℓ'=A.tlen t ℓ∧∀ n<A.tlen t ℓ,
      Hom (A.M.Fl t) (A.tseg t ℓ' n) (A.tseg t ℓ n)
  project : ∀ ℓ∈R,∀ t≤N,∀ n<A.tlen t ℓ,0<W t ℓ n→
    (∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)∧
      W t ℓ n+2≤κ*(B.X α+2))∨W t ℓ n+2≤κ*2
  test : ∀ t≤N,∀ ℓ∈R,∀ n<A.tlen t ℓ,∃ ρ:B.UN→ ℝ≥0∞,Measurable ρ∧
    ∫⁻ y,ρ y^2 ∂B.AN≤ENNReal.ofReal (1.1*(W t ℓ n+2)+1)∧
      ∀ ℓ'∈R,∀ n'<A.tlen t ℓ',HomU (A.M.Fl t) (A.tseg t ℓ' n') (A.tseg t ℓ n)→
        1≤B.flow.len ρ ℓ' (tpiece t ℓ' n')

variable (C : RawMeasuredSegments B A R)
variable {C' r : ℕ} {c am : ℝ}

/-- Retained class mass gives true width of each time segment via one
admissible test metric on its entire walk class. -/
theorem weight_ge (hR : Retained B C' r c am R) {ℓ : B.Leaf} (hℓ : ℓ∈R)
    {t : ℕ} (ht : t≤N) {n : ℕ} (hn : n<A.tlen t ℓ) :
    c*w≤κ*(1.1*(C.W t ℓ n+2)+1) := by
  obtain ⟨ρ,hρ,hArea,hTest⟩ := C.test t ht ℓ hℓ n hn
  have h4 := B.flow.length_area hρ (S:={ℓ' | B.walk ℓ'=B.walk ℓ}) (L:=1) (by
    intro ℓ' he
    have hℓ' := hR.full ℓ hℓ ℓ' he
    obtain ⟨e1,e2⟩ := C.same t ht ℓ hℓ ℓ' hℓ' he
    exact (hTest ℓ' hℓ' n (e1 ▸ hn) (Or.inl (e2 n hn))).trans
      (B.flow.len_mono_set (C.tpiece_sub _ _ _)))
  rw [one_pow,one_mul] at h4
  have hκ := B.κ_ge
  have h5 := h4.trans (mul_le_mul_right hArea _)
  rw [←ENNReal.ofReal_mul (by linarith)] at h5
  refine (hR.mass ℓ hℓ).trans (ENNReal.toReal_le_of_le_ofReal ?_ h5)
  have := C.W_nonneg t ℓ n
  positivity

/-- The zero-width alternative cannot carry a positive retained mass
of at least 100. Each projected class is in the actual support and
has weight at least c w/3, as needed for the flag area estimate. -/
theorem proj_mark (hR : Retained B C' r c am R) (hw : 100≤c*w)
    {ℓ : B.Leaf} (hℓ : ℓ∈R) {t : ℕ} (ht : t≤N) {n : ℕ} (hn : n<A.tlen t ℓ) :
    ∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α) ∧
      C.W t ℓ n+2≤κ*(B.X α+2)∧c*w/3≤B.X α := by
  have hκ := B.κ_ge
  have hκ' := B.κ_le
  have h2 : 50≤C.W t ℓ n := by
    by_contra hcon
    rw [not_le] at hcon
    have := weight_ge B A R C hR hℓ ht hn
    nlinarith
  have h1 := weight_ge B A R C hR hℓ ht hn
  rcases C.project ℓ hℓ t ht n hn (by linarith) with ⟨α,h3,h4⟩|h3
  · refine ⟨α,h3,h4,?_⟩
    have hX := B.X_nonneg α
    nlinarith
  · nlinarith

/-- MeasuredSegments with the heavy projection field derived rather
than assumed. -/
def toMeasuredSegments (hR : Retained B C' r c am R) (hw : 100≤c*w) :
    MeasuredSegments (R:=R) (η:=c) A B.flow :=
  ⟨C.arc_or,C.tpiece,C.tpiece_meas,C.tpiece_sub,C.tpiece_disj,C.W,C.W_nonneg,
    fun ℓ hℓ t ht n hn=>proj_mark B A R C hR hw hℓ ht hn,C.test⟩

include A C in
/-- Complete upper retention estimate on the very same family of
walks supplied by the Ct lower-loss proof. -/
theorem actual_retained_upper (hR : Retained B C' r c am R) (hc : 0<c)
    (hw : 100≤c*w) (e : ℕ) (he : 1≤e) (hN : p*e+3*p≤N) :
    B.μ.real R≤(p:ℝ)*w*(6*κ/(2:ℝ)^e) :=
  mass_retained_le A B.flow (toMeasuredSegments B A R C hR hw) hc hw e he hN

/-- The remaining genuine primitive finite marking, stated using the
physical source model and actual segment/width inputs. Ct loss data
do not supply these by themselves. No alignment, upper/lower retention
inequality, or parameter-copy shrinkage is included as a hypothesis. -/
def HasPhysicalRetainedData {d : ℕ} (hd : 2≤d) {a : ℂ} (hcent : IsCenter d a p)
    (M : MarkedCoordinates d p a)
    (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d a i)) (closure (U d a j)))
    (hp : 2≤p) (B : PrimitiveWalkLossFull.Base p (horizon d) (islandDegreeBound d) κ w Wout Cerr) : Prop :=
  ∀ (C' r : ℕ) (c am : ℝ) (R : Set B.Leaf),Retained B C' r c am R→ 100≤c*w→
    ∃ P : PhysicalSegments (d:=d) (c:=a) B.toArcs B.Leaf (p*horizon d),
      Nonempty (RawMeasuredSegments B (actual_segment_alignment hd hcent M hDisj hp P) R)

/-- Degree-uniform actual primitive marked width amplification, with
the exact source four losses derived (not scalar hypotheses). The only
remaining assumptions are geometric input records for the actual
branched/Galois cover, actual measured leaves and physical class marking.
The constants are chosen before the period p. -/
theorem actual_marked_primitive_amplification (d : ℕ) (hd : 2≤d)
    (T : ℕ→ ℕ→ ℕ→ ℕ) {Cerr : ℝ} (hCerr : 0≤Cerr) :
    ∃ C₀>0,∀ (p : ℕ) [NeZero p] (hp : 2≤p) {a : ℂ} (hcent : IsCenter d a p)
      (M : MarkedCoordinates d p a)
      (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d a i)) (closure (U d a j)))
      (κ w Wout : ℝ) (B : PrimitiveWalkLossFull.Base p (horizon d) (islandDegreeBound d) κ w Wout Cerr)
      (_ : PrimitiveLeafExtra d B) (_ : Cover B T),
      HasPhysicalRetainedData hd hcent M hDisj hp B→ C₀*((p:ℝ)*w)-(p:ℝ)≤Wout := by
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
    obtain ⟨P,⟨Q⟩⟩ := hData C' r c am R hR hw2
    let A := actual_segment_alignment hd hcent M hDisj hp P
    have he : 1≤flagDepth d := by
      by_contra h
      have he' : flagDepth d=0 := by omega
      have h' := flagDepth_enough d
      rw [he',pow_zero] at h'
      omega
    have hN : p*flagDepth d+3*p≤p*horizon d := by
      unfold horizon
      rw [Nat.mul_add];omega
    have hu := actual_retained_upper B A R Q hR hc hw2 (flagDepth d) he hN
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
end GeneralMultibrot.PrimitiveWalkRetentionFull
