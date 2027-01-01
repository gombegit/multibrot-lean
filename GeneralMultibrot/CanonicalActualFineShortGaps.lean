/-
Private general-degree Multibrot. Finite true fine-petal contact gaps.
Restrict each genuine compact petal to the compact actual path image.
The path excludes all actual cusp intersections, so these restricted
pieces are disjoint compact sets despite touching petals globally.
Consequently every sufficiently short actual contact gap starts and
ends on the same physical petal. Using the actual marked ordinary
side match and verified small connected excursion estimate, this
gives genuinely finite non-side-trivial gaps.
-/
module
public import GeneralMultibrot.CanonicalActualFanContactLabel
public import GeneralMultibrot.CanonicalActualSmallExcursionTrivial

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 1800000

/-- Along an actual completed path avoiding cusp points, distinct
physical petal contact sets are disjoint compact sets even if the
petals themselves touch. Uniform continuity of the physical curve
then forces sufficiently short consecutive-contact gaps to have
both endpoints on one same actual petal. -/
theorem actual_short_gap_single_petal {m : ℕ} (K : Fin m→Set ℂ) {Cusp : Set ℂ}
    (hK : ∀ i,IsCompact (K i))
    (hMeet : ∀ {i j},i≠j→K i∩K j⊆Cusp)
    (γ : C(I,ℂ)) (hNo : ∀ t,γ t∉Cusp) :
    ∃ δ>0,∀ st∈actualContactGaps (γ⁻¹' (⋃ i,K i)),
      (st.2:ℝ)-(st.1:ℝ)<δ→∃ i,γ st.1∈K i∧γ st.2∈K i := by
  classical
  let A : Fin m→Set ℂ := fun i=>K i∩range γ
  have hA : ∀ i,IsCompact (A i) := fun i=>(hK i).inter_right (isCompact_range γ.continuous).isClosed
  have hDis : ∀ i j,i≠j→Disjoint (A i) (A j) := by
    intro i j hij
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨t,rfl⟩ := hz.2
    exact hNo t (hMeet hij ⟨hz.1,hw.1⟩)
  have hO (i : Fin m) : ∃ O : Set ℂ,IsOpen O∧A i⊆O∧∀ j,i≠j→Disjoint O (A j) := by
    let B := ⋃ j : {j : Fin m // j≠i},A j
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j=>(hA j).isClosed
    have hAB : Disjoint (A i) B := by
      rw [disjoint_left]
      intro z hz hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact disjoint_left.mp (hDis i j j.2.symm) hz hj
    obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation (hA i).isClosed hB hAB
    refine ⟨U,hU,hAU,fun j hij=>?_⟩
    exact hUV.mono_right (fun z hz=>hBV (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hz⟩))
  choose O hOo hAO hOD using hO
  obtain ⟨δ,hδ,hSmall⟩ := actual_short_gap_same_island A O hA hOo hAO hOD γ
  have he : γ ⁻¹' (⋃ i,A i)=γ ⁻¹' (⋃ i,K i) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i,hi.1⟩
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i,hi,mem_range_self t⟩
  refine ⟨δ,hδ,fun st ht hLen=>?_⟩
  obtain ⟨i,hi,hj,_⟩ := hSmall st (he.symm ▸ ht) hLen
  exact ⟨i,hi.1,hj.1⟩

/-- Simultaneous actual small-excursion threshold across finitely many
true physical fine islands and finitely many exact ordinary sides on
each. Each proper lifted gap with both true phase endpoints in one
of these sides is side-trivial if its entire physical image is
sufficiently small near its actual compact contact. -/
theorem actual_finite_fine_side_threshold {m n : ℕ} (K : Fin m→Set ℂ)
    {Y : Set ℂ} {φ θ P : Fin m→ℂ→ℂ} {h : Fin m→ℝ}
    (E : ∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hK : ∀ i,IsCompact (K i)) (hYK : ∀ i,Y⊆(K i)ᶜ)
    (A : ∀ i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P i) (h i))
    (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (a b : Fin m→Fin n→ℝ) (hAB : ∀ i j,a i j<b i j) (hB1 : ∀ i j,b i j<a i j+1) :
    ∃ δ>0,∀ i j,∀ p∈K i,∀ {J L : Set ℝ} (β : ProperIdealPath (h i) 0 0 J L),
      (∀ t∈Ioo (0:I) 1,P i (β.path t)∈ball p δ)→
      (R i).axisPhase (β.path 0).re∈(R i).axisPhase '' Ioo (a i j) (b i j)→
      (R i).axisPhase (β.path 1).re∈(R i).axisPhase '' Ioo (a i j) (b i j)→
      ∃ l : ℤ,(β.path 0).re∈Ioo (a i j+l) (b i j+l)∧(β.path 1).re∈Ioo (a i j+l) (b i j+l) := by
  classical
  have H (ij : Fin m×Fin n) := actual_uniform_small_side_trivial
    (E ij.1) (hK ij.1) (hYK ij.1) (A ij.1) (R ij.1) (hAB ij.1 ij.2) (hB1 ij.1 ij.2)
  choose d hd hδ using H
  by_cases he : (Finset.univ : Finset (Fin m×Fin n)).Nonempty
  · obtain ⟨ij,_,hmin⟩ := Finset.exists_min_image Finset.univ d he
    refine ⟨d ij,hd ij,?_⟩
    intro i j p hp J L β hβ ha hb
    exact hδ (i,j) p hp β (fun t ht=>ball_subset_ball (hmin _ (Finset.mem_univ _)) (hβ t ht)) ha hb
  · refine ⟨1,one_pos,?_⟩
    intro i j
    exact False.elim (he ⟨(i,j),Finset.mem_univ _⟩)

/-- Exact finite nontrivial gap set from actual physical smallness,
actual proper lifts and actual side matches. Here every gap already
has its real marked lift, and small physical gaps belong to the
same physical petal by previous theorem; the side-match incidence
is supplied by the real petal mark correspondence. -/
theorem actual_finite_marked_nontrivial_gaps {C : Set I} {m n : ℕ} (K : Fin m→Set ℂ)
    {Y : Set ℂ} {φ θ P : Fin m→ℂ→ℂ} {h : Fin m→ℝ}
    (E : ∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hK : ∀ i,IsCompact (K i)) (hYK : ∀ i,Y⊆(K i)ᶜ)
    (A : ∀ i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P i) (h i))
    (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (a b : Fin m→Fin n→ℝ) (hAB : ∀ i j,a i j<b i j) (hB1 : ∀ i j,b i j<a i j+1)
    (γ : C(I,ℂ)) (Bad : Set (I×I)) (hBad : Bad⊆actualContactGaps C)
    {ε : ℝ} (hε : 0<ε)
    (hData : ∀ st∈actualContactGaps C,(st.2:ℝ)-(st.1:ℝ)<ε→
      ∃ i j,∃ β : ProperIdealPath (h i) 0 0 univ univ,
      γ st.1∈K i∧
      (∀ t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
      (R i).axisPhase (β.path 0).re∈(R i).axisPhase '' Ioo (a i j) (b i j)∧
      (R i).axisPhase (β.path 1).re∈(R i).axisPhase '' Ioo (a i j) (b i j)∧
      ((∃ l : ℤ,(β.path 0).re∈Ioo (a i j+l) (b i j+l)∧
        (β.path 1).re∈Ioo (a i j+l) (b i j+l))→st∉Bad)) :
    Bad.Finite := by
  obtain ⟨δ,hδ,hSmall⟩ := actual_finite_fine_side_threshold K E hK hYK A R a b hAB hB1
  obtain ⟨τ,hτ,hUC⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) δ hδ
  refine actual_finite_nontrivial_contact_gaps hBad (lt_min hε hτ) ?_
  intro st ht hLen
  have hLenε := hLen.trans_le (min_le_left _ _)
  have hLenτ := hLen.trans_le (min_le_right _ _)
  obtain ⟨i,j,β,hp,hP,ha,hb,hOut⟩ := hData st ht hLenε
  apply hOut
  apply hSmall i j (γ st.1) hp β ?_ ha hb
  intro t ht'
  rw [hP t ht']
  apply mem_ball.mpr
  apply hUC
  have hst := ht.2.2.1
  have hL : (st.1:ℝ)≤((Icc.convexComb st.1 st.2 t:I):ℝ) := Icc.le_convexComb hst.le t
  have hR : ((Icc.convexComb st.1 st.2 t:I):ℝ)≤(st.2:ℝ) := Icc.convexComb_le hst.le t
  change dist ((Icc.convexComb st.1 st.2 t:I):ℝ) (st.1:ℝ)<τ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hL)]
  linarith

end GeneralMultibrot.CanonicalFullContinuum
