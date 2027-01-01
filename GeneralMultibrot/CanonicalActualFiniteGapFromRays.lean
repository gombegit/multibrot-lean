/-
Private general-degree Multibrot. The finite true marked
contact-gap theorem interpreted only with the actual physical
finite landed-ray data, no separately assumed real side
partition, ordinary phase set or artificial companion labels.
Construct every physical pair system, every actual sorted
ordinary mark list and the final set of finite essential gaps.
-/
module
public import GeneralMultibrot.CanonicalActualPairedCutConstruction
public import GeneralMultibrot.CanonicalActualFiniteGapClosure

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveHullInversion
set_option maxHeartbeats 2500000

/-- EVERY upper endpoint of the complete translated sorted mark
list is a genuine mark, including the last which is exactly the
first mark in the next turn. -/
theorem actual_sorted_next_is_mark {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h) {C:Set ℂ} {m:ℕ} (r:ℕ→ℝ)
    (hper:r m=r 0+1)
    (hCover:∀ x:ℝ,R.axisPhase x∈C↔∃ j:Fin m,∃ n:ℤ,x=r j+n)
    (j:Fin m) (n:ℤ) : R.axisPhase (r (j+1)+n)∈C := by
  apply (hCover _).mpr
  by_cases h:j.val+1<m
  · exact ⟨⟨j.val+1,h⟩,n,rfl⟩
  · have he:j.val+1=m:=by omega
    have hm:0<m:=by omega
    refine ⟨⟨0,hm⟩,n+1,?_⟩
    rw [he,hper]
    push_cast
    ring

/-- The exact AL4.3 geometric finite essential-gap assertion
with no preassigned ordinary side labels. These are constructed
from the actual finite complete ray portraits and genuine
two-sided companion ray pairs of each fine marked island. -/
theorem actual_finite_gaps_from_complete_paired_rays {d:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈multibrotSet d) {m:ℕ} (K M:Fin m→Set ℂ)
    {Y Cusp:Set ℂ} {φ θ P:Fin m→ℂ→ℂ} {h:Fin m→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h) (hY:IsOpen Y)
    (E:∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hK:∀ i,IsCompact (K i)) (hKF:∀ i,K i⊆filledJuliaSet d c)
    (hMK:∀ i,M i⊆K i) (hMC:∀ i,M i⊆Cusp)
    (hMeet:∀ {i j},i≠j→K i∩K j⊆Cusp)
    (hYK:∀ i,Y⊆(K i)ᶜ)
    (A:∀ i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P i) (h i))
    (R:∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (hRay:∀ i,(actualRayLandingPairs hd c (M i)).Finite)
    (hRayN:∀ i,(actualRayLandingPairs hd c (M i)).Nonempty)
    (hComp:∀ i,∀ v∈actualRayLandingPairs hd c (M i),∃ a b:ℝ,
      a<b∧b<a+1∧(v.1=stripExp (0,a)∨v.1=stripExp (0,b))∧
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 v.2)∧
      (K i∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K i∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
    (γ:C(I,ℂ)) (hNo:∀t,γ t∉Cusp)
    (hγ:∀ t:I,γ t∉⋃ i,K i→γ t∈Y) :
    ∃ b:Fin m→ℕ,∃ r:Fin m→ℕ→ℝ,
      (∀ i,0<b i)∧(∀ (i:Fin m) (j:ℕ),j < b i → r i j < r i (j+1))∧
      (∀ i,r i (b i)=r i 0+1)∧
      (∀ i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃ j:Fin (b i),∃ n:ℤ,x=r i j+n)∧
      {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃ i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h i) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀ t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃ j:Fin (b i),∃ n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}.Finite := by
  classical
  choose C hC hCN hNorm hMark Q hQ using fun i=>actual_construct_complete_paired_system hd hc
    (E i) (hK i) (hKF i) (hMK i) (R i) (hRay i) (hRayN i) (hComp i)
  choose b hb hbp r hlt hper hCover hSide using fun i=>actual_sorted_real_marks hd (R i)
    (hC i) (hCN i) (hNorm i) (hMark i)
  have hCov(i:Fin m)(x:ℝ):(R i).axisPhase x∈C i↔∃ j:Fin (b i),∃ n:ℤ,x=r i j+n :=
    (hMark i x).symm.trans (hCover i x)
  have hSide'(i:Fin m)(x:ℝ)(hx:(R i).axisPhase x∉C i) :=
    hSide i x (fun e=>hx ((hMark i x).mp e))
  have hNext(i:Fin m)(j:Fin (b i))(n:ℤ): (R i).axisPhase (r i (j+1)+n)∈C i :=
    actual_sorted_next_is_mark (R i) (r i) (hper i) (hCov i) j n
  refine ⟨b,r,hbp,hlt,hper,hCover,?_⟩
  exact actual_finite_all_nontrivial_marked_gaps hd hc K M H hY E hK hKF hMK hMC hMeet hYK A R
    C hC Q (fun i j=>hMC i (hQ i j)) b r hlt hper hMark hCov hSide' hNext γ hNo hγ

end GeneralMultibrot.CanonicalFullContinuum
