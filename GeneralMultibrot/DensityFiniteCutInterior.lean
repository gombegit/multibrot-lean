/-
Elementary topology for the density extension. No assertions about
global hyperbolicity, parameter impressions or the existence of a
nonhyperbolic interior component enter these lemmas.
-/
module
public import GeneralMultibrot.ActualRepellingPairFiniteCutReduction
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
noncomputable section

namespace GeneralMultibrot.DensityFiniteCutInterior

/-- A nonempty bounded open planar set cannot have countable frontier:
the complement of a countable set is connected, whereas the open set
and the complement of its closure give a separation. This generalizes
the existing finite-frontier argument in ActualFinitePuzzleSampleCompleteness. -/
theorem frontier_not_countable_of_open_bounded {U : Set ℂ}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUb : Bornology.IsBounded U) :
    ¬ (frontier U).Countable := by
  intro hF
  have hC : IsConnected (frontier U)ᶜ := hF.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  have hCov : (frontier U)ᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hzCl
      apply hz
      rw [hU.frontier_eq]
      exact ⟨hzCl,hzU⟩
  have hDis : (frontier U)ᶜ ∩ (U ∩ (closure U)ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨_,hz,hz'⟩
    exact hz' (subset_closure hz)
  obtain ⟨a,ha⟩ := hUne
  have haF : a ∉ frontier U := by
    rw [hU.frontier_eq]
    exact fun h => h.2 ha
  rcases (isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected) U (closure U)ᶜ
      hU isClosed_closure.isOpen_compl hCov hDis with h | h
  · obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hUb.closure
    let b : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hbn : R < ‖b‖ := by
      dsimp [b]
      rw [norm_real,Real.norm_of_nonneg (by linarith [le_max_right R (0 : ℝ)])]
      linarith [le_max_left R (0 : ℝ)]
    have hb : b ∉ closure U := fun h => hbn.not_ge (hR _ h)
    have hbF : b ∉ frontier U := fun h => hb (frontier_subset_closure h)
    exact hb (subset_closure (h hbF))
  · exact (h haF) (subset_closure ha)

/-- Deleting a countable subset from an uncountable set leaves two
distinct points; neither connectedness nor closedness is required. -/
theorem nontrivial_sdiff_of_not_countable {S E : Set ℂ}
    (hS : ¬ S.Countable) (hE : E.Countable) : (S \ E).Nontrivial := by
  by_contra h
  have hss : (S \ E).Subsingleton := by
    intro a ha b hb
    by_contra hne
    exact h ⟨a,ha,b,hb,hne⟩
  have hCount : S.Countable := (hss.countable.union hE).mono (by
    intro a ha
    by_cases he : a ∈ E
    · exact Or.inr he
    · exact Or.inl ⟨ha,he⟩)
  exact hS hCount

/-- Closure points of any open connected subset of the actual Multibrot
set are indistinguishable by all its finite physical cuts (not just
rational ray pairs). Puncture the open subset only at its finite
intersection with the cut, and append the two off-cut closure points. -/
theorem indistinguishable_of_open_preconnected_closure {d : ℕ}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUM : U ⊆ multibrotSet d) {a b : ℂ}
    (ha : a ∈ closure U) (hb : b ∈ closure U) :
    Indistinguishable d a b := by
  intro L hL hF haL hbL
  let W := U \ (multibrotSet d ∩ L)
  have hWp : IsPreconnected W :=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E := ℂ)
      (by simp [Complex.rank_real_complex]) hU hUc hF.isClosed hF.isDiscrete
  have hWL : W ⊆ Lᶜ := by
    intro z hz hzL
    exact hz.2 ⟨hUM hz.1,hzL⟩
  have hClose {z : ℂ} (hz : z ∈ closure U) (hzL : z ∉ L) :
      z ∈ closure W := by
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨w,hw,hwU⟩ := mem_closure_iff_nhds.1 hz (O ∩ Lᶜ)
      (inter_mem hO (hL.isOpen_compl.mem_nhds hzL))
    exact ⟨w,hw.1,⟨hwU,fun hwML => hw.2 hwML.2⟩⟩
  let S := insert a (insert b W)
  have hWS : W ⊆ S := (subset_insert b W).trans (subset_insert a (insert b W))
  have hScl : S ⊆ closure W :=
    insert_subset (hClose ha haL) (insert_subset (hClose hb hbL) subset_closure)
  have hSpre : IsPreconnected S := hWp.subset_closure hWS hScl
  have hSL : S ⊆ Lᶜ := insert_subset haL (insert_subset hbL hWL)
  exact hSpre.subset_connectedComponentIn (show a ∈ S by simp [S]) hSL
    (show b ∈ S by simp [S])

/-- The frontier of any component of the ambient interior lies on the
frontier of the original set. The ambient plane is locally connected;
no local connectivity assumption on the subset itself is needed. -/
theorem frontier_interior_component_subset {M : Set ℂ} (c : ℂ) :
    frontier (connectedComponentIn (interior M) c) ⊆ frontier M := by
  intro z hz
  exact ⟨closure_mono ((connectedComponentIn_subset _ _).trans interior_subset)
    (frontier_subset_closure hz),
    TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior c hz⟩

end GeneralMultibrot.DensityFiniteCutInterior
