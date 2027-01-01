/-
Fullness of actual little filled returns and their finite marked phase
unions. The finite one-point gluing proof is degree independent, adapted
from the pinned FbrA union_nonsep and actual Tau Ceti Janiszewski theorem.
-/
module
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.TauCeti.Topology.FilledHull
public import GeneralMultibrot.TauCeti.Topology.Frontier
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleCycleDensity
open Classical
namespace GeneralMultibrot.LittleCycleFullness

set_option maxHeartbeats 1500000

theorem unbounded_compl_of_bounded {A : Set ℂ} (hA : Bornology.IsBounded A) :
    ¬ Bornology.IsBounded Aᶜ := by
  intro h
  obtain ⟨R,hR⟩ := hA.exists_norm_le
  obtain ⟨S,hS⟩ := h.exists_norm_le
  let z : ℂ := (|R|+|S|+1:ℝ)
  have hz : ‖z‖=|R|+|S|+1 := by
    dsimp [z]; rw [norm_real,Real.norm_of_nonneg (by positivity)]
  by_cases hzA : z ∈ A
  · have h1 := hR z hzA; rw [hz] at h1; linarith [le_abs_self R,abs_nonneg S]
  · have h1 := hS z hzA; rw [hz] at h1; linarith [le_abs_self S,abs_nonneg R]

/-- If a bounded set has no bounded complementary components, its
    complement is preconnected, because every component meets the same
    connected exterior of a sufficiently large disk. -/
theorem compl_preconnected_of_all_components_unbounded {A : Set ℂ}
    (hA : Bornology.IsBounded A)
    (hUnb : ∀ x ∉ A, ¬ Bornology.IsBounded (connectedComponentIn Aᶜ x)) :
    IsPreconnected Aᶜ := by
  obtain ⟨R,hR⟩ := hA.exists_norm_le
  let r := max 0 R
  let E : Set ℂ := {z | r < ‖z‖}
  let b : ℂ := (r+1:ℝ)
  have hb : b ∈ E := by
    change r < ‖b‖
    rw [show ‖b‖=r+1 by dsimp [b]; rw [norm_real,Real.norm_of_nonneg]; positivity]
    linarith
  have hE : E ⊆ Aᶜ := fun z hz hzA =>
    (not_lt_of_ge ((hR z hzA).trans (le_max_right _ _))) hz
  refine isPreconnected_of_forall b ?_
  intro x hx
  let V := connectedComponentIn Aᶜ x
  obtain ⟨z,hz,hzE⟩ : ∃ z ∈ V, z ∈ E := by
    by_contra! h
    exact hUnb x hx (isBounded_iff_forall_norm_le.mpr
      ⟨r,fun z hz => le_of_not_gt (h z hz)⟩)
  have hEV := (exterior_preconnected r (le_max_left _ _)).subset_connectedComponentIn hzE hE
  have hbV : b ∈ V := by
    change b ∈ connectedComponentIn Aᶜ x
    rw [connectedComponentIn_eq hz]
    exact hEV hb
  exact ⟨V,connectedComponentIn_subset _ _,hbV,mem_connectedComponentIn hx,
    isPreconnected_connectedComponentIn⟩

/-- An actual little fill of a full source domain has no holes. The proof
    is on the genuine iterate and does not assume local connectivity,
    straightening, or a polynomial-like hybrid chart. -/
theorem littleFill_full_of_source_full {d n : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (L : LittleReturn d c n) (hU : IsPreconnected L.Uᶜ) :
    IsPreconnected (littleFill L)ᶜ := by
  let B := littleFill L
  have hBc : IsCompact B := littleFill_isCompact L
  have hUb : Bornology.IsBounded L.U := L.compactClosure.isBounded.subset subset_closure
  have hUfill : TauCeti.filledHull L.U = L.U :=
    TauCeti.filledHull_eq_self hU (unbounded_compl_of_bounded hUb)
  refine compl_preconnected_of_all_components_unbounded hBc.isBounded ?_
  intro x hx hHbd
  let H := connectedComponentIn Bᶜ x
  have hHo : IsOpen H := hBc.isClosed.isOpen_compl.connectedComponentIn
  have hHc : IsCompact (closure H) := hHbd.isCompact_closure
  have hxH : x ∈ H := mem_connectedComponentIn hx
  have hclH : closure H ⊆ H ∪ B := by
    simpa [H] using CutTopology.closure_comp hBc.isClosed x
  have hFrH : frontier H ⊆ B := by
    intro z hz
    exact (hclH hz.1).resolve_left (fun h => hz.2 (hHo.interior_eq.symm ▸ h))
  have hBinv : MapsTo ((criticalIter d c)^[n]) B B := fun _ hz => littleFill_return_invariant L hz
  apply hx
  intro j
  let F := ((criticalIter d c)^[n])^[j]
  have hF : Continuous F := (return_continuous d c n).iterate j
  have hFo : IsOpenMap F := by
    rw [show F = (criticalIter d c)^[n*j] by rw [iterate_mul]]
    exact iterate_isOpenMap hd c (n*j)
  have hFFr : frontier (F '' H) ⊆ F '' frontier H := by
    have hcl : closure (F '' H) ⊆ F '' closure H ∪ ∅ := by
      rw [union_empty]
      exact closure_minimal (image_mono subset_closure) (hHc.image hF).isClosed
    simpa using TauCeti.frontier_image_subset_of_closure_subset hFo hcl
  have hFFrU : frontier (F '' H) ⊆ L.U := by
    refine hFFr.trans ?_
    rintro z ⟨w,hw,rfl⟩
    exact littleFill_subset_U L (hBinv.iterate j (hFrH hw))
  have hFbd : Bornology.IsBounded (F '' H) := (hHc.image hF).isBounded.subset
    (image_mono subset_closure)
  have hsub := TauCeti.subset_filledHull_of_frontier_subset hFbd hFFrU
  rw [hUfill] at hsub
  exact hsub ⟨x,hxH,rfl⟩

/-- A finite union of compact full sets that attach only at the one indicated
    point on each incoming member is full. The marked point may vary by
    phase; no common global attachment point is required. -/
theorem finite_marked_union_full (S : ℕ → Set ℂ) (b : ℕ → ℂ) (n : ℕ)
    (hS : ∀ i < n, IsCompact (S i)) (hFull : ∀ i < n, IsPreconnected (S i)ᶜ)
    (hTouch : ∀ i k, i < k → k < n → ∀ z ∈ S i ∩ S k, z=b k) :
    IsCompact (⋃ i ∈ Finset.range n,S i) ∧ IsPreconnected (⋃ i ∈ Finset.range n,S i)ᶜ := by
  induction n with
  | zero => simp [isPreconnected_univ]
  | succ n ih =>
    obtain ⟨a1,a2⟩ := ih (fun i hi => hS i (by omega))
      (fun i hi => hFull i (by omega)) (fun i k hi hk => hTouch i k hi (by omega))
    let A := ⋃ i ∈ Finset.range n,S i
    have he : (⋃ i ∈ Finset.range (n+1),S i) = A ∪ S n := by
      have heq : Finset.range (n+1) = insert n (Finset.range n) := by
        ext k; simp only [Finset.mem_range,Finset.mem_insert]; omega
      rw [heq,Finset.set_biUnion_insert,union_comm]
    rw [he]
    have hB := hS n (by omega)
    refine ⟨a1.union hB,isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
    rw [compl_union] at hx hy
    have hSub : (A ∩ S n).Subsingleton := by
      intro u hu v hv
      obtain ⟨i,hi,hu'⟩ := mem_iUnion₂.mp hu.1
      obtain ⟨j,hj,hv'⟩ := mem_iUnion₂.mp hv.1
      rw [hTouch i n (Finset.mem_range.mp hi) (by omega) u ⟨hu',hu.2⟩,
        hTouch j n (Finset.mem_range.mp hj) (by omega) v ⟨hv',hv.2⟩]
    have h := TauCeti.janiszewski (a:=x) (b:=y)
      a1.isClosed hB.isClosed a1.isBounded hB.isBounded hSub.isPreconnected
      (a2.subset_connectedComponentIn hx.1 subset_rfl hy.1)
      ((hFull n (by omega)).subset_connectedComponentIn hx.2 subset_rfl hy.2)
    exact ⟨_,connectedComponentIn_subset _ _,mem_connectedComponentIn (by rw [compl_union]; exact hx),
      h,isPreconnected_connectedComponentIn⟩

/-- Intersecting two bounded full sets preserves fullness: their connected
    exteriors have a common point beyond both bounding disks. -/
theorem bounded_full_inter {A B : Set ℂ} (hAb : Bornology.IsBounded A)
    (hBb : Bornology.IsBounded B) (hA : IsPreconnected Aᶜ) (hB : IsPreconnected Bᶜ) :
    IsPreconnected (A ∩ B)ᶜ := by
  obtain ⟨R,hR⟩ := hAb.exists_norm_le
  obtain ⟨S,hS⟩ := hBb.exists_norm_le
  let z : ℂ := (|R|+|S|+1:ℝ)
  have hz : ‖z‖=|R|+|S|+1 := by
    dsimp [z]; rw [norm_real,Real.norm_of_nonneg (by positivity)]
  have hzA : z∈Aᶜ := fun hzA => by
    have h1 := hR z hzA; rw [hz] at h1; linarith [le_abs_self R,abs_nonneg S]
  have hzB : z∈Bᶜ := fun hzB => by
    have h1 := hS z hzB; rw [hz] at h1; linarith [le_abs_self S,abs_nonneg R]
  rw [compl_inter]
  exact hA.union z hzA hzB hB

/-- Actual marked phase carriers given as full bounded cuts of the genuine
    global filled Julia set imply fullness of the actual little-cycle union.
    This removes nonseparation as a separate hypothesis once the actual
    identities with the marked physical carriers have been verified. -/
theorem littleCycle_full_of_phase_carriers {d n : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (L : LittleReturn d c n) (P : ℕ → Set ℂ) (b : ℕ → ℂ)
    (hPbd : ∀ i < n, Bornology.IsBounded (P i))
    (hPfull : ∀ i < n, IsPreconnected (P i)ᶜ)
    (hPhase : ∀ i < n, (criticalIter d c)^[i] '' littleFill L = filledJuliaSet d c ∩ P i)
    (hTouch : ∀ i k, i < k → k < n →
      ∀ z ∈ (filledJuliaSet d c ∩ P i) ∩ (filledJuliaSet d c ∩ P k), z=b k) :
    IsPreconnected (littleCycle L)ᶜ := by
  let S := fun i => (criticalIter d c)^[i] '' littleFill L
  have hS : ∀ i < n, IsCompact (S i) := fun i _ =>
    (littleFill_isCompact L).image (return_continuous d c i)
  have hFull : ∀ i < n, IsPreconnected (S i)ᶜ := by
    intro i hi
    rw [show S i = filledJuliaSet d c ∩ P i from hPhase i hi]
    exact bounded_full_inter (isCompact_filledJuliaSet hd c).isBounded (hPbd i hi)
      (filledJuliaSet_compl_connected hd c).isPreconnected (hPfull i hi)
  have hTouch' : ∀ i k, i < k → k < n → ∀ z ∈ S i ∩ S k, z=b k := by
    intro i k hi hk z hz
    exact hTouch i k hi hk z (by simpa only [S,hPhase i (hi.trans hk),hPhase k hk] using hz)
  exact (finite_marked_union_full S b n hS hFull hTouch').2

end GeneralMultibrot.LittleCycleFullness
