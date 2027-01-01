/-
Exact geometric input sufficient for actual deep-return rigidity:
raw filled angular-sector capture, critical itinerary and marked phase
contacts. All continuum fullness and connectedness consequences are
derived by the actual all-degree proofs rather than assumed.
-/
module
public import GeneralMultibrot.ActualLittleConnected
@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledTargetPullback
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualLittleConnected
namespace GeneralMultibrot.RawMarkedDeepReturns

noncomputable def source (d : ℕ) (c : ℂ) (n : ℕ) (N : Set ℂ) (y : ℂ) : Set ℂ :=
  connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' target N y) 0

def trapped (d : ℕ) (c : ℂ) (n : ℕ) (N : Set ℂ) (y : ℂ) : Set ℂ :=
  {z | ∀ j : ℕ, (((criticalIter d c)^[n])^[j]) z ∈ source d c n N y}

/-- Only physical raw-region information is supplied. In particular no
    topology of the little filled Julia sets, no modulus/straightening or
    QC comparison maps are included. -/
structure RawMarkedCycle (d : ℕ) (c : ℂ) (n : ℕ) where
  D : Set ℂ
  N : Set ℂ
  y : ℂ
  ρ : ℝ
  filledTarget : RawFill D N y ρ
  compactCapture : Set ℂ
  captureClosed : IsClosed compactCapture
  captureInside : compactCapture ⊆ D
  capture : ∀ z ∈ source d c n N y, (criticalIter d c)^[n] z ∈ D → z∈compactCapture
  earlierSkip : ∀ z ∈ source d c n N y, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0
  orbit : (0:ℂ) ∈ trapped d c n N y
  contact : ℕ→ℂ
  phaseTouch : ∀ i k, i < k → k < n →
    ∀ z ∈ ((criticalIter d c)^[i] '' trapped d c n N y) ∩
      ((criticalIter d c)^[k] '' trapped d c n N y), z=contact k

/-- A true raw marked-cycle entry yields a genuine LittleReturn with all
    of the nonseparation and finite-intersection conditions used by the
    density and rigidity theorems. -/
theorem actual_little_return_of_raw_marked_cycle {d n : ℕ} (hd : 2 ≤ d) {c : ℂ} (hn : 0 < n)
    (R : RawMarkedCycle d c n) :
    ∃ L : LittleReturn d c n, (0:ℂ)∈littleFill L ∧
      (∀ i, 0 < i → i < n → ∀ u ∈ littleFill L,(criticalIter d c)^[i] u≠0) ∧
      IsPreconnected (littleCycle L)ᶜ ∧
      (∀ i j : ℕ,i < n → j < n → i≠j →
        (((criticalIter d c)^[i] '' littleFill L) ∩
         ((criticalIter d c)^[j] '' littleFill L)).Finite) := by
  have hWb : Bornology.IsBounded (source d c n R.N R.y) :=
    (ActualMarkedPreimageIsolation.iterate_preimage_bounded hd c n R.filledTarget.target_bounded).subset
      (connectedComponentIn_subset _ _)
  let L := ActualMarkedLittleReturn.returnOfComponent hd c R.filledTarget.target_open
    R.filledTarget.target_bounded
    (R.filledTarget.pullback_closure_in (return_continuous d c n) hWb
      R.captureClosed R.captureInside R.capture) R.earlierSkip
  have hEq : littleFill L = trapped d c n R.N R.y := rfl
  have h0 : (0:ℂ)∈littleFill L := R.orbit
  have hTouch : ∀ i k,i < k → k < n →
      ∀ z ∈ ((criticalIter d c)^[i] '' littleFill L) ∩
        ((criticalIter d c)^[k] '' littleFill L),z=R.contact k := by
    simpa only [hEq] using R.phaseTouch
  have hFull := actual_littleCycle_full_from_marking hd hn L rfl R.filledTarget.target_bounded
    R.filledTarget.target_full R.earlierSkip h0 R.contact hTouch
  refine ⟨L,h0,fun i hi hin u hu => R.earlierSkip u (littleFill_subset_U L hu) i hi hin,hFull,?_⟩
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact (finite_singleton (R.contact j)).subset (fun z hz => hTouch i j h hj z hz)
  · exact (finite_singleton (R.contact i)).subset (fun z hz => hTouch j i h hi z ⟨hz.2,hz.1⟩)

theorem deep_little_returns_from_raw_markings {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (h : ∀ N : ℕ,∃ n ≥ N,0 < n ∧ Nonempty (RawMarkedCycle d c n)) :
    DeepLittleReturns d c := by
  intro N
  obtain ⟨n,hnN,hn,⟨R⟩⟩ := h N
  exact ⟨n,hnN,hn,actual_little_return_of_raw_marked_cycle hd hn R⟩

/-- Actual arbitrary-degree boundary rigidity from raw finite geometric
    markings and the genuine finite QC comparison maps. -/
theorem boundary_rigidity_from_raw_markings {d : ℕ} (hd : 2 ≤ d)
    {c c' : ℂ} (hc : c ∈ frontier (multibrotSet d)) (hc' : c'∈multibrotSet d)
    (h : ∀ N : ℕ,∃ n ≥ N,0 < n ∧ Nonempty (RawMarkedCycle d c n))
    {A : ℕ→ℂ→ℂ} {τ : ℕ→ℝ} {K : ℝ}
    (hQC : ∀ n,NoWanderingDomains.IsQCGeometric (A n) K)
    (hcut : ∀ n z,τ n < greenPotential d c z →
      A n z = GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd c'
        (GeneralMultibrot.ActualDynamicalBoettcher.globalPhi d hd c z))
    (hτ : Tendsto τ atTop (nhds 0)) : c=c' :=
  deep_boundary_rigidity_from_comparisons hd hc hc' (deep_little_returns_from_raw_markings hd h) hQC hcut hτ

end GeneralMultibrot.RawMarkedDeepReturns
