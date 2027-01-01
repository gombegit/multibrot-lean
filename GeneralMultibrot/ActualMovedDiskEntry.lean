/- Private GeneralMultibrot research development.
Actual moved marked ray entry from a single genuine loop contour.
The remaining dynamical hypotheses (actual contour separation, based
radius injectivity, and actual center ray lift radius) are explicit.
-/
module
public import GeneralMultibrot.ActualMovedDiskRadius

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.Slod GeneralMultibrot.ActualMarkedMotionFamily
open GeneralMultibrot.ActualMovedDiskRadius
namespace GeneralMultibrot.ActualMovedDiskEntry

/-- The true moved disk lies entirely in the component of the complement
of the actual contour containing its based center. -/
theorem actual_moved_disk_component {W : ℤ → ℂ → ℂ} {M : Motion} {P : ℂ → ℂ}
    {μ μ₁ η R : ℝ} (hμμ : μ∈Icc 0 μ₁) (hμ : μ₁<1)
    (hη : 0<η) (hR : 0<R)
    (hM : ∀ s∈ball (0:ℂ) 1,∀ i,M.H s (W i 0)=W i s)
    (hP : Univ (range fun i=>W i 0)ᶜ P) :
    ∃ N : ℕ,∀ {k a₀ a : ℝ},0<k→0<a₀→2*Real.exp N*a₀≤a→a₀≤a→a<k→
      InjOn P (ball 0 (1-a₀/k))→∀ {C : Set ℂ},
      (∀ p∈C,∃ i : ℤ,∃ δ : ℝ,0<δ ∧ ‖p-W i μ‖≤R*δ ∧
        ∀ j,η*δ≤|‖W j μ-W i μ‖-‖p-W i μ‖|)→
      (fun u=>M.H μ (P u)) '' ball 0 (1-a/k)⊆connectedComponentIn Cᶜ (M.H μ (P 0)) := by
  obtain ⟨N,hN⟩ := moved_disk_avoids_loop_contour hμμ hμ hη hR hM hP
  refine ⟨N,?_⟩
  intro k a₀ a hk ha₀ ha ha' hak hi C hC
  have hA : 0<a := ha₀.trans_le ha'
  have hρ : 0<1-a/k := by rw [sub_pos,div_lt_one hk];exact hak
  have hsub : ball (0:ℂ) (1-a/k)⊆ball 0 1 :=
    ball_subset_ball (by linarith [div_pos hA hk])
  let S := (fun u=>M.H μ (P u)) '' ball 0 (1-a/k)
  have hconn : IsPreconnected S :=
    (convex_ball (0:ℂ) (1-a/k)).isPreconnected.image _
      ((M.H μ).continuous.comp_continuousOn (hP.diff.continuousOn.mono hsub))
  have hm : M.H μ (P 0)∈S := ⟨0,mem_ball_self hρ,rfl⟩
  have hdis := hN hk ha₀ ha ha' hi hC
  exact hconn.subset_connectedComponentIn hm (by
    intro z hz hzC
    exact Set.disjoint_left.1 hdis hz hzC)

/-- Marked motion is constructed, not assumed. As soon as the true
moving contour satisfies the loop-circle condition, a true ray point
inside the smaller based disk at the center lies on the same side as its
moving marked vertex. This is the actual motion step of the entry lemma. -/
theorem actual_marked_moved_disk_entry {T : Set (ℂ → ℂ)}
    (hD : ∀ g∈T,DifferentiableOn ℂ g (ball 0 1))
    (hI : ∀ g∈T,∀ g'∈T,∀ s∈ball (0:ℂ) 1,g s=g' s→g=g')
    {W : ℤ → ℂ → ℂ} (hW : ∀ i,W i∈T) {B Y : ℂ → ℂ} (hB : B∈T) (hY : Y∈T)
    {P : ℂ → ℂ} (hP : Univ (range fun i=>W i 0)ᶜ P) (hP0 : P 0=B 0)
    {μ μ₁ η R : ℝ} (hμμ : μ∈Icc 0 μ₁) (hμ : μ₁<1)
    (hη : 0<η) (hR : 0<R) :
    ∃ N : ℕ,∀ {k a₀ a : ℝ},0<k→0<a₀→2*Real.exp N*a₀≤a→a₀≤a→a<k→
      InjOn P (ball 0 (1-a₀/k))→Y 0∈P '' ball 0 (1-a/k)→∀ {C : Set ℂ},
      (∀ p∈C,∃ i : ℤ,∃ δ : ℝ,0<δ ∧ ‖p-W i μ‖≤R*δ ∧
        ∀ j,η*δ≤|‖W j μ-W i μ‖-‖p-W i μ‖|)→
        Y μ∈connectedComponentIn Cᶜ (B μ) := by
  obtain ⟨M,hM⟩ := motion_of_marked_functions hD hI
  have hM' : ∀ s∈ball (0:ℂ) 1,∀ i,M.H s (W i 0)=W i s := fun s hs i=>hM _ (hW i) s hs
  obtain ⟨N,hN⟩ := actual_moved_disk_component hμμ hμ hη hR hM' hP
  refine ⟨N,?_⟩
  intro k a₀ a hk ha₀ ha ha' hak hi hy C hC
  have hμb : (μ:ℂ)∈ball 0 1 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hμμ.1]
    exact hμμ.2.trans_lt hμ
  have hside := hN hk ha₀ ha ha' hak hi hC
  rw [hP0,hM B hB _ hμb] at hside
  apply hside
  obtain ⟨u,hu,he⟩ := hy
  refine ⟨u,hu,?_⟩
  change M.H (μ:ℂ) (P u)=Y μ
  rw [he,hM Y hY _ hμb]

end GeneralMultibrot.ActualMovedDiskEntry
