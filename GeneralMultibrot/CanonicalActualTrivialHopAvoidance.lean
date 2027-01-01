/-
Private general-degree Multibrot. Actual avoiding representatives
for fine side-trivial/hop lower-lower classes in a verified whole
low rectangle. For an isolated nonperiodic island this rectangle
exists by true AF low-image filter on the whole compact island,
not a local-connectivity hypothesis. For attached fans, use the
checked complete true marked side collar; hops across the fan
cusp use actual_marked_fan_hop_bounded_time instead.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedInverseReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Genuine proper ideal lower-lower path in an actual low rectangle
with any prescribed real endpoints x,y there. All positive physical
points avoid the obstacle if the previously proved real rectangle
does. This realizes trivial or adjacent classes without imposing
unproved boundary continuity. -/
theorem actual_low_lower_marked_representative {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h : ℝ} (A : AF Y N P h)
    {D : Set ℂ} {l u τ x y : ℝ} {J K : Set ℝ}
    (hτ : 0<τ) (hx : x∈Icc l u) (hy : y∈Icc l u) (hxJ : x∈J) (hyK : y∈K)
    (hLow : ∀ z∈S h,z∈lowRect l u τ→P z∈D) :
    ∃ β : ProperIdealPath h 0 0 J K,β.path 0=(x:ℂ)∧β.path 1=(y:ℂ)∧
      ∀ t∈Ioo (0:I) 1,P (β.path t)∈D := by
  let ε := min h τ/2
  have hm : 0<min h τ := lt_min A.h_pos hτ
  have hε : 0<ε := half_pos hm
  have hεh : ε<h := (half_lt_self hm).trans_le (min_le_left _ _)
  have hετ : ε<τ := (half_lt_self hm).trans_le (min_le_right _ _)
  let g : I→ℂ := fun t=>((1-(t:ℝ))*x+(t:ℝ)*y:ℝ)+((ε*(t:ℝ)*(1-(t:ℝ)):ℝ):ℂ)*Complex.I
  have gc : Continuous g := by dsimp [g];fun_prop
  have gim (t : I) : (g t).im=ε*(t:ℝ)*(1-(t:ℝ)) := by simp [g]
  have gre (t : I) : (g t).re=(1-(t:ℝ))*x+(t:ℝ)*y := by simp [g]
  have gL (t : I) (ht : t∈Ioo (0:I) 1) : g t∈S h∧g t∈lowRect l u τ := by
    have hPos : 0<(g t).im := by rw [gim];exact mul_pos (mul_pos hε ht.1) (sub_pos.mpr ht.2)
    have hB : (g t).im≤ε := by
      rw [gim]
      have h₁ := mul_le_of_le_one_right hε.le t.2.2
      have h₂ := mul_le_of_le_one_right (mul_nonneg hε.le t.2.1) (sub_le_self _ t.2.1)
      exact h₂.trans h₁
    have hR : (g t).re∈Icc l u := by
      rw [gre]
      exact (convex_Icc l u) hx hy (one_sub_nonneg t) (nonneg t) (sub_add_cancel _ _)
    exact ⟨⟨hPos,hB.trans_lt hεh⟩,hR,hPos,hB.trans_lt hετ⟩
  let β : ProperIdealPath h 0 0 J K :=
    ⟨⟨g,gc⟩,fun t ht=>(gL t ht).1,⟨by simpa [g] using hxJ,by simp [g]⟩,
      ⟨by simpa [g] using hyK,by simp [g]⟩⟩
  exact ⟨β,by simp [β,g],by simp [β,g],fun t ht=>hLow _ (gL t ht).1 (gL t ht).2⟩

/-- For a genuinely isolated nonperiodic compact island admitting
the actual AF, any two prescribed real lower marks have a proper
representative in the small avoiding neighborhood of that whole
island. In particular all flower-trivial side or hop classes on
that island can be realized there, with their original real labels. -/
theorem actual_isolated_nonperiodic_lower_pair {K Y D : Set ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y (𝓝ˢ K) P h) (hD : IsOpen D) (hKD : K⊆D)
    {J L : Set ℝ} {x y : ℝ} (hx : x∈J) (hy : y∈L) :
    ∃ β : ProperIdealPath h 0 0 J L,β.path 0=(x:ℂ)∧β.path 1=(y:ℂ)∧
      ∀ t∈Ioo (0:I) 1,P (β.path t)∈D := by
  obtain ⟨τ,hτ,hLow⟩ := A.low D (hD.mem_nhdsSet.mpr hKD)
  exact actual_low_lower_marked_representative A hτ
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ hx hy
    (fun z hz hz'=>hLow _ hz hz'.2.2)

end GeneralMultibrot.CanonicalFullContinuum
