/-
Private GeneralMultibrot research development.
Uniform near-one stationary exclusion in the large-isolation
geometric regime, from the kernel-checked sequence contradiction.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationComplete

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationUniform
open GeneralMultibrot.Levin UnboundedLargeIsolationTransport UnboundedLargeIsolationComplete

theorem uniform_near_one_large_isolation_nonstationary {d : ℕ} (hd : 2≤d) :
    ∃ T≥4,∃ η>0,∀ (p : ℕ) (c z : ℂ),
      ExactPeriodicPoint d c z p→z≠0→cycleMultiplier d c z p≠1→
      ‖cycleMultiplier d c z p-1‖<η→LargeIsolationGeometry d p c z T→
      IsEmpty (InvariantCycleData d p c z) := by
  classical
  obtain ⟨T,hT,hNo⟩ := no_stationary_neutral_sequence_large_isolation hd
  refine ⟨T,hT,?_⟩
  by_contra! H
  have hS : ∀ n : ℕ,∃ p : ℕ,∃ c z : ℂ,ExactPeriodicPoint d c z p∧z≠0∧
      cycleMultiplier d c z p≠1∧‖cycleMultiplier d c z p-1‖<1/((n:ℝ)+2)∧
      LargeIsolationGeometry d p c z T ∧ Nonempty (InvariantCycleData d p c z) := by
    intro n
    obtain ⟨p,c,z,hp,hz,hm,hclose,hG,hA⟩ := H (1/((n:ℝ)+2)) (by positivity)
    exact ⟨p,c,z,hp,hz,hm,hclose,hG,hA⟩
  choose p c z hp hz hm hclose hG hA using hS
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  have hHalf : ∀ n : ℕ,1/((n:ℝ)+2)≤(1/2:ℝ) := by
    intro n
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hClose : ∀ n,‖μ n-1‖≤1/2 := fun n=>(hclose n).le.trans (hHalf n)
  have hlo : ∀ n,(1/2:ℝ)≤‖μ n‖ := by
    intro n
    have hh := norm_sub_norm_le (1:ℂ) (μ n)
    rw [norm_one,norm_sub_rev] at hh
    linarith [hClose n]
  have hup : ∀ n,‖μ n‖≤2 := by
    intro n
    have hh := norm_sub_norm_le (μ n) (1:ℂ)
    rw [norm_one] at hh
    linarith [hClose n]
  have hw : ∀ n,‖1-μ n‖≤1 := fun n=>by rw [norm_sub_rev];exact (hClose n).trans (by norm_num)
  have hLimit : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ht
  have hμ : Tendsto μ atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) (Eventually.of_forall fun n=>(hclose n).le) hLimit
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  exact hNo (𝒰:=𝒰) p c z hp hz hm hlo hup hw (hμ.mono_left (Ultrafilter.of_le _))
    (fun n=>Classical.choice (hA n)) hG

/-- The same exclusion applies directly to every genuine analytic
periodic-point continuation and its actual multiplier derivative,
not merely to a rational differential postulate. -/
theorem uniform_near_one_large_isolation_branch_deriv {d : ℕ} (hd : 2≤d) :
    ∃ T≥4,∃ η>0,∀ (p : ℕ) (c z : ℂ),
      ExactPeriodicPoint d c z p→z≠0→cycleMultiplier d c z p≠1→
      cycleMultiplier d c z p≠0→‖cycleMultiplier d c z p-1‖<η→LargeIsolationGeometry d p c z T→
      ∀ γ : ℂ→ℂ,γ c=z→AnalyticAt ℂ γ c→
        (∀ᶠ t in 𝓝 c,orbitPoint d t (γ t) p=γ t)→
        deriv (fun t=>cycleMultiplier d t (γ t) p) c≠0 := by
  obtain ⟨T,hT,η,hη,hNo⟩ := uniform_near_one_large_isolation_nonstationary hd
  refine ⟨T,hT,η,hη,?_⟩
  intro p c z hp hz hm1 hm0 hc hG γ hγ0 hγ hfix hder
  obtain ⟨A⟩ := exists_invariantCycleData_of_periodic_branch_deriv_zero hd hp hγ0 hγ hfix hm0 hm1 hder
  exact (hNo p c z hp hz hm1 hc hG).false A

end GeneralMultibrot.UnboundedLargeIsolationUniform
