/-
Private GeneralMultibrot research development.
Actual uniform exclusion of early critical-orbit collisions with any
genuine nearly neutral period-n cycle. The finite puncture area
estimate applies directly to the genuine forward invariant set.
-/
module
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.UnboundedPuncturedHalfplaneArea

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedUniformCriticalAvoidance
open UnboundedFiniteOrbitArea
set_option maxHeartbeats 1500000

/-- No collision through (M+1)n at any actual complex parameter with
a genuine nonzero multiplier within a uniform O(1/(M+3)) of one.
The statement includes attracting and repelling complex branches.
It does not assume a hyperbolic component or a chosen lift. -/
theorem actual_uniform_critical_avoidance :
    ∃ ε : ℝ,0<ε ∧ ∀ d n M : ℕ,2≤d→∀ c z : ℂ,
      ExactPeriodicPoint d c z n→
      ‖cycleMultiplier d c z n-1‖≤ε/((M:ℝ)+3)→
      ∀ l≤(M+1)*n,criticalOrbit d c l≠z := by
  classical
  let ε := (1:ℝ)/(500000*Real.pi)
  have hε : 0<ε := by unfold ε;positivity
  have hε2 : ε≤1/2 := by unfold ε;rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [Real.pi_gt_three]
  refine ⟨ε,hε,?_⟩
  intro d n M hd c z hz hμ l hl hcoll
  let _ : DynamicsDegree := ⟨d,hd⟩
  let m := cycleMultiplier d c z n
  have hn : 0<n := hz.1
  let δ := 2*ε/((M:ℝ)+3)
  have hδ : 0<δ := by unfold δ;positivity
  have hδ2 : δ≤1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmN : 1/2≤‖m‖ := by
    have hh' := norm_add_le ((1:ℂ)-m) m
    rw [sub_add_cancel,norm_one,show (1:ℂ)-m=-(m-1) by ring,norm_neg] at hh'
    have hsmall : ‖m-1‖≤1/2 := hμ.trans ((div_le_self hε.le (by nlinarith [(Nat.cast_nonneg M : (0:ℝ)≤M)] : 1≤(M:ℝ)+3)).trans hε2)
    linarith
  have hm0 : m≠0 := norm_ne_zero_iff.1 (by linarith)
  have hmInv : ‖1-(m^1)⁻¹‖≤δ := by
    rw [pow_one,show 1-m⁻¹=(m-1)/m by field_simp,norm_div,div_le_iff₀ (norm_pos_iff.2 hm0)]
    have he : ε/((M:ℝ)+3)=δ*(1/2) := by unfold δ;ring
    calc
      ‖m-1‖≤ε/((M:ℝ)+3) := hμ
      _=δ*(1/2) := he
      _≤δ*‖m‖ := mul_le_mul_of_nonneg_left hmN hδ.le
  have hCycle : IsCycle c n z m := ⟨hz.1,hz.2,deriv_iterate_eq_cycleMultiplier _ _ _ _⟩
  have hz0 : z≠0 := by
    intro h
    apply hm0
    exact (cycleMultiplier_eq_zero_iff hd _ _ _).2 ⟨0,hn,h⟩
  have hcoll' : orbitPoint d c 0 l=z := hcoll
  have hEnd : orbitPoint d c 0 (l+n)=z := by
    rw [add_comm,orbitPoint_add,hcoll',hz.periodic.2]
  let S := (Finset.range (l+n)).image (fun j=>orbitPoint d c 0 j)
  have hS0 : (0:ℂ)∈S := Finset.mem_image.2 ⟨0,Finset.mem_range.2 (by omega),orbitPoint_zero _ _ _⟩
  have hSz : z∈S := Finset.mem_image.2 ⟨l,Finset.mem_range.2 (by omega),hcoll'⟩
  have hcS : c∈S := by
    by_cases h : 1<l+n
    · exact Finset.mem_image.2 ⟨1,Finset.mem_range.2 h,by simp [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)]⟩
    · have hl0 : l=0 := by omega
      have hzero := hcoll'
      rw [hl0,orbitPoint_zero] at hzero
      exact False.elim (hz0 hzero.symm)
  have hS : ∀ w∈S,f c w∈S := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hw
    have hj' := Finset.mem_range.1 hj
    have he : f c (orbitPoint d c 0 j)=orbitPoint d c 0 (j+1) := by
      rw [orbitPoint_succ]
      rfl
    rw [he]
    by_cases h : j+1<l+n
    · exact Finset.mem_image.2 ⟨j+1,Finset.mem_range.2 h,rfl⟩
    · rw [show j+1=l+n by omega,hEnd]
      exact hSz
  have hZ : cyc c n z⊆S := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hw
    have hj' := Finset.mem_range.1 hj
    refine Finset.mem_image.2 ⟨j+l,Finset.mem_range.2 (by omega),?_⟩
    rw [orbitPoint_add,hcoll']
    rfl
  have hS2 : 2≤S.card := by
    have hsub : ({0,z}:Finset ℂ)⊆S := by
      intro w hw
      rcases Finset.mem_insert.1 hw with h|h
      · rwa [h]
      · rw [Finset.mem_singleton] at h
        rwa [h]
    exact (show 2=({0,z}:Finset ℂ).card from (Finset.card_pair (Ne.symm hz0)).symm).le.trans (Finset.card_le_card hsub)
  have hcard : S.card≤(M+2)*n := by
    have hh : S.card≤l+n := by unfold S;exact (Finset.card_image_le).trans (by simp)
    exact hh.trans (by rw [show (M+2)*n=(M+1)*n+n by ring];omega)
  have hArea := est_finite UnboundedPunctureCharts.actual_cuspUniformization
    UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hcS hS hCycle hm0 hZ hS2 (k:=1) (by omega) hδ hδ2 hmInv
  have hcardR : (S.card:ℝ)≤((M:ℝ)+2)*(n:ℝ) := by exact_mod_cast hcard
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hArea' : (n:ℝ)/(104000*δ)≤2*Real.pi*(((M:ℝ)+2)*(n:ℝ)) := hArea.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hArea'' := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<104000) hδ)).1 hArea'
  have hcanc : (1:ℝ)≤2*Real.pi*((M:ℝ)+2)*(104000*δ) := by
    apply (mul_le_mul_iff_of_pos_right hnR).1
    nlinarith only [hArea'']
  have hden : 0<(M:ℝ)+3 := by positivity
  have he : 2*Real.pi*((M:ℝ)+2)*(104000*δ)=(416000/500000)*(((M:ℝ)+2)/((M:ℝ)+3)) := by
    unfold δ ε
    field_simp [Real.pi_ne_zero,hden.ne'] <;> ring
  rw [he] at hcanc
  have hh : ((M:ℝ)+2)/((M:ℝ)+3)<1 := (div_lt_one hden).2 (by linarith)
  nlinarith only [hcanc,hh]

end GeneralMultibrot.UnboundedUniformCriticalAvoidance
