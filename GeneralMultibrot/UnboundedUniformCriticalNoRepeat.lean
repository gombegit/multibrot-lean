/-
Private GeneralMultibrot research development.
Actual uniform exclusion of ANY early critical-orbit repeat in the presence of a
genuine nearly neutral period-n cycle. The finite puncture area
estimate applies directly to the genuine forward invariant set.
-/
module
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.UnboundedPuncturedHalfplaneArea
public import GeneralMultibrot.PostcriticalIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedUniformCriticalNoRepeat
open UnboundedFiniteOrbitArea
set_option maxHeartbeats 1500000

/-- No early critical repetition through (M+1)n at any actual complex parameter with
a genuine nonzero multiplier within a uniform O(1/(M+3)) of one.
The statement includes attracting and repelling complex branches.
It does not assume a hyperbolic component or a chosen lift. -/
theorem actual_uniform_critical_no_repeat :
    ∃ ε : ℝ,0<ε ∧ ∀ d n M : ℕ,2≤d→∀ c z : ℂ,
      ExactPeriodicPoint d c z n→
      ‖cycleMultiplier d c z n-1‖≤ε/((M:ℝ)+3)→
      ∀ i j : ℕ,i<j→j≤(M+1)*n→criticalOrbit d c i≠criticalOrbit d c j := by
  classical
  let ε := (1:ℝ)/(500000*Real.pi)
  have hε : 0<ε := by unfold ε;positivity
  have hε2 : ε≤1/2 := by unfold ε;rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [Real.pi_gt_three]
  refine ⟨ε,hε,?_⟩
  intro d n M hd c z hz hμ i j hij hj hcoll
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
  have hcoll' : orbitPoint d c 0 i=orbitPoint d c 0 j := hcoll
  let A := (Finset.range j).image (fun t=>orbitPoint d c 0 t)
  let B := (Finset.range n).image (fun t=>orbitPoint d c z t)
  let S := A∪B
  have hS0 : (0:ℂ)∈S := Finset.mem_union.2 (.inl
    (Finset.mem_image.2 ⟨0,Finset.mem_range.2 (by omega),orbitPoint_zero _ _ _⟩))
  have hSz : z∈S := Finset.mem_union.2 (.inr
    (Finset.mem_image.2 ⟨0,Finset.mem_range.2 hn,orbitPoint_zero _ _ _⟩))
  have hcS : c∈S := by
    by_cases h : 1<j
    · exact Finset.mem_union.2 (.inl
        (Finset.mem_image.2 ⟨1,Finset.mem_range.2 h,by simp [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)]⟩))
    · have hi0 : i=0 := by omega
      have hj1 : j=1 := by omega
      rw [hi0,hj1,orbitPoint_zero] at hcoll'
      have he : orbitPoint d c 0 1=c := by simp [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)]
      rw [he] at hcoll'
      rwa [←hcoll']
  have hS : ∀ w∈S,f c w∈S := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hw
      have ht' := Finset.mem_range.1 ht
      have he : f c (orbitPoint d c 0 t)=orbitPoint d c 0 (t+1) := by rw [orbitPoint_succ];rfl
      rw [he]
      by_cases h : t+1<j
      · exact Finset.mem_union.2 (.inl (Finset.mem_image.2 ⟨t+1,Finset.mem_range.2 h,rfl⟩))
      · rw [show t+1=j by omega,←hcoll']
        exact Finset.mem_union.2 (.inl (Finset.mem_image.2 ⟨i,Finset.mem_range.2 hij,rfl⟩))
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hw
      have ht' := Finset.mem_range.1 ht
      have he : f c (orbitPoint d c z t)=orbitPoint d c z (t+1) := by rw [orbitPoint_succ];rfl
      rw [he]
      by_cases h : t+1<n
      · exact Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨t+1,Finset.mem_range.2 h,rfl⟩))
      · rw [show t+1=n by omega,hz.periodic.2]
        exact hSz
  have hZ : cyc c n z⊆S := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨t,ht,rfl⟩))
  have hS2 : 2≤S.card := by
    have hsub : ({0,z}:Finset ℂ)⊆S := by
      intro w hw
      rcases Finset.mem_insert.1 hw with h|h
      · rwa [h]
      · rw [Finset.mem_singleton] at h
        rwa [h]
    exact (show 2=({0,z}:Finset ℂ).card from (Finset.card_pair (Ne.symm hz0)).symm).le.trans (Finset.card_le_card hsub)
  have hcard : S.card≤(M+2)*n := by
    have hA : A.card≤j := (Finset.card_image_le).trans (by simp)
    have hB : B.card≤n := (Finset.card_image_le).trans (by simp)
    have hh : S.card≤j+n := (Finset.card_union_le A B).trans (Nat.add_le_add hA hB)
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


/-- No two of the early actual critical orbit points coincide, with a
constant independent of both period and degree. -/
theorem actual_uniform_critical_injective :
    ∃ ε : ℝ,0<ε ∧ ∀ d n M : ℕ,2≤d→∀ c z : ℂ,
      ExactPeriodicPoint d c z n→
      ‖cycleMultiplier d c z n-1‖≤ε/((M:ℝ)+3)→
      InjOn (criticalOrbit d c) (Iic ((M+1)*n)) := by
  obtain ⟨ε,hε,h⟩ := actual_uniform_critical_no_repeat
  refine ⟨ε,hε,?_⟩
  intro d n M hd c z hz hμ i hi j hj he
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact False.elim (h d n M hd c z hz hμ i j hlt hj he)
  · exact heq
  · exact False.elim (h d n M hd c z hz hμ j i hgt hi he.symm)

/-- At the root itself no repetition at ANY depth; only a positive
return fixing a point with multiplier one is needed. -/
theorem actual_parabolic_critical_injective {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hn : 0<n) (hfix : orbitPoint d c z n=z) (hmu : cycleMultiplier d c z n=1) :
    Function.Injective (criticalOrbit d c) := by
  have hc : orbitPoint d c 0 1=c := by simp [orbitPoint,criticalIter,zero_pow (by omega : d≠0)]
  have hshift : ∀ i : ℕ,orbitPoint d c c i=criticalIter d c (criticalOrbit d c i) := by
    intro i
    change orbitPoint d c c i=(criticalOrbit d c i)^d+c
    rw [←criticalOrbit_succ]
    change orbitPoint d c c i=orbitPoint d c 0 (i+1)
    rw [orbitPoint_add,hc]
  intro i j he
  rcases lt_trichotomy i j with hij|hij|hji
  · exact False.elim (GeneralMultibrot.PostcriticalIntegral.parabolic_critical_orbit_no_repetition
      hd hn hfix hmu hij (by rw [hshift,hshift,he]))
  · exact hij
  · exact False.elim (GeneralMultibrot.PostcriticalIntegral.parabolic_critical_orbit_no_repetition
      hd hn hfix hmu hji (by rw [hshift,hshift,he]))

end GeneralMultibrot.UnboundedUniformCriticalNoRepeat
