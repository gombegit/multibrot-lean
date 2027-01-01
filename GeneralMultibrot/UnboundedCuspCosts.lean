/-
Private GeneralMultibrot research development.
Actual d-degree cusp cost estimates (Jaswal Lemma 2.4(b)).
Port of the corresponding general source argument in Kurik
MLC/Cusps.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. Correct d log L and (d−1) log L estimates are derived
from the true critical value distance and cusp covering product.
-/
module
public import GeneralMultibrot.UnboundedCuspTransport

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
open Set Filter Topology Metric Complex
open scoped Real BigOperators
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
variable {c : ℂ} {n : ℕ} {b : ℕ→ℂ}

/-- True critical-value distance and nearest puncture on the
actual orbit, in degree d. -/
theorem lemma_2_4_b_sets (hC : Cycle c n b) {r' : ℝ} (hr : Moduli n b r') :
    c∉orb n b ∧ infDist c (orb n b)=‖c-b 1‖ ∧ ‖c-b 1‖=‖b 0‖^Deg.d ∧
      (∀ x∈orb n b,‖c-b 1‖≤‖c-x‖) := by
  have hd : ∀ i,‖c-b (i+1)‖=‖b i‖^Deg.d := fun i=>by
    rw [hC.step,sub_add_cancel_right,norm_neg,norm_pow]
  have hpred : ∀ x∈orb n b,∃ i,x=b (i+1) := by
    obtain dummy := hC.pos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
    refine ⟨i+n-1,?_⟩
    rw [Nat.sub_add_cancel (by omega),hC.per]
  have h1 : ‖c-b 1‖=‖b 0‖^Deg.d := hd 0
  have h2 : ∀ x∈orb n b,‖c-b 1‖≤‖c-x‖ := fun x hx=>by
    obtain ⟨i,rfl⟩ := hpred x hx
    rw [h1,hd]
    gcongr
    exact hr.low i
  have h3 : c∉orb n b := fun h=>by
    have hh := h2 c h
    rw [sub_self,norm_zero,h1] at hh
    exact (not_le_of_gt (pow_pos (norm_pos_iff.2 hr.pos) _)) hh
  refine ⟨h3,?_,h1,h2⟩
  exact le_antisymm (by rw [←dist_eq_norm];exact infDist_le_dist_of_mem (mem_orb hC))
    (by rw [le_infDist ⟨b 1,mem_orb hC⟩];intro x hx;rw [dist_eq_norm];exact h2 x hx)

lemma added_orb (hC : Cycle c n b) (hn : 2≤n) (hc : c∉orb n b) : Added c b (orb n b) {c} where
  fin := (orb n b).finite_toSet
  nontriv := orb_nontrivial hC hn
  finV := finite_singleton _
  disj := by simpa using hc
  cycle _ := mem_orb hC
  image z hz := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    rw [←hC.step]
    exact Or.inl (mem_orb hC)
  crit := Or.inr rfl

/-- In the actual d-degree cycle with L=R/r, total costs obey
Σκ≤d log L+C₂; the minimum-phase preimage cost is ≥log L−C₂;
and the remaining preimage transport costs are at most
log|μ|+(d−1)log L+2C₂. C₂ is independent of d, period and L
for the fixed cusp theory. -/
theorem lemma_2_4_b (hU : Uniformization) :
    ∃ C₂≥0,∀ (c : ℂ) (n : ℕ) (b : ℕ→ℂ) (r' : ℝ),Cycle c n b→2≤n→Moduli n b r'→
      (∑ i∈Finset.range n,cost (orb n b) (orb n b∪{c}) (b i))≤(Deg.d:ℝ)*Real.log (r'/‖b 0‖)+C₂ ∧
      Real.log (r'/‖b 0‖)-C₂ ≤ cost (orb n b) (pre c (orb n b∪{c})) (b 0) ∧
      (∑ i∈Finset.Ico 1 n,cost (orb n b) (pre c (orb n b∪{c})) (b i))≤
        Real.log ‖mult n b‖+((Deg.d:ℝ)-1)*Real.log (r'/‖b 0‖)+2*C₂ := by
  obtain ⟨C₁,hC1,hCost⟩ := lemma_2_2_b hU
  have hC0 := one_le_C₀ hU
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogC : 0≤Real.log C₀ := Real.log_nonneg hC0
  have hl2C : Real.log (2*C₀)=Real.log 2+Real.log C₀ := Real.log_mul (by norm_num) (by positivity)
  refine ⟨C₁+Real.log (2*C₀),by rw [hl2C];linarith,?_⟩
  intro c n b r' hC hn hr
  obtain ⟨hc,_,hc1,hc2⟩ := lemma_2_4_b_sets hC hr
  have hA := added_orb hC hn hc
  obtain ⟨hκs,_,_,hsum⟩ := lemma_2_4_a hU hC hr.ne hA
  have hB := orb_nontrivial hC hn
  have hr0 : 0<‖b 0‖ := norm_pos_iff.2 hr.pos
  obtain ⟨j,hj0,hjn,hj⟩ := hr.mem
  have hL1 : ‖b 0‖≤r' := hj ▸ hr.low j
  set L := r'/‖b 0‖ with hL
  have hLone : 1≤L := (one_le_div hr0).2 hL1
  have hLpos : 0<L := by linarith
  have hrL : r'=L*‖b 0‖ := by rw [hL];field_simp
  have hlogL : 0≤Real.log L := Real.log_nonneg hLone
  have hs1 : spacing (orb n b) (b 1) ≤ 2*L^Deg.d*‖b 0‖^Deg.d := by
    have hne : b (j+1)≠b 1 := fun h=>by
      rcases (Nat.lt_or_ge (j+1) n) with h1|h1
      · have := hC.inj (show j+1∈Iio n from h1) (show 1∈Iio n by simp;omega) h
        omega
      · have h2 : j+1=0+n := by omega
        rw [h2,hC.per] at h
        exact zero_ne_one (hC.inj (by simp;omega) (by simp;omega) h)
    refine (spacing_le (mem_orb hC) hne).trans ?_
    rw [hC.step,hC.step 0,add_sub_add_right_eq_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,hj,hrL,mul_pow]
    have hpw : 1≤L^Deg.d := one_le_pow₀ hLone
    nlinarith [pow_nonneg (norm_nonneg (b 0)) Deg.d]
  have hins : (orb n b∪{c}:Set ℂ)=insert c (orb n b:Set ℂ) := union_singleton
  have hsumκ : (∑ i∈Finset.range n,cost (orb n b) (orb n b∪{c}) (b i))=
      ∑ x∈orb n b,cost (orb n b) (orb n b∪{c}) x := by
    rw [orb,Finset.sum_image fun x hx y hy h=>hC.inj (by simpa using hx) (by simpa using hy) h]
  have hfirst : (∑ i∈Finset.range n,cost (orb n b) (orb n b∪{c}) (b i))≤
      (Deg.d:ℝ)*Real.log L+(C₁+Real.log (2*C₀)) := by
    rw [hsumκ,←Finset.add_sum_erase _ _ (mem_orb hC : b 1∈orb n b),hins]
    have h1 := hCost (orb n b) hB c hc (b 1) (mem_orb hC) hc2
    have h2 := lemma_2_2_c hU (orb n b).finite_toSet hB (mem_orb hC : b 1∈orb n b) hc
    have h3 : Real.log (max 1 (spacing (orb n b) (b 1)/‖c-b 1‖))≤Real.log 2+(Deg.d:ℝ)*Real.log L := by
      have he : Real.log 2+(Deg.d:ℝ)*Real.log L=Real.log (2*L^Deg.d) := by
        rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      rw [he]
      apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
      apply max_le
      · have hpw : 1≤L^Deg.d := one_le_pow₀ hLone
        linarith
      · rw [hc1,div_le_iff₀ (by positivity)]
        exact hs1
    rw [hl2C]
    linarith
  have hsecond : Real.log L-(C₁+Real.log (2*C₀))≤cost (orb n b) (pre c (orb n b∪{c})) (b 0) := by
    rcases lt_or_ge L 2 with h2|h2
    · have h3 : Real.log L≤Real.log 2 := Real.log_le_log hLpos h2.le
      have := hκs 0
      rw [hl2C]
      linarith
    · have hpre0 : (0:ℂ)∈pre c (orb n b∪{c}) := by
        have hd : Deg.d≠0 := by have := Deg.hd;omega
        simp [pre,hd]
      have hpf := pre_finite c hA.fin'
      have hpn := hA.nontriv.mono hA.subset_pre
      have hs := spacing_le hpre0 hr.pos.symm
      rw [zero_sub,norm_neg] at hs
      have h3 := (lemma_2_1_a hU hpf hpn (hA.subset_pre (hA.cycle 0))).2
      have h4 := (lemma_2_1_a hU hA.fin hA.nontriv (hA.cycle 0)).1
      have h4' := (lemma_2_1_a hU hpf hpn (hA.subset_pre (hA.cycle 0))).1
      have h6 : (L-1)*‖b 0‖≤ spacing (orb n b) (b 0) := by
        rw [spacing,le_infDist (diff_nonempty hB _)]
        rintro x ⟨hx,hne⟩
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        have hi0 : 0 < i := Nat.pos_of_ne_zero fun h=>hne (by rw [h];rfl)
        have h7 := hr.second i hi0 (Finset.mem_range.1 hi)
        have h8 := norm_sub_norm_le (b i) (b 0)
        rw [dist_comm,dist_eq_norm]
        rw [hrL] at h7
        linarith
      have h7 : 0 < rad (pre c (orb n b∪{c})) (b 0) := (spacing_pos hpf hpn _).trans_le h4'
      have h8 : L/(2*C₀)≤rad (orb n b) (b 0)/rad (pre c (orb n b∪{c})) (b 0) := by
        rw [div_le_div_iff₀ (by positivity) h7]
        have h9 : rad (pre c (orb n b∪{c})) (b 0)≤C₀*‖b 0‖ := h3.trans (by gcongr)
        have h10 : L*‖b 0‖≤2*rad (orb n b) (b 0) := by nlinarith
        calc
          _≤L*(C₀*‖b 0‖) := by gcongr
          _=C₀*(L*‖b 0‖) := by ring
          _≤C₀*(2*rad (orb n b) (b 0)) := by gcongr
          _=_ := by ring
      have h9 := Real.log_le_log (by positivity) h8
      rw [Real.log_div (by positivity) (by positivity)] at h9
      rw [cost]
      linarith
  refine ⟨hfirst,hsecond,?_⟩
  rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega),←Finset.range_eq_Ico] at hsum
  rw [zero_add] at hsum
  linarith

end GeneralMultibrot.UnboundedCuspTheory
