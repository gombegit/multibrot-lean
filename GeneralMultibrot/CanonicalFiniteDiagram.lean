/-
Private general-degree Multibrot.
Degree-independent full finite canonical measured diagram, conditional only
on an actual universal annular end system and its global core area estimate.
The checked elliptic-integral width, actual ideal-arc nonoverlap, capacity
and finite area selection generate the diagram; no assumed diagram theorem.
-/
module
public import GeneralMultibrot.CanonicalIncidence
public import GeneralMultibrot.CanonicalMeasuredFamily

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section

namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow
variable {ι : Type*} [Fintype ι] {Y : Set ℂ} {N : ι → Filter ℂ}
  {P : ι → ℂ → ℂ} {h : ι → ℝ}
open scoped Classical

/-- Incidence multiplicity: a returning strip counts twice at its end. -/
def incid {m : ℕ} (A : Fin m → Arc P h) (k : Fin m) (e : ι) : ℝ :=
  (if (A k).e = e then 1 else 0) + (if (A k).f = e then 1 else 0)

lemma incid_nonneg {m : ℕ} (A : Fin m → Arc P h) (k : Fin m) (e : ι) :
    0 ≤ incid A k e := by unfold incid; split_ifs <;> norm_num

lemma incid_sum {m : ℕ} (A : Fin m → Arc P h) (k : Fin m) :
    ∑ e, incid A k e = 2 := by
  classical
  norm_num [incid, Finset.sum_add_distrib]

/-- Every family of inequivalent canonical rectangles obeys the exact incidence-capacity
inequality, even if some untrimmed widths are ≤2. Such rectangles have zero weight. -/
theorem MeasuredCanonicalFamily.incidence {H : Sys Y N P h} {m : ℕ}
    {A : Fin m → Arc P h} (D : MeasuredCanonicalFamily H A)
    (hA : ∀ i j, i ≠ j → ¬ (A i).Rel H.pos (A j))
    (K : Finset (Fin m)) (e : ι) :
    ∑ k ∈ K, incid A k e * D.X k ≤ 1 / h e := by
  let s := K.filter fun k => 2 < (D.R k).W
  have hs : ∀ k ∈ s, 2 < (D.R k).W := fun k hk => (Finset.mem_filter.mp hk).2
  have hv := inc H A D.R hA s hs e
  unfold incid
  have heq : ∑ k ∈ K, ((if (A k).e = e then (1:ℝ) else 0) +
      (if (A k).f = e then 1 else 0)) * D.X k =
      ∑ k ∈ s, ((if (A k).e = e then (1:ℝ) else 0) +
      (if (A k).f = e then 1 else 0)) * ((D.R k).W - 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 2 < (D.R k).W)]
    have hz : ∑ k ∈ K.filter (fun k => ¬ 2 < (D.R k).W),
        ((if (A k).e = e then (1:ℝ) else 0) +
        (if (A k).f = e then 1 else 0)) * D.X k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hn := le_of_not_gt (Finset.mem_filter.mp hk).2
      rw [D.width_eq, max_eq_left (by linarith), mul_zero]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [D.width_eq, max_eq_right (by linarith [hs k hk])]
  rw [heq]
  exact hv

lemma sum_oriented_ell {H : Sys Y N P h} {m : ℕ} (A : Fin m → Arc P h) (e : ι) :
    (∑ u with (ori H.pos A u).e = e, (A u.1).ell) =
      ∑ k, incid A k e * (A k).ell := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  simp only [ori, Bool.false_eq_true, ite_false, ite_true, Arc.rev, incid]
  split_ifs <;> ring

/-- Concrete finiteness statement for all physical end filters. We keep only the first
3*p arcs selected by the actual core-area argument. The deficit is at most 53*p,
including short discarded arcs and the two width-one buffers. All remaining sources
and targets refer to actual ends, not abstract quotient labels. -/
theorem finite_measured_diagram (H : Sys Y N P h) (hY : IsOpen Y)
    {p : ℕ} (hp : 2 ≤ p) (hB : ∫⁻ z in core Y P h,
      ENNReal.ofReal (GeneralMultibrot.CanonicalHyperbolic.lam Y z ^ 2) ≤
      ENNReal.ofReal (2 * π * (p - 1))) :
    ∃ (m : ℕ) (A : Fin m → Arc P h) (D : MeasuredCanonicalFamily H A)
      (K : Finset (Fin m)),
      K.card ≤ 3*p ∧
      (∀ a b, a ≠ b → ¬ (A a).Rel H.pos (A b)) ∧
      (∀ b : Arc P h, 2 < b.wid → ∃ i, b.Rel H.pos (A i)) ∧
      (∀ e, ∑ k ∈ K, incid A k e * D.X k ≤ 1/h e) ∧
      ∑ e, (1/h e - ∑ k ∈ K, incid A k e * D.X k) ≤ 53 * p := by
  classical
  obtain ⟨m,A,E,hA,hcomplete,hE,hcover,hcost⟩ := select H hY hp hB
  obtain ⟨D⟩ := exists_measured_canonical_family H A hA
  let K : Finset (Fin m) := Finset.univ.filter fun k => k.val < 3*p
  have hcard : K.card ≤ 3*p := by
    let f : K → Fin (3*p) := fun k => ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩
    have hi : Injective f := by
      intro x y e
      have e' : x.val.val = y.val.val := congrArg (fun k : Fin (3*p) => k.val) e
      exact Subtype.ext (Fin.ext e')
    have := Fintype.card_le_of_injective f hi
    simpa using this
  have hfull (b : Arc P h) (hb : 2 < b.wid) : ∃ i, b.Rel H.pos (A i) := by
    obtain ⟨R⟩ := exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap b
    have hg : b.Good := R.good (H.pos _) (by rw [← R.wid]; exact hb.le)
    exact hcomplete b hg
  refine ⟨m,A,D,K,hcard,hA,hfull,D.incidence hA K,?_⟩
  have hbound (e : ι) : 1/h e ≤ E e + ∑ k, incid A k e * (A k).ell := by
    rw [← sum_oriented_ell (H:=H)]
    exact hcover e
  let cost : Fin m → ℝ := fun k => (A k).ell - if k ∈ K then D.X k else 0
  have hdef (e : ι) : 1/h e - ∑ k ∈ K, incid A k e * D.X k ≤
      E e + ∑ k, incid A k e * cost k := by
    have hq : ∑ k ∈ K, incid A k e * D.X k =
        ∑ k, incid A k e * (if k ∈ K then D.X k else 0) := by
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter]; simp
    rw [hq]
    simp only [cost, mul_sub, Finset.sum_sub_distrib]
    linarith [hbound e]
  have htail : ∑ k, 2 * cost k ≤ 4*m + 2 * ∑ k ∈ Finset.univ.filter
      (fun k : Fin m => 3*p ≤ k.val), (A k).ell := by
    have hs (k : Fin m) : 2*cost k ≤ 4 + if 3*p ≤ k.val then 2*(A k).ell else 0 := by
      have hell := (D.R k).ell_le (H.pos _)
      by_cases hk : k ∈ K
      · have hk' : k.val < 3*p := (Finset.mem_filter.mp hk).2
        have hx : (D.R k).W - 2 ≤ D.X k := by rw [D.width_eq]; exact le_max_right _ _
        simp only [cost, if_pos hk, if_neg (not_le.mpr hk')]
        linarith
      · have hk' : 3*p ≤ k.val := by
          simpa [K, not_lt] using hk
        simp only [cost, if_neg hk, if_pos hk']
        linarith
    have HH := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hs k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_filter] at HH
    simp only [nsmul_eq_mul] at HH
    rw [Finset.mul_sum]
    linarith
  have ht := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hdef e
  rw [Finset.sum_add_distrib, Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun e k => incid A k e * cost k)] at ht
  have hsum : ∑ k, ∑ e, incid A k e * cost k = ∑ k, 2*cost k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, incid_sum]
  rw [hsum] at ht
  exact ht.trans (by linarith [htail,hcost])

end GeneralMultibrot.CanonicalIdeal
