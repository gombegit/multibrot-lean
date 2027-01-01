/-
Private GeneralMultibrot research development.
Degree-neutral area summation adapted from Kaarel Kurik
MLC/CenterAreaSum.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296
(Apache-2.0), with arbitrary positive separated half-plane subsegments
instead of the quadratic dyadic interval.
-/
module
public import GeneralMultibrot.UnboundedCenterAreaPiece

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal

namespace GeneralMultibrot.UnboundedCenterAreaSum
open UnboundedFiniteOrbitArea UnboundedCenterAreaPiece
set_option maxHeartbeats 2000000
local instance : DynamicsDegree := ⟨2,by decide⟩

noncomputable def ii (s : ℝ) : ℍ := UpperHalfPlane.ofComplex (Complex.I*s)
lemma coe_ii {s : ℝ} (hs : 0<s) : (ii s:ℂ)=Complex.I*s := by
  unfold ii
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=Complex.I*s) (by simpa using hs)]
lemma ii_im {s : ℝ} (hs : 0<s) : (ii s).im=s := by
  rw [←UpperHalfPlane.coe_im,coe_ii hs];simp
lemma dist_ii {s t : ℝ} (hs : 0<s) (ht : 0<t) : dist (ii s) (ii t)=|Real.log (s/t)| := by
  rw [UpperHalfPlane.dist_of_re_eq,ii_im hs,ii_im ht,Real.dist_eq,Real.log_div hs.ne' ht.ne']
  rw [←UpperHalfPlane.coe_re,←UpperHalfPlane.coe_re,coe_ii hs,coe_ii ht];simp

/-- Small disks at heights ≤1/8 have unambiguous exponential coordinate. -/
lemma re_lt {m : ℝ} (hm : 0<m) (hmle : m≤1/8) {z : ℍ} (hz : dist z (ii m)<1) : |z.re|<1/2 := by
  have h1 := UpperHalfPlane.dist_coe_le z (ii m)
  have h2 : Real.exp (dist z (ii m)) ≤ 2.7182818286 := (Real.exp_le_exp.2 hz.le).trans Real.exp_one_lt_d9.le
  rw [ii_im hm, dist_eq_norm] at h1
  have h3 := (abs_re_le_norm ((z : ℂ) - ii m)).trans h1
  rw [sub_re, coe_ii hm] at h3
  simp only [UpperHalfPlane.coe_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, sub_zero, mul_zero] at h3
  have h4 : m * (Real.exp (dist z (ii m)) - 1) ≤ 1 / 8 * 1.7182818286 :=
    mul_le_mul hmle (by linarith) (by have := Real.one_le_exp (dist_nonneg (x := z) (y := ii m)); linarith) (by norm_num)
  have h5 : m * (Real.exp (dist z (ii m)) - 1) ≤ 1 / 4 := h4.trans (by norm_num)
  refine lt_of_le_of_lt (le_trans ?_ h5) (by norm_num)
  convert h3 using 2

/-- **(6.7)** -/
theorem area_sum_pieces {a b m : ℕ→ℝ}
    (hm : ∀ j,0<m j) (hmle : ∀ j,m j≤1/8)
    (hd₀ : ∀ j,dist (ii (a j)) (ii (m j))≤Real.log 2/2)
    (hd₁ : ∀ j,dist (ii (b j)) (ii (m j))≤Real.log 2/2)
    (hsep : ∀ i j,i+2≤j→1/2≤dist (ii (m i)) (ii (m j))) :
    ∀ (S : Finset ℂ) (n : ℕ), S.card = n → 2 ≤ n → ∀ p : ℍ → ℂ, Cov ((S : Set ℂ)ᶜ) p →
    ∀ (B : ℕ → ℂ → ℂ) (M : ℕ → ℍ → ℍ), (∀ i, Hol (up (M i))) → (∀ i, ∀ z : ℍ, p (M i z) = B i (ee z)) →
    (∀ i, InjOn (B i) (ball 0 1)) → (∀ i < n, ∀ i' < n, i ≠ i' → Disjoint (B i '' ball 0 1) (B i' '' ball 0 1)) →
    ∀ J : ℕ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range J, dist (M i (ii (a j))) (M i (ii (b j))) ^ 2 ≤ (16*π*pieceConstant) * n := by
  intro S n hS hn p hp B M hM hpM hB hdis J
  have hpC := pieceConstant_pos
  have hGB := GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet
  -- the covering is injective on the pieces
  have hinj : ∀ i < n, ∀ i' < n, ∀ j j' : ℕ, ∀ z z' : ℍ, dist z (ii (m j)) < 1 → dist z' (ii (m j')) < 1 → p (M i z) = p (M i' z') →
      i = i' ∧ z = z' := by
    intro i hi i' hi' j j' z z' hz hz' h
    rw [hpM, hpM] at h
    have h1 : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hdis i hi i' hi' hne) ⟨_, ee_mem z, rfl⟩ ⟨_, ee_mem z', h.symm⟩
    subst h1
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := ee_eq_iff.1 (hB i (ee_mem z) (ee_mem z') h)
    have h2 := abs_lt.1 (re_lt (hm j) (hmle j) hz); have h3 := abs_lt.1 (re_lt (hm j') (hmle j') hz')
    have h4 := congrArg Complex.re hk
    simp only [UpperHalfPlane.coe_re, add_re, intCast_re] at h4
    have h5 : (k : ℝ) < 1 := by linarith [h2.1, h2.2, h3.1, h3.2]
    have h6 : (-1 : ℝ) < k := by linarith [h2.1, h2.2, h3.1, h3.2]
    have h7 : k = 0 := by
      have a : k < 1 := by exact_mod_cast h5
      have b : -1 < k := by exact_mod_cast h6
      omega
    rw [h7] at hk; exact UpperHalfPlane.ext (by simpa using hk)
  have hlt : ∀ ζ z : ℍ, z ∈ ball ζ (1 / 4) → dist z ζ < 1 := fun ζ z hz => (mem_ball.1 hz).trans (by norm_num)
  set A : ℕ × ℕ → Set ℍ := fun q => M q.1 '' ball (ii (m q.2)) (1 / 4) with hA
  have hAm : ∀ q : ℕ × ℕ, q.1 < n → MeasurableSet (A q) := fun q hq =>
    measurableSet_ball.image_of_continuousOn_injOn (hM q.1).upc.continuousOn fun z hz z' hz' h =>
      (hinj q.1 hq q.1 hq q.2 q.2 z z' (hlt _ _ hz) (hlt _ _ hz') (by rw [h])).2
  -- one parity
  have hpar : ∀ b : ℕ, ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b), volume (A q) ≤
      ENNReal.ofReal (2 * π * (n - 1)) := fun b => by
    have hmemq : ∀ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b), q.1 < n ∧ q.2 % 2 = b := fun q hq => by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; exact ⟨hq.1.1, hq.2⟩
    have huniq : ∀ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b),
        ∀ q' ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = b), ∀ x ∈ A q, ∀ x' ∈ A q', p x = p x' → q = q' ∧ x = x' := by
      rintro ⟨i, j⟩ hq ⟨i', j'⟩ hq' _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
      obtain ⟨h1, h2⟩ := hmemq _ hq
      obtain ⟨h3, h4⟩ := hmemq _ hq'
      obtain ⟨rfl, rfl⟩ := hinj i h1 i' h3 j j' z z' (hlt _ _ hz) (hlt _ _ hz') h
      refine ⟨?_, rfl⟩
      have : j = j' := by
        by_contra hne
        simp only at h2 h4
        rcases Nat.lt_or_gt_of_ne hne with h5 | h5
        · exact not_lt_of_ge (hsep j j' (by omega)) (by linarith [dist_triangle_left (ii (m j)) (ii (m j')) z,mem_ball.1 hz,mem_ball.1 hz'])
        · exact not_lt_of_ge (hsep j' j (by omega)) (by linarith [dist_triangle_left (ii (m j')) (ii (m j)) z,mem_ball.1 hz',mem_ball.1 hz])
      rw [this]
    rw [← measure_biUnion_finset (fun q hq q' hq' hne => Set.disjoint_left.2 fun x hx hx' => hne (huniq q hq q' hq' x hx x hx' rfl).1)
      fun q hq => hAm q (hmemq q hq).1]
    refine le_trans (hGB S (by omega) p hp _ (Finset.measurableSet_biUnion _ fun q hq => hAm q (hmemq q hq).1) fun x hx x' hx' h => ?_) (by rw [hS])
    simp only [mem_iUnion] at hx hx'
    obtain ⟨q, hq, hx⟩ := hx
    obtain ⟨q', hq', hx'⟩ := hx'
    exact (huniq q hq q' hq' x hx x' hx' h).2
  -- each term
  have hterm : ∀ q : ℕ × ℕ, q.1 < n → ENNReal.ofReal (dist (M q.1 (ii (a q.2))) (M q.1 (ii (b q.2))) ^ 2 / (4 * pieceConstant)) ≤ volume (A q) := by
    rintro ⟨i, j⟩ hi
    have hi1 : InjOn (M i) (ball (ii (m j)) 1) := fun z hz z' hz' h => (hinj i hi i hi j j z z' hz hz' (by rw [h])).2
    have h1 := piece (hM i) hi1 (hd₀ j)
    have h2 := piece (hM i) hi1 (hd₁ j)
    set d₁ := dist (M i (ii (a j))) (M i (ii (m j)))
    set d₂ := dist (M i (ii (b j))) (M i (ii (m j)))
    have h3 : dist (M i (ii (a j))) (M i (ii (b j))) ≤ d₁ + d₂ := dist_triangle_right _ _ _
    have hd1 : 0 ≤ d₁ := dist_nonneg
    have hd2 : 0 ≤ d₂ := dist_nonneg
    have h4 : dist (M i (ii (a j))) (M i (ii (b j))) ^ 2 / (4 * pieceConstant) ≤ max (d₁ ^ 2 / pieceConstant) (d₂ ^ 2 / pieceConstant) := by
      have h5 := pow_le_pow_left₀ dist_nonneg h3 2
      rcases le_total d₁ d₂ with h | h
      · refine le_max_of_le_right ?_
        have hh : dist (M i (ii (a j))) (M i (ii (b j)))^2≤4*d₂^2 := by nlinarith
        refine (div_le_div_of_nonneg_right hh (by positivity : 0≤4*pieceConstant)).trans_eq ?_
        field_simp [hpC.ne']
      · refine le_max_of_le_left ?_
        have hh : dist (M i (ii (a j))) (M i (ii (b j)))^2≤4*d₁^2 := by nlinarith
        refine (div_le_div_of_nonneg_right hh (by positivity : 0≤4*pieceConstant)).trans_eq ?_
        field_simp [hpC.ne']
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_max]; exact max_le h1 h2
  have htot : ∑ q ∈ Finset.range n ×ˢ Finset.range J, volume (A q) ≤ ENNReal.ofReal (4 * π * n) := by
    have h1 : ∑ q ∈ Finset.range n ×ˢ Finset.range J, volume (A q) =
        ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = 0), volume (A q) +
          ∑ q ∈ (Finset.range n ×ˢ Finset.range J).filter (fun q => q.2 % 2 = 1), volume (A q) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : ℕ × ℕ => q.2 % 2 = 0)]
      congr 2; ext q; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [h1]
    refine (add_le_add (hpar 0) (hpar 1)).trans ?_
    have hn1 : (0 : ℝ) ≤ n - 1 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                     linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  rw [← Finset.sum_product' (f := fun i j => dist (M i (ii (a j))) (M i (ii (b j))) ^ 2)]
  have h1 : ENNReal.ofReal (∑ q ∈ Finset.range n ×ˢ Finset.range J, dist (M q.1 (ii (a q.2))) (M q.1 (ii (b q.2))) ^ 2 / (4 * pieceConstant)) ≤
      ENNReal.ofReal (4 * π * n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity]
    refine (Finset.sum_le_sum fun q hq => hterm q ?_).trans htot
    rw [Finset.mem_product, Finset.mem_range] at hq; exact hq.1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.sum_div, div_le_iff₀ (by positivity)] at h1
  linarith


end GeneralMultibrot.UnboundedCenterAreaSum
