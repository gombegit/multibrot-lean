/- Actual degree-d physical inverse-disc packing for the lifted
punctured basin. Adapted from Kurik Transport122 §3, pinned
1927e00d (Apache-2.0). The marked inverse family, buffered injection
and true phase nonreturn conditions are explicit inputs. -/
module
public import GeneralMultibrot.UnboundedTransport122Packing
public import GeneralMultibrot.UnboundedTransport122Defect
public import GeneralMultibrot.UnboundedTransport122Inverse
public import GeneralMultibrot.Base
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedTransport122Packing
open GeneralMultibrot.UnboundedTransport122Defect
open GeneralMultibrot.UnboundedTransport122Inverse
namespace GeneralMultibrot.UnboundedTransport122Basin
set_option maxHeartbeats 2200000

structure BasinLift (d k nm : ℕ) (c : ℂ) (ϖ : ℂ → ℂ) (Φ U : ℂ → ℂ) : Prop where
  inj : InjOn Φ (ball 0 1)
  diff : DifferentiableOn ℂ U Lh
  maps : MapsTo U Lh (ball 0 1)
  eq : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)
  /-- the first return to `D` is after `n = k n₋` steps -/
  dyn : ∀ b ∈ ball (0 : ℂ) 1, ∀ b' ∈ ball (0 : ℂ) 1, ∀ t, 0 < t → t < k → (criticalIter d c)^[t * nm] (Φ b) ≠ Φ b'

/-- **[Jas26b, (12.3)]**, in the coordinate `s = log b` of the punctured basin: `|U'(s)|² |Re s|² ≤ C (1 - |U(s)|) / k`. In terms of densities this is
`ϱ_X ≤ C (k (1 - |U|))^{-1/2} ϱ_{D_i}`, and `k (1 - |U|) ≥ a / 2` on `𝔻_{a/2}`. -/
theorem eq_12_3 {d k nm : ℕ} {c : ℂ} {ϖ : ℂ→ℂ} {ε : ℝ}
    {J:Fin k→ℂ→ℂ} {FullI:ℂ→ℂ} {C:Fin k→ℂ→ℂ}
    (hε:0<ε) (hε':ε≤1/32)
    (hJd:∀ j,DifferentiableOn ℂ (J j) (ball 0 (1-ε)))
    (hJm:∀ j,MapsTo (J j) (ball 0 (1-ε)) (ball 0 1))
    (hJ0:∀ j,J j 0=0)
    (hJe:∀ j,∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[j.val*nm] (ϖ (J j u))=ϖ u)
    (hCd:∀ j,DifferentiableOn ℂ (C j) (ball 0 (1-ε)))
    (hCm:∀ j,MapsTo (C j) (ball 0 (1-ε)) (ball 0 1))
    (hId:DifferentiableOn ℂ FullI (ball 0 (1-ε)))
    (hIm:MapsTo FullI (ball 0 (1-ε)) (ball 0 1))
    (hInear:∀v∈ball (0:ℂ) (1-ε),‖FullI v-v‖≤ε)
    (hComp:∀j,∀v∈ball (0:ℂ) (1-8*ε),C j (J j v)=FullI v)
    (hinj : InjOn ϖ (ball 0 (1 - ε))) {Φ U : ℂ → ℂ} (B : BasinLift d k nm c ϖ Φ U)
    {s : ℂ} (hs : s ∈ Lh) (hs1 : -1 ≤ s.re) (hx : 64 * ε ≤ 1 - ‖U s‖) :
    k * (‖deriv U s‖ * (-s.re)) ^ 2 ≤ 200000 * (1 - ‖U s‖) := by
  have hs0 : s.re < 0 := hs
  set σ : ℝ := -s.re with hσ
  have hσ0 : 0 < σ := by linarith
  set x : ℝ := 1 - ‖U s‖ with hxd
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by rw [hxd]; linarith [norm_nonneg (U s)]
  -- the lift on a disk about `s`
  set h : ℂ → ℂ := fun z => U (s + (σ : ℂ) * z) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := B.diff.comp (by fun_prop) fun z hz => add_mem_Lh hs hz
  have hhm : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => B.maps (add_mem_Lh hs hz)
  have hh0 : h 0 = U s := by simp [hh]
  have hcm : ∀ z : ℂ, ‖z‖ ≤ 1 / 3 → 16 * ε ≤ 1 - ‖h z‖ ∧ 2 / 5 * x ≤ 1 - ‖h z‖ := fun z hz => by
    have h1 := (defect_cmp hhd hhm hz).2
    rw [hh0] at h1
    constructor <;> linarith
  have hhb : ∀ z : ℂ, ‖z‖ ≤ 1 / 3 → h z ∈ ball (0 : ℂ) (1 - ε) := fun z hz => mem_ball_zero_iff.2 (by linarith [(hcm z hz).1])
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, ‖z / 3‖ ≤ 1 / 3 := fun z hz => by
    rw [norm_div]; have := mem_ball_zero_iff.1 hz; norm_num; linarith
  have h9 : ∀ z ∈ ball (0 : ℂ) 1, z / 3 ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 (by linarith [h3 z hz])
  -- the images
  set G : Fin k → ℂ → ℂ := fun j z => J j (h (z / 3)) with hG
  have hGd : ∀ j, DifferentiableOn ℂ (G j) (ball 0 1) := fun j =>
    (hJd j).comp (hhd.comp (by fun_prop) h9) fun z hz => hhb _ (h3 z hz)
  have hGm : ∀ j, MapsTo (G j) (ball 0 1) (ball 0 1) := fun j z hz => (hJm j) (hhb _ (h3 z hz))
  have hlow := fun (j : Fin k) (z : ℂ) (hz : ‖z‖ ≤ 1 / 3) => inverse_derivative_lower hε hε' (hJd j) (hJm j) (hJ0 j) (hCd j) (hCm j) hId hIm hInear (hComp j) (hcm z hz).1
  have key := packing (R := 1 - 1 / 3 * x) (K := 5 / 2) (d := ‖deriv U s‖ * σ / (72 * x)) (m := k) (g := fun j z => G j (z / 3))
    (by linarith) (by norm_num) (by positivity) (fun j => (hGd j).comp (by fun_prop) h9) ?_ ?_ ?_ ?_ ?_
  · have e1 : (k : ℝ) * ((‖deriv U s‖ * σ / (72 * x)) ^ 2 / (5 / 2) ^ 2) = k * (‖deriv U s‖ * σ) ^ 2 / (32400 * x ^ 2) := by field_simp; norm_num; ring
    have e2 : 2 / (1 - (1 - 1 / 3 * x)) = 6 / x := by
      rw [div_eq_div_iff (by linarith) hx0.ne']; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)] at key
    have e3 : k * (‖deriv U s‖ * σ) ^ 2 ≤ 6 * (32400 * x) := by
      refine le_of_mul_le_mul_right ?_ hx0
      calc _ ≤ _ := key
        _ = _ := by ring
    linarith
  · -- univalent
    intro j z hz w hw hzw
    have hz3 := h3 _ (h9 z hz); have hw3 := h3 _ (h9 w hw)
    have h1 : h (z / 3 / 3) = h (w / 3 / 3) := by
      have h2 := congrArg (fun u => (criticalIter d c)^[j * nm] (ϖ u)) hzw
      simp only [hG] at h2
      rw [(hJe j) _ (hhb _ hz3), (hJe j) _ (hhb _ hw3)] at h2
      exact hinj (hhb _ hz3) (hhb _ hw3) h2
    have m1 := add_mem_Lh hs (h9 _ (h9 z hz)); have m2 := add_mem_Lh hs (h9 _ (h9 w hw))
    have h2 := congrArg (ϖ) h1
    simp only [hh] at h2
    rw [B.eq _ m1, B.eq _ m2] at h2
    have h4 := B.inj (exp_mem m1) (exp_mem m2) h2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
    have h5 : (σ : ℂ) * ((z - w) / 9) = n * (2 * π * Complex.I) := by linear_combination hn
    have h6 : ‖z - w‖ < 2 := by
      have := norm_sub_le z w; have := mem_ball_zero_iff.1 hz; have := mem_ball_zero_iff.1 hw; linarith
    have h7 := congrArg norm h5
    rw [norm_mul, norm_real, Real.norm_of_nonneg hσ0.le, norm_div, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_intCast] at h7
    norm_num at h7
    have h8 : |(n : ℝ)| < 1 := by
      have : σ ≤ 1 := by linarith
      have h10 : σ * (‖z - w‖ / 9) ≤ 2 / 9 := by
        calc σ * (‖z - w‖ / 9) ≤ 1 * (2 / 9) := by gcongr
          _ = _ := by ring
      by_contra! hc
      nlinarith [Real.pi_gt_three]
    have h9' : n = 0 := by
      rw [← Int.cast_abs] at h8
      have : |n| < 1 := by exact_mod_cast h8
      exact Int.abs_lt_one_iff.1 this
    rw [h9', Int.cast_zero, zero_mul] at h5
    have h10 := (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hσ0.ne')
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h10).resolve_right (by norm_num))
  · intro j z hz
    have h1 := (hlow j _ (h3 _ (h9 z hz))).2.2
    have h2 := (hcm _ (h3 _ (h9 z hz))).2
    rw [mem_ball_zero_iff]; change ‖J j (h (z / 3 / 3))‖ < _; linarith
  · -- disjoint
    have hd : ∀ j j' : Fin k, j < j' → ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, G j (z / 3) ≠ G j' (w / 3) := by
      intro j j' hjj z hz w hw e
      have hz3 := h3 _ (h9 z hz); have hw3 := h3 _ (h9 w hw)
      have m1 := add_mem_Lh hs (h9 _ (h9 z hz)); have m2 := add_mem_Lh hs (h9 _ (h9 w hw))
      have e1 := (hJe j) _ (hhb _ hz3)
      have e2 := (hJe j') _ (hhb _ hw3)
      rw [show ϖ (h (z / 3 / 3)) = Φ (exp _) from B.eq _ m1] at e1
      rw [show ϖ (h (w / 3 / 3)) = Φ (exp _) from B.eq _ m2] at e2
      have hlt : (j : ℕ) < j' := hjj
      refine B.dyn _ (exp_mem m1) _ (exp_mem m2) (j' - j) (by omega) (by omega) ?_
      rw [← e1, ← Function.iterate_add_apply, ← add_mul, Nat.sub_add_cancel hlt.le, ← e2]
      exact congrArg (fun u => (criticalIter d c)^[j' * nm] (ϖ u)) e
    intro j j' hjj
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rcases lt_or_gt_of_ne hjj with h1 | h1
    · exact hd j j' h1 z hz w hw e.symm
    · exact hd j' j h1 w hw z hz e
  · intro j z hz
    have := (defect_cmp (hGd j) (hGm j) (h3 z hz)).1
    simpa using this
  · -- the derivative at `0`
    intro j
    have hl := (hlow j 0 (by simp)).1
    rw [hh0] at hl
    have hUs : U s ∈ ball (0 : ℂ) (1 - ε) := by have := hhb 0 (by simp); rwa [hh0] at this
    have d1 : HasDerivAt (fun z : ℂ => s + (σ : ℂ) * (z / 3 / 3)) ((σ : ℂ) * (1 / 3 / 3)) 0 :=
      ((((hasDerivAt_id' (0 : ℂ)).div_const 3).div_const 3).const_mul (σ : ℂ)).const_add s
    have e0 : s + (σ : ℂ) * ((0 : ℂ) / 3 / 3) = s := by simp
    have d2 : HasDerivAt U (deriv U s) (s + (σ : ℂ) * ((0 : ℂ) / 3 / 3)) := by
      rw [e0]; exact (B.diff.differentiableAt (isOpen_Lh.mem_nhds hs)).hasDerivAt
    have d3 : HasDerivAt (J j) (deriv (J j) (U s)) (U (s + (σ : ℂ) * ((0 : ℂ) / 3 / 3))) := by
      rw [e0]; exact ((hJd j).differentiableAt (isOpen_ball.mem_nhds hUs)).hasDerivAt
    have d4 : HasDerivAt (fun z : ℂ => G j (z / 3)) (deriv (J j) (U s) * (deriv U s * ((σ : ℂ) * (1 / 3 / 3)))) 0 :=
      HasDerivAt.comp (h₂ := J j) (0 : ℂ) d3 (HasDerivAt.comp (h₂ := U) (0 : ℂ) d2 d1)
    rw [d4.deriv, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hσ0.le]
    have e4 : G j (0 / 3) = J j (U s) := by simp only [hG, zero_div]; rw [hh0]
    have e5 : ‖(1 / 3 / 3 : ℂ)‖ = 1 / 9 := by norm_num
    rw [e4, e5]
    calc ‖deriv U s‖ * σ / (72 * x) * (1 - ‖J j (U s)‖) ≤ ‖deriv U s‖ * σ / (72 * x) * (8 * x * ‖deriv (J j) (U s)‖) := by gcongr
      _ = _ := by field_simp; ring

end GeneralMultibrot.UnboundedTransport122Basin
