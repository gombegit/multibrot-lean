/-
The actual holomorphic inverse through a marked normalized cycle
point, with all partial derivative bounds. Adapted from Kurik
MLC/NoTwins.lean at 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0; all degree-specific branch facts replaced by actual f^j.
-/
module
public import GeneralMultibrot.OffOneBranchGeometry

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
def P51 {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (ρ C : ℝ) : Prop := ∀ (i : ZMod p) (l : ℕ), 1 ≤ l → l ≤ p →
    (InjOn (f c)^[l] (ball (B.b i) (ρ * B.sp i)) ∧
      MapsTo (f c)^[l] (ball (B.b i) (ρ * B.sp i)) (ball (B.b (i + l)) (B.sp (i + l) / 3)) ∧
      ∀ z ∈ ball (B.b i) (ρ * B.sp i), C⁻¹ ≤ B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ∧
        B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ≤ C) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      (∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), (f c)^[l] (G z) = z) ∧ G (B.b (i + l)) = B.b i ∧
      InjOn G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      MapsTo G (ball (B.b (i + l)) (ρ * B.sp (i + l))) (ball (B.b i) (B.sp i / 3)) ∧
      ∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), C⁻¹ ≤ B.sp (i + l) / B.sp i * ‖deriv G z‖ ∧
        B.sp (i + l) / B.sp i * ‖deriv G z‖ ≤ C

/-- The branch of the inverse of the rescaled return that fixes `0`, with the bounds of Proposition 5.1. -/
lemma initial_branch {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (hp : 2 ≤ p) {ρ C h : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C)
    (hh : 0 < h) (h51 : P51 B ρ C) (k : ZMod p) (h44 : ∀ j, 1 ≤ j → j ≤ p → h * B.sp k ≤ ‖crit c j - B.b k‖)
    {α : ℂ} (hα : ‖α‖ = B.sp k) :
    ∃ I, BD B k α (B.b k) C 0 (min ρ (min h 1)) I ∧ I 0 = 0 := by
  set ρ' := min ρ (min h 1)
  have hρ' : 0 < ρ' := by positivity
  have hs := B.sp_pos hp
  have hα0 : α ≠ 0 := norm_pos_iff.1 (by rw [hα]; exact hs k)
  have hP := NeZero.one_le (n := p)
  have hρρ : ρ' ≤ ρ := min_le_left _ _
  have hΨ : ∀ z ∈ ball (0 : ℂ) ρ', α * z + B.b k ∈ ball (B.b k) (ρ' * B.sp k) := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, hα, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) (hs k)
  have hΨρ : ∀ z ∈ ball (0 : ℂ) ρ', α * z + B.b k ∈ ball (B.b k) (ρ * B.sp k) := fun z hz =>
    ball_subset_ball (mul_le_mul_of_nonneg_right hρρ (hs k).le) (hΨ z hz)
  have hVρ : ball (B.b k) (ρ' * B.sp k) ⊆ ball (B.b k) (ρ * B.sp k) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hρρ (hs k).le)
  -- the partial branches of Proposition 5.1
  have hG : ∀ j, 1 ≤ j → j ≤ p → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (B.b k) (ρ * B.sp k)) ∧
      (∀ z ∈ ball (B.b k) (ρ * B.sp k), (f c)^[j] (G z) = z) ∧ G (B.b k) = B.b (k - j) ∧
      MapsTo G (ball (B.b k) (ρ * B.sp k)) (ball (B.b (k - j)) (B.sp (k - j) / 3)) ∧
      ∀ z ∈ ball (B.b k) (ρ * B.sp k), C⁻¹ ≤ B.sp k / B.sp (k - j) * ‖deriv G z‖ ∧
        B.sp k / B.sp (k - j) * ‖deriv G z‖ ≤ C := fun j h1 h2 => by
    obtain ⟨-, G, g1, g2, g3, -, g5, g6⟩ := h51 (k - j) j h1 h2
    rw [sub_add_cancel] at g1 g2 g3 g5 g6
    exact ⟨G, g1, g2, g3, g5, g6⟩
  obtain ⟨G, g1, g2, g3, g5, g6⟩ := hG p hP le_rfl
  have hkp : k - ((p : ℕ) : ZMod p) = k := by simp
  rw [hkp] at g3 g5 g6
  set I : ℂ → ℂ := fun z => (G (α * z + B.b k) - B.b k) / α
  have hIG : ∀ z, α * I z + B.b k = G (α * z + B.b k) := fun z => by simp only [I]; field_simp [hα0]; ring
  have hb0 : B.b k ∈ ball (B.b k) (ρ' * B.sp k) := mem_ball_self (by have := hs k; positivity)
  -- identification of the partial branches
  have hid : ∀ j, 1 ≤ j → j ≤ p → ∀ Gj : ℂ → ℂ, DifferentiableOn ℂ Gj (ball (B.b k) (ρ * B.sp k)) →
      (∀ z ∈ ball (B.b k) (ρ * B.sp k), (f c)^[j] (Gj z) = z) → Gj (B.b k) = B.b (k - j) →
      ∀ z ∈ ball (B.b k) (ρ' * B.sp k), (f c)^[p - j] (G z) = Gj z := fun j h1 h2 Gj d r e z hz => by
    let U := ball (B.b k) (ρ' * B.sp k)
    let F := fun w=> (f c)^[p-j] (G w)
    have hFd : DifferentiableOn ℂ F U := (differentiable_f c).iterate _ |>.comp_differentiableOn (g1.mono hVρ)
    have hGd : DifferentiableOn ℂ Gj U := d.mono hVρ
    have hFr : ∀ w∈U,(f c)^[j] (F w)=w := fun w hw=> by
      dsimp only [F]
      rw [←iterate_add_apply,Nat.add_sub_cancel' h2,g2 w (hVρ hw)]
    have hGj : ∀ w∈U,(f c)^[j] (Gj w)=w := fun w hw=>r w (hVρ hw)
    have hFe : F (B.b k)=Gj (B.b k) := by
      dsimp only [F]
      rw [g3,e,B.iterate_b,Nat.cast_sub h2]
      congr 1
      simp [sub_eq_add_neg]
    have hstrict : HasStrictDerivAt (f c)^[j] (deriv (f c)^[j] (Gj (B.b k))) (Gj (B.b k)) :=
      ((differentiable_f c).iterate j |>.analyticAt _).hasStrictDerivAt
    have h_ne : deriv (f c)^[j] (Gj (B.b k))≠0 := by
      intro hzero
      have h1 := hstrict.hasDerivAt.comp (B.b k) (hGd.differentiableAt (ball_mem_nhds _ (by have := hs k;positivity))).hasDerivAt
      have h2 := h1.unique ((hasDerivAt_id' (B.b k)).congr_of_eventuallyEq
        (by filter_upwards [ball_mem_nhds (B.b k) (by have := hs k;positivity : 0<ρ'*B.sp k)] with w hw; exact hGj w hw))
      rw [hzero,zero_mul] at h2
      exact zero_ne_one h2
    have hnear : F=ᶠ[𝓝 (B.b k)] Gj := near_unique hstrict h_ne
      (hFd.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0))
      (hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0)) hFe rfl
      (by filter_upwards [isOpen_ball.mem_nhds hb0] with w hw;rw [hFr w hw,hGj w hw])
    exact (hFd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hGd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hb0 hnear hz
  have hdα : ∀ (g : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ g (α * z + B.b k) →
      deriv (fun y => g (α * y + B.b k)) z = α * deriv g (α * z + B.b k) := fun g z hg => by
    have h1 : HasDerivAt (fun y => α * y + B.b k) (α * 1) z := ((hasDerivAt_id' z).const_mul α).add_const _
    have h2 : HasDerivAt (fun y => g (α * y + B.b k)) (deriv g (α * z + B.b k) * (α * 1)) z :=
      HasDerivAt.comp (h₂ := g) (h := fun y => α * y + B.b k) z hg.hasDerivAt h1
    rw [h2.deriv]; ring
  have hC0 : 0 < C := by linarith
  -- the bounds
  have hbd : ∀ z ∈ ball (0 : ℂ) ρ', ∀ j ≤ p, ‖(f c)^[p - j] (α * I z + B.b k) - B.b (k - j)‖ ≤ C * B.sp (k - j) ∧
      B.sp (k - j) ≤ C * ‖deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z‖ ∧
      ‖deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z‖ ≤ C * B.sp (k - j) := by
    intro z hz j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have e : ∀ y ∈ ball (0 : ℂ) ρ', (f c)^[p - 0] (α * I y + B.b k) = α * y + B.b k := fun y hy => by
        rw [Nat.sub_zero, hIG, g2 _ (hΨρ y hy)]
      have e' : deriv (fun y => (f c)^[p - 0] (α * I y + B.b k)) z = α := by
        have h1 : HasDerivAt (fun y => α * y + B.b k) (α * 1) z := ((hasDerivAt_id' z).const_mul α).add_const _
        rw [(h1.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hz] with y hy using e y hy)).deriv, mul_one]
      rw [e z hz, e', hα, Nat.cast_zero, sub_zero, add_sub_cancel_right, norm_mul, hα]
      have h1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := hs k
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · obtain ⟨Gj, k1, k2, k3, k5, k6⟩ := hG j hj1 hj
      have hidj := hid j hj1 hj Gj k1 k2 k3
      have e : ∀ y ∈ ball (0 : ℂ) ρ', (f c)^[p - j] (α * I y + B.b k) = Gj (α * y + B.b k) := fun y hy => by
        rw [hIG, hidj _ (hΨ y hy)]
      have e' : deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z = α * deriv Gj (α * z + B.b k) := by
        rw [← hdα Gj z (k1.differentiableAt (isOpen_ball.mem_nhds (hΨρ z hz)))]
        exact Filter.EventuallyEq.deriv_eq (by
          filter_upwards [isOpen_ball.mem_nhds hz] with y hy using e y hy)
      have h1 := mem_ball_iff_norm.1 (k5 (hΨρ z hz))
      obtain ⟨h2, h3⟩ := k6 _ (hΨρ z hz)
      have h4 := hs (k - j)
      rw [e z hz, e', norm_mul, hα]
      rw [div_mul_eq_mul_div, div_le_iff₀ h4] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ h4, inv_mul_le_iff₀ hC0] at h2
      exact ⟨by nlinarith, h2, h3⟩
  refine ⟨I, ⟨?_, fun z hz => ?_, fun z hz j hj => (hbd z hz j hj).1, fun z hz j hj => (hbd z hz j hj).2.1,
    fun z hz j hj => (hbd z hz j hj).2.2⟩, ?_⟩
  · exact ((g1.comp (by fun_prop) hΨρ).sub_const _).div_const _
  · rw [hIG, g2 _ (hΨρ z hz)]
  · simp only [I, mul_zero, zero_add]; rw [g3, sub_self, zero_div]



theorem actual_P51 {K : ℝ} (hK : 1≤K) :
    ∃ ρ C : ℝ,0<ρ ∧ 1≤C ∧
      ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),2≤p→B.mult≠0→‖B.mult‖≤2→
        RatioLe B K→P51 B ρ C := by
  obtain ⟨ρ,C,hρ,hC,hTr⟩ := actual_bounded_ratio_derivative_transport K hK
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro c p inst B hp hm hn hL i l hl hlp
  have h := hTr c p B hp hm hn hL i.val l hl hlp
  have hi : pt B i.val=B.b i := by simp [pt]
  have hj : pt B (i.val+l)=B.b (i+l) := by simp [pt,Nat.cast_add]
  have hsi : UnboundedA2.sp B i.val=B.sp i := (B.sp_val i).symm
  have hsj : UnboundedA2.sp B (i.val+l)=B.sp (i+l) := by
    simp only [UnboundedA2.sp,Cycle.sp,hj]
  rw [hi,hj,hsi,hsj] at h
  exact h


end GeneralMultibrot.UnboundedA2
