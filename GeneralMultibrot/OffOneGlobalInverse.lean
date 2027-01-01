/-
Actual continuation of normalized stationary inverse branches.
The topology and analytic identity arguments are adapted from
Kurik MLC/NoTwins.lean (commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0), replacing quadratic-specific branch/mass assertions by
the degree-d proofs.
-/
module
public import GeneralMultibrot.OffOneBlowLimit

@[expose] public section
noncomputable section
open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real
namespace GeneralMultibrot.UnboundedA2.OffOneBlow
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
lemma order_ne_top {Q : ℂ → ℂ} (hm : ∀ x, MeromorphicAt Q x) {E : Set ℂ} (hE : IsClosed E)
    (hd : DifferentiableOn ℂ Q Eᶜ) (h0 : ∃ x ∉ E, Q x ≠ 0) (x : ℂ) : meromorphicOrderAt Q x ≠ ⊤ := by
  obtain ⟨y, hy, hy0⟩ := h0
  have h1 : meromorphicOrderAt Q y ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm y)]
    exact ((hd.differentiableAt (hE.isOpen_compl.mem_nhds hy)).continuousAt.eventually_ne hy0).filter_mono
      nhdsWithin_le_nhds
  exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := univ) (fun z _ => hm z) isPreconnected_univ
    (mem_univ y) (mem_univ x) h1

/-- The identity theorem for `J^* Q = k Q` on a preconnected open set. -/
lemma pull_identity {Q J : ℂ → ℂ} (hm : ∀ x, MeromorphicAt Q x) {S : Set ℂ} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hJ : DifferentiableOn ℂ J S) (k : ℂ) {y : ℂ} (hy : y ∈ S) (h : ∀ᶠ w in 𝓝[≠] y, pull J Q w = k * Q w) :
    ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, pull J Q w = k * Q w := by
  have hmer : MeromorphicOn (fun w => pull J Q w - k * Q w) S := fun z hz => by
    have ha : AnalyticAt ℂ J z := hJ.analyticAt (hS.mem_nhds hz)
    have h1 : MeromorphicAt (Q ∘ J) z := (hm (J z)).comp_analyticAt ha
    exact (h1.mul (ha.deriv.meromorphicAt.pow 2)).sub ((MeromorphicAt.const k z).mul (hm z))
  intro z hz
  have h1 : meromorphicOrderAt (fun w => pull J Q w - k * Q w) y = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with w hw; rw [hw, sub_self]
  have h2 := hmer.meromorphicOrderAt_eq_top_of_isPreconnected hSc hy hz h1
  rw [meromorphicOrderAt_eq_top_iff] at h2
  filter_upwards [h2] with w hw
  exact sub_eq_zero.1 hw


variable (S : OffOneBlow)
structure Good (x : ℂ) (r : ℝ) (J : ℂ → ℂ) : Prop where
  pos : 0 < r
  sub : closedBall x r ⊆ S.Eᶜ
  ex : ∃ (C : ℝ) (I : ℕ → ℂ → ℂ), (∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n) C x r (I n)) ∧
    TendstoLocallyUniformlyOn I J S.𝒰 (ball x r)
  inv : ∀ z ∈ ball x r, ∀ᶠ w in 𝓝[≠] z, pull J S.q w = S.q w


variable {S}
lemma deriv_part_zero {c : ℂ} {p : ℕ} {α γ : ℂ} {I : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ I z) :
    deriv (fun y => (f c)^[p - p] (α * I y + γ)) z = α * deriv I z := by
  simp only [Nat.sub_self, Function.iterate_zero, id]
  exact ((h.hasDerivAt.const_mul α).add_const γ).deriv

/-- The bounds for the branch itself. `k - p = k` in `ZMod p`, and `|α| = s_k` in the application. -/
lemma _root_.GeneralMultibrot.UnboundedA2.BD.self {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p} {α γ : ℂ} {C : ℝ} {x : ℂ} {r : ℝ}
    {I : ℂ → ℂ} (h : BD B k α γ C x r I) (hγ : γ = B.b k) (hαk : ‖α‖ = B.sp k) (hα : α ≠ 0) {z : ℂ}
    (hz : z ∈ ball x r) : ‖I z‖ ≤ C ∧ 1 ≤ C * ‖deriv I z‖ := by
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have h1 := h.size z hz p le_rfl
  have h2 := h.lower z hz p le_rfl
  rw [deriv_part_zero (h.diff.differentiableAt (isOpen_ball.mem_nhds hz))] at h2
  simp only [Nat.sub_self, Function.iterate_zero, id, CharP.cast_eq_zero, sub_zero, hγ, add_sub_cancel_right,
    norm_mul, ← hαk] at h1 h2
  constructor
  · rw [mul_comm] at h1; exact le_of_mul_le_mul_right h1 hαn
  · refine le_of_mul_le_mul_left ?_ hαn
    rw [mul_one]; linarith

section
variable (hγ : ∀ n, S.γ n = (S.B n).b (S.k n)) (hαk : ∀ n, ‖S.α n‖ = (S.B n).sp (S.k n))
include hγ hαk

lemma Good.deriv_ne {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) {z : ℂ} (hz : z ∈ ball x r) : deriv J z ≠ 0 := by
  obtain ⟨C, I, h1, h2⟩ := h.ex
  have h3 : Tendsto (fun n => C * ‖deriv (I n) z‖) S.𝒰 (𝓝 (C * ‖deriv J z‖)) :=
    ((h2.deriv (h1.mono fun n hn => hn.diff) isOpen_ball).tendsto_at hz).norm.const_mul C
  have h4 : 1 ≤ C * ‖deriv J z‖ := ge_of_tendsto h3 (h1.mono fun n hn => (hn.self (hγ n) (hαk n) (S.hα n) hz).2)
  intro h0
  rw [h0, norm_zero, mul_zero] at h4; linarith

omit hγ hαk in
lemma Good.diff {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) : DifferentiableOn ℂ J (ball x r) := by
  obtain ⟨C, I, h1, h2⟩ := h.ex
  exact h2.differentiableOn (h1.mono fun n hn => hn.diff) isOpen_ball

/-- **Step 3**: continuation to an overlapping disk. -/
theorem Good.propagate {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) {x' : ℂ} {r' : ℝ} (hr' : 0 < r')
    (hE : closedBall x' (2 * r') ⊆ S.Eᶜ) {y : ℂ} (hy : y ∈ ball x r) (hy' : y ∈ ball x' r') :
    ∃ J', S.Good x' r' J' := by
  classical
  obtain ⟨C, I, h1, h2⟩ := h.ex
  have h3 : ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ I', BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r') * C) x' r' I' ∧
      ∀ᶠ z in 𝓝 y, I' z = I n z := by
    filter_upwards [h1, S.free x' (2 * r') hE] with n hn hf
    exact hn.propagate (S.two_le n) (S.hα n) hr' hy hy' fun z hz j h1 h2 => (hf z (ball_subset_closedBall hz)).2 j h1 h2
  set I' : ℕ → ℂ → ℂ := fun n => if h : ∃ I', BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r') * C) x' r' I' ∧
      ∀ᶠ z in 𝓝 y, I' z = I n z then h.choose else 0
  have h4 : ∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r') * C) x' r' (I' n) ∧
      ∀ᶠ z in 𝓝 y, I' n z = I n z := h3.mono fun n hn => by
    simp only [I']; rw [dite_eq_left hn]; exact hn.choose_spec
  obtain ⟨J', hJ', hJ'd, -⟩ := OffOneInverseLimitTools.montel isOpen_ball (h4.mono fun n hn =>
    ⟨hn.1.diff, fun z hz => (hn.1.self (hγ n) (hαk n) (S.hα n) hz).1⟩)
  refine ⟨J', hr', (closedBall_subset_closedBall (by linarith)).trans hE, ⟨_, I', h4.mono fun n hn => hn.1, hJ'⟩, ?_⟩
  -- the limits agree near `y`
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) y ⟨hy, hy'⟩
  have hagree : ∀ z ∈ ball y ρ, J' z = J z := fun z hz => by
    have e : ∀ᶠ n in (S.𝒰 : Filter ℕ), I' n z = I n z := by
      filter_upwards [h1, h4] with n hn hn'
      have a1 : AnalyticOnNhd ℂ (I' n) (ball y ρ) :=
        (hn'.1.diff.mono fun w hw => (hρs hw).2).analyticOnNhd isOpen_ball
      have a2 : AnalyticOnNhd ℂ (I n) (ball y ρ) :=
        (hn.diff.mono fun w hw => (hρs hw).1).analyticOnNhd isOpen_ball
      exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_ball y ρ).isPreconnected (mem_ball_self hρ) hn'.2 hz
    exact tendsto_nhds_unique (hJ'.tendsto_at (hρs hz).2) ((h2.tendsto_at (hρs hz).1).congr' (e.mono fun n hn => hn.symm))
  have hloc : ∀ᶠ w in 𝓝[≠] y, pull J' S.q w = 1 * S.q w := by
    filter_upwards [h.inv y hy, nhdsWithin_le_nhds (ball_mem_nhds y hρ)] with w hw hwρ
    have : J' =ᶠ[𝓝 w] J := by
      filter_upwards [isOpen_ball.mem_nhds hwρ] with z hz using hagree z hz
    rw [one_mul, ← hw, pull, pull, this.eq_of_nhds, this.deriv_eq]
  intro z hz
  simpa using pull_identity S.mero isOpen_ball (convex_ball x' r').isPreconnected hJ'd 1 hy' hloc z hz


/-- Distinct invariant inverse-branch limits would carry twice the
nonzero differential mass, contrary to the actual two-branch bound. -/
theorem Good.unique {x₁ x₂ : ℂ} {r₁ r₂ : ℝ} {J₁ J₂ : ℂ → ℂ}
    (h₁:S.Good x₁ r₁ J₁) (h₂:S.Good x₂ r₂ J₂) {z : ℂ}
    (hz₁:z∈ball x₁ r₁) (hz₂:z∈ball x₂ r₂) : J₁ z=J₂ z := by
  by_contra hne
  have hd₁ := h₁.diff
  have hd₂ := h₂.diff
  have hD₁ := hd₁.differentiableAt (isOpen_ball.mem_nhds hz₁)
  have hD₂ := hd₂.differentiableAt (isOpen_ball.mem_nhds hz₂)
  have hgen : ∀ {J : ℂ→ℂ},DifferentiableAt ℂ J z→deriv J z≠0→
      ∀ᶠ v in 𝓝[≠] z,J v∉S.E := fun hJ h0=>
    (tendsto_nhdsWithin_iff.2 ⟨hJ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hJ.hasDerivAt.eventually_ne h0⟩).eventually (S.notMem _)
  have ha : ∀ᶠ v in 𝓝[≠] z,(J₁-J₂) v≠0 :=
    nhdsWithin_le_nhds ((hD₁.continuousAt.sub hD₂.continuousAt).eventually_ne (sub_ne_zero.2 hne))
  have hb : ∀ᶠ v in 𝓝[≠] z,v∈ball x₁ r₁∩ball x₂ r₂ :=
    nhdsWithin_le_nhds ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz₁,hz₂⟩)
  have hc : ∀ᶠ v in 𝓝[≠] z,S.q v≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (S.mero z)).1
      (order_ne_top S.mero S.closed S.diffQ S.ne0 z)
  obtain ⟨v,hv₁,hv₂,hvne,hvb,hqv⟩ := ((hgen hD₁ (h₁.deriv_ne hγ hαk hz₁)).and
    ((hgen hD₂ (h₂.deriv_ne hγ hαk hz₂)).and (ha.and (hb.and hc)))).exists
  have hve : v∉S.E := h₁.sub (ball_subset_closedBall hvb.1)
  obtain ⟨C₁,I₁,b₁,l₁⟩ := h₁.ex
  obtain ⟨C₂,I₂,b₂,l₂⟩ := h₂.ex
  have hm := S.limit_two_mass b₁ b₂ l₁ l₂ hvb.1 hvb.2 hve hv₁ hv₂ (sub_ne_zero.1 hvne)
  have hval : ∀ {J x r},S.Good x r J→v∈ball x r→J v∉S.E→pull J S.q v=S.q v := by
    intro J x r hJ hv hJv
    have hd := hJ.diff.analyticAt (isOpen_ball.mem_nhds hv)
    have hp : ContinuousAt (pull J S.q) v :=
      ((S.diffQ.continuousOn.continuousAt (S.closed.isOpen_compl.mem_nhds hJv)).comp hd.continuousAt).mul
        (hd.deriv.continuousAt.pow 2)
    have hq := S.diffQ.continuousOn.continuousAt (S.closed.isOpen_compl.mem_nhds hve)
    exact tendsto_nhds_unique (hp.tendsto.mono_left nhdsWithin_le_nhds)
      ((hq.tendsto.mono_left nhdsWithin_le_nhds).congr' ((hJ.inv v hv).mono fun w hw=>hw.symm))
  rw [hval h₁ hvb.1 hv₁,hval h₂ hvb.2 hv₂] at hm
  have hpos := norm_pos_iff.2 hqv
  linarith
theorem Good.global {x₀ : ℂ} {r₀ : ℝ} {J₀ : ℂ → ℂ} (h₀ : S.Good x₀ r₀ J₀) :
    ∃ I : ℂ → ℂ, (∀ x r J, S.Good x r J → ∀ z ∈ ball x r, I z = J z) ∧
      ∀ x ∈ S.Eᶜ, ∃ r J, S.Good x r J := by
  have hEo := S.closed.isOpen_compl
  have hcov : ∀ x ∈ S.Eᶜ, ∃ r J, S.Good x r J := by
    set A : Set ℂ := {x | ∃ r J, S.Good x r J}
    have hstep : ∀ x ∈ S.Eᶜ, ∃ ρ > 0, (∃ y ∈ ball x ρ, y ∈ A) → ball x ρ ⊆ A := by
      intro x hx
      obtain ⟨ρ, hρ, hρE⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨ρ / 8, by positivity, ?_⟩
      rintro ⟨y, hy, r, J, hG⟩ w hw
      have hwx : dist w x < ρ / 8 := hw
      have hyx : dist y x < ρ / 8 := hy
      obtain ⟨J', hJ'⟩ := hG.propagate hγ hαk (x' := w) (r' := ρ / 4) (y := y) (by positivity)
        (fun z hz => hρE (by
          have : dist z w ≤ 2 * (ρ / 4) := hz
          rw [mem_ball]; linarith [dist_triangle z w x])) (mem_ball_self hG.pos)
        (by rw [mem_ball]; linarith [dist_triangle_right y w x])
      exact ⟨_, J', hJ'⟩
    have hAo : IsOpen (S.Eᶜ ∩ A) := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hx, hxA⟩
      obtain ⟨ρ, hρ, h⟩ := hstep x hx
      obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨min ρ ρ', by positivity, fun w hw => ⟨h' (ball_subset_ball (min_le_right _ _) hw),
        h ⟨x, mem_ball_self hρ, hxA⟩ (ball_subset_ball (min_le_left _ _) hw)⟩⟩
    have hBo : IsOpen (S.Eᶜ ∩ Aᶜ) := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hx, hxA⟩
      obtain ⟨ρ, hρ, h⟩ := hstep x hx
      obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨min ρ ρ', by positivity, fun w hw => ⟨h' (ball_subset_ball (min_le_right _ _) hw), fun hwA => ?_⟩⟩
      exact hxA (h ⟨w, ball_subset_ball (min_le_left _ _) hw, hwA⟩ (mem_ball_self hρ))
    intro x hx
    by_contra hxA
    obtain ⟨w, -, hw1, hw2⟩ := S.preconnected _ _ hAo hBo (fun y hy => by
      by_cases h : y ∈ A
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩) ⟨x₀, h₀.sub (mem_closedBall_self h₀.pos.le), h₀.sub (mem_closedBall_self h₀.pos.le),
        r₀, J₀, h₀⟩ ⟨x, hx, hx, hxA⟩
    exact hw2.2 hw1.2
  choose! R J hG using hcov
  refine ⟨fun z => J z z, fun x r J' hJ' z hz => ?_, fun x hx => ⟨_, _, hG x hx⟩⟩
  have hz' : z ∈ S.Eᶜ := hJ'.sub (ball_subset_closedBall hz)
  exact (hG z hz').unique hγ hαk hJ' (mem_ball_self (hG z hz').pos) hz

end
lemma deriv_inverse {F I : ℂ → ℂ} {α γ μ d x : ℂ} (hα : α ≠ 0) (h1 : HasDerivAt I d x)
    (h2 : HasDerivAt F μ (α * I x + γ)) (h : ∀ᶠ z in 𝓝 x, F (α * I z + γ) = α * z + γ) : d = μ⁻¹ := by
  have h3 : HasDerivAt (fun z => F (α * I z + γ)) (μ * (α * d)) x :=
    HasDerivAt.comp (h₂ := F) (h := fun z => α * I z + γ) x h2 ((h1.const_mul α).add_const γ)
  have h4 : HasDerivAt (fun z => α * z + γ) (α * 1) x := ((hasDerivAt_id' x).const_mul α).add_const γ
  have h5 := h3.unique (h4.congr_of_eventuallyEq h)
  have h6 : μ * d = 1 := mul_left_cancel₀ hα (by linear_combination h5)
  exact eq_inv_of_mul_eq_one_right h6

/-- **Steps 2 to 5 of Proposition 7.2**: the situation `Blow` is impossible when the return fixes `0` and `1` (in the
units `Ψ(z) = b_k + (b_{k'} - b_k) z`), its inverse branch at `0` has the bounds of Proposition 5.1, and
`μ_n → ξ`, `|ξ| = 1`, `ξ ≠ 1`. -/

theorem actual_global_inverse_absurd (S : OffOneBlow) (hγ : ∀ n, S.γ n = (S.B n).b (S.k n)) (hαk : ∀ n, ‖S.α n‖ = (S.B n).sp (S.k n))
    (hk' : ∀ n, ∃ k', S.α n + S.γ n = (S.B n).b k') {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) (hξ : ξ ≠ 1)
    (hμ : Tendsto (fun n => (S.B n).mult) S.𝒰 (𝓝 ξ)) {ρ C : ℝ} (hρ : 0 < ρ) {It : ℕ → ℂ → ℂ}
    {germ : ℂ→ℂ} (hg : AnalyticAt ℂ germ 0)
    (hgQ : ∀ᶠ x in 𝓝[≠] (0:ℂ),germ x=x^2*S.q x)
    (hgNe : ¬∀ᶠ x in 𝓝 (0:ℂ),germ x=0)
    (hIt : ∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n) C 0 ρ (It n) ∧ It n 0 = 0) : False := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ1]; exact one_ne_zero)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨J, hJ, hJd, -⟩ := OffOneInverseLimitTools.montel isOpen_ball (hIt.mono fun n hn =>
    ⟨hn.1.diff, fun z hz => (hn.1.self (hγ n) (hαk n) (S.hα n) hz).1⟩)
  have hJ0 : J 0 = 0 := tendsto_nhds_unique (hJ.tendsto_at h00)
    (tendsto_const_nhds.congr' (hIt.mono fun n hn => hn.2.symm))
  have hdI : ∀ᶠ n in (S.𝒰 : Filter ℕ), deriv (It n) 0 = ((S.B n).mult)⁻¹ := by
    filter_upwards [hIt] with n hn
    have h1 := (hn.1.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h2 : HasDerivAt (f (S.c n))^[S.p n] (S.B n).mult (S.α n * It n 0 + S.γ n) := by
      rw [hn.2, mul_zero, zero_add, hγ]; exact (S.B n).hasDerivAt_return _
    exact deriv_inverse (S.hα n) h1 h2 (by
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz using hn.1.right z hz)
  have hJ' : HasDerivAt J ξ⁻¹ 0 := by
    have h1 := (hJ.deriv (hIt.mono fun n hn => hn.1.diff) isOpen_ball).tendsto_at h00
    have h2 := tendsto_nhds_unique (h1.congr' hdI) (hμ.inv₀ hξ0)
    rw [← h2]
    exact (hJd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hJne : ∀ᶠ w in 𝓝[≠] (0:ℂ),J w≠0 := by
    have hh := hJ'.eventually_ne (inv_ne_zero hξ0) (c:=J 0)
    rwa [hJ0] at hh
  have hJt : Tendsto J (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hJne⟩
    have hh := hJ'.continuousAt.tendsto
    rw [hJ0] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hratio : ∀ᶠ v in 𝓝[≠] (0:ℂ),(pull J S.q v / S.q v).im=0 ∧ 0≤(pull J S.q v/S.q v).re := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hρ),
      S.notMem 0,hJt.eventually (S.notMem 0)] with v hv hve hJve
    exact S.limit_one_ratio (hIt.mono fun n hn=>hn.1) hJ hv hve hJve
  have hJnorm : ‖deriv J 0‖=1 := by rw [hJ'.deriv,norm_inv,hξ1,inv_one]
  have hJa : AnalyticAt ℂ J 0 := hJd.analyticAt (ball_mem_nhds _ hρ)
  have hinv' := GeneralMultibrot.unit_multiplier_positive_pullback hg hgQ hgNe hJa hJ0 hJnorm hratio
  have hinv : ∀ᶠ w in 𝓝[≠] (0:ℂ),pull J S.q w=S.q w := hinv'
  -- good disks near `0`
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hinv.and (S.notMem 0)))
  set δ' := min δ ρ
  have hδ' : 0 < δ' := by positivity
  have hgood : ∀ y : ℂ, y ≠ 0 → ‖y‖ < δ' / 2 → S.Good y (‖y‖ / 2) J := by
    intro y hy hyδ
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hsub : ∀ z ∈ closedBall y (‖y‖ / 2), z ∈ ball (0 : ℂ) δ' ∧ z ≠ 0 := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      constructor
      · rw [mem_ball_zero_iff]
        have : z = (z - y) + y := by ring
        rw [this]; linarith [norm_add_le (z - y) y]
      · rintro rfl; rw [zero_sub, norm_neg] at hz; linarith
    have h1 : ball y (‖y‖ / 2) ⊆ ball 0 ρ := fun z hz =>
      ball_subset_ball (min_le_right _ _) (hsub z (ball_subset_closedBall hz)).1
    refine ⟨by positivity, fun z hz => ?_, ⟨C, It, hIt.mono fun n hn => hn.1.mono h1, hJ.mono h1⟩, fun z hz => ?_⟩
    · obtain ⟨h2, h3⟩ := hsub z hz
      exact (hδs z (ball_subset_ball (min_le_left _ _) h2) h3).2
    · refine nhdsWithin_le_nhds ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      obtain ⟨h2, h3⟩ := hsub w (ball_subset_closedBall hw)
      exact (hδs w (ball_subset_ball (min_le_left _ _) h2) h3).1
  obtain ⟨I, hI, hcov⟩ := (hgood (δ' / 4 : ℝ) (by exact_mod_cast (by positivity : δ' / 4 ≠ 0)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)).global hγ hαk
  set T : ℕ → ℂ → ℂ := fun n w => ((f (S.c n))^[S.p n] (S.α n * w + S.γ n) - S.γ n) / S.α n
  have hT : ∀ z ∉ S.E, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in (S.𝒰 : Filter ℕ), ∀ w ∈ ball (I z) η, ‖T n w - z‖ < ε := by
    intro z hz ε hε
    obtain ⟨r, Jz, hG⟩ := hcov z hz
    have hzz := mem_ball_self (x := z) hG.pos
    obtain ⟨C', I', b, l⟩ := hG.ex
    obtain ⟨η, hη, h⟩ := OffOneInverseLimitTools.hurwitz isOpen_ball (b.mono fun n hn => hn.diff) l hzz (hG.deriv_ne hγ hαk hzz) (half_pos hε)
    refine ⟨η, hη, ?_⟩
    filter_upwards [h, b] with n hn hb w hw
    rw [hI z r Jz hG z hzz] at hw
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hn hw
    have h1 : T n (I' n y) = y := by
      simp only [T]; rw [hb.right y hy2]; have := S.hα n; field_simp; ring
    rw [h1, ← dist_eq_norm]
    exact (mem_closedBall.1 hy1).trans_lt (by linarith)
  have hIdiff : DifferentiableOn ℂ I S.Eᶜ := fun z hz => by
    obtain ⟨r, Jz, hG⟩ := hcov z hz
    refine (((hG.diff).differentiableAt (ball_mem_nhds z hG.pos)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [ball_mem_nhds z hG.pos] with w hw using hI z r Jz hG w hw
  have hinj : InjOn I S.Eᶜ := by
    intro z₁ hz₁ z₂ hz₂ he
    by_contra hne
    have hd : 0 < dist z₁ z₂ := dist_pos.2 hne
    obtain ⟨η₁, hη₁, h1⟩ := hT z₁ hz₁ _ (half_pos hd)
    obtain ⟨η₂, hη₂, h2⟩ := hT z₂ hz₂ _ (half_pos hd)
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    have h3 := h1 (I z₁) (mem_ball_self hη₁)
    have h4 := h2 (I z₁) (he ▸ mem_ball_self hη₂)
    rw [← dist_eq_norm] at h3 h4
    linarith [dist_triangle_left z₁ z₂ (T n (I z₁))]
  refine OffOneInverseLimitTools.no_univalent_inverse (F := S.𝒰) S.notMem S.closed S.countable hIdiff hinj hξ0 hξ (J := J) ?_ hJ0 hJ'
    (T := T) (fun n => ?_) (.of_forall fun n => ?_) hT
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hδ')), self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have hG := hgood z hz0 (by simpa using hz)
    exact hI _ _ _ hG z (mem_ball_self hG.pos)
  · exact ((((differentiable_f _).iterate _).comp (by fun_prop)).sub_const _).div_const _
  · obtain ⟨k', hk'⟩ := hk' n
    simp only [T, mul_one]
    rw [hk', (S.B n).iterate_period, ← hk']
    have := S.hα n; field_simp; ring

end GeneralMultibrot.UnboundedA2.OffOneBlow
