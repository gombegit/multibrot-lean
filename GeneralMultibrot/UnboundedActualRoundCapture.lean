/- True degree-d round inverse and contracting capture domains.
Degree-neutral quantitative part adapted from pinned Kurik Transport
§§4,9 and LoopLength, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedActualTailRootHolo
public import GeneralMultibrot.UnboundedActualRayCapture
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualTailRootHolo
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualRoundCapture
set_option maxHeartbeats 2200000

theorem round_disk_contraction {g : ℂ → ℂ} {α : ℂ} {s y : ℝ} (hs : 0 < s) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) (hg' : ‖deriv g α‖ ≤ 1 - 2 * y)
    (hkoebe : ∀ z, ‖z - α‖ < s → ‖g z - α‖ ≤ ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / s) ^ 2) :
    ∀ z, ‖z - α‖ ≤ y / 4 * s → ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ := by
  intro z hz
  set ρ := ‖z - α‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρs : ρ / s ≤ y / 4 := by rw [div_le_iff₀ hs]; linarith
  have hρs' : ρ < s := by
    have : ρ / s < 1 := by linarith
    rwa [div_lt_one hs] at this
  have h1 : (1 - y / 4) ^ 2 ≤ (1 - ρ / s) ^ 2 := by
    have : 0 ≤ 1 - y / 4 := by linarith
    exact pow_le_pow_left₀ this (by linarith) 2
  have h2 : 0 < (1 - y / 4) ^ 2 := by have : 0 < 1 - y / 4 := by linarith
                                      positivity
  calc ‖g z - α‖ ≤ ‖deriv g α‖ * ρ / (1 - ρ / s) ^ 2 := hkoebe z hρs'
    _ ≤ (1 - 2 * y) * ρ / (1 - y / 4) ^ 2 := by
        gcongr
        · nlinarith [norm_nonneg (deriv g α)]
    _ ≤ (1 - y) * ρ := by
        rw [div_le_iff₀ h2]
        have : (1 - 2 * y) ≤ (1 - y) * (1 - y / 4) ^ 2 := by
          have h3 : 0 ≤ y * (8 + 9 * y - y ^ 2) := mul_nonneg hy0 (by nlinarith)
          nlinarith
        nlinarith


variable {d n:ℕ}{c α:ℂ}{r:ℝ}

lemma round_koebe (hr : 0 < r) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball α r)) (hgα : g α = α)
    (hgi : ∀ z ∈ ball α r, (criticalIter d c)^[n] (g z) = z) :
    deriv g α = (deriv (criticalIter d c)^[n] α)⁻¹ ∧
    ∀ z, ‖z - α‖ < r → ‖g z - α‖ ≤ ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / r) ^ 2 := by
  have hαm : α ∈ ball α r := mem_ball_self hr
  have hgd : HasDerivAt g (deriv g α) α := (hg.differentiableAt (isOpen_ball.mem_nhds hαm)).hasDerivAt
  have hF : HasDerivAt (criticalIter d c)^[n] (deriv (criticalIter d c)^[n] α) (g α) := by
    rw [hgα]; exact (differentiable_iterate d c n α).hasDerivAt
  have hcomp := hF.comp α hgd
  have hid : HasDerivAt ((criticalIter d c)^[n] ∘ g) 1 α := by
    refine (hasDerivAt_id α).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hαm] with z hz using hgi z hz
  have h1 : deriv (criticalIter d c)^[n] α * deriv g α = 1 := hcomp.unique hid
  have hne : deriv (criticalIter d c)^[n] α ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨eq_inv_of_mul_eq_one_right h1, fun z hz => ?_⟩
  -- rescale to the unit disk
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, α + r * w ∈ ball α r := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (by simpa using hw)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun w => g (α + r * w) := ⟨_, rfl⟩
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := hφdef ▸ hg.comp (by fun_prop) hm
  have hφi : InjOn φ (ball 0 1) := fun u hu v hv h => by
    have := congrArg (criticalIter d c)^[n] h
    simp only [hφdef] at this
    rw [hgi _ (hm u hu), hgi _ (hm v hv)] at this
    exact mul_left_cancel₀ hr' (add_left_cancel this)
  have hφ0 : deriv φ 0 = r * deriv g α := by
    have h3 : HasDerivAt (fun w : ℂ => α + r * w) (r * 1) 0 := ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add α
    have h2 := HasDerivAt.comp_of_eq (x := (0 : ℂ)) hgd h3 (by simp)
    rw [hφdef]; exact h2.deriv.trans (by ring)
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = (z - α) / r := ⟨_, rfl⟩
  have hw : ‖w‖ = ‖z - α‖ / r := by rw [hwdef, norm_div, norm_real, Real.norm_of_nonneg hr.le]
  have hw1 : ‖w‖ < 1 := by rw [hw, div_lt_one hr]; exact hz
  have hgr := GeneralMultibrot.UnboundedKoebeGrowth.growth hφ hφi hw1
  have e1 : φ w = g z := by
    rw [hφdef, hwdef]; dsimp only; congr 1; rw [mul_div_cancel₀ _ hr']; ring
  have e2 : φ 0 = α := by rw [hφdef]; simp [hgα]
  rw [e1, e2, hφ0, hw, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at hgr
  calc ‖g z - α‖ ≤ r * ‖deriv g α‖ * (‖z - α‖ / r) / (1 - ‖z - α‖ / r) ^ 2 := hgr
    _ = ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / r) ^ 2 := by rw [mul_assoc, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']

/-- **The round disk captures**: with `(7.1)`, `|F'(α)|⁻¹ ≤ 1 - 2y`, the branch contracts distances to `α` by `1 - y` on the
disk of radius `y r / 4` [Jas26b, p. 60]. -/
lemma round_contract (hr : 0 < r) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball α r)) (hgα : g α = α)
    (hgi : ∀ z ∈ ball α r, (criticalIter d c)^[n] (g z) = z) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2)
    (h71 : ‖deriv (criticalIter d c)^[n] α‖⁻¹ ≤ 1 - 2 * y) : ∀ z, ‖z - α‖ ≤ y / 4 * r → ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ := by
  obtain ⟨hd, hk⟩ := round_koebe hr hg hgα hgi
  exact round_disk_contraction hr hy0 hy (by rw [hd, norm_inv]; exact h71) hk

/-- iterates of a contraction about `α` -/
lemma iter_contract {g : ℂ → ℂ} {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hg : ∀ z, ‖z - α‖ ≤ R → ‖g z - α‖ ≤ q * ‖z - α‖) :
    ∀ m : ℕ, ∀ z, ‖z - α‖ ≤ R → ‖g^[m] z - α‖ ≤ q ^ m * ‖z - α‖ := by
  intro m
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have h1 := ih z hz
    have h2 : ‖g^[m] z - α‖ ≤ R := h1.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1)).trans hz)
    calc ‖g (g^[m] z) - α‖ ≤ q * ‖g^[m] z - α‖ := hg _ h2
      _ ≤ q * (q ^ m * ‖z - α‖) := by gcongr
      _ = q ^ (m + 1) * ‖z - α‖ := by ring


structure RoundAt (d:ℕ)(c α:ℂ)(n M:ℕ)(r:ℝ)(g:ℂ→ℂ)(y:ℝ):Prop where
  pos : 0 < r
  le : ∀ i, 1 ≤ i → i ≤ M → r ≤ ‖criticalOrbit d c i - α‖
  eq : ∃ i, 1 ≤ i ∧ i ≤ M ∧ r = ‖criticalOrbit d c i - α‖
  nM : n ≤ M
  diff : DifferentiableOn ℂ g (ball α r)
  fix : g α = α
  inv : ∀ z ∈ ball α r, (criticalIter d c)^[n] (g z) = z
  eq71 : ‖deriv (criticalIter d c)^[n] α‖⁻¹ ≤ 1 - 2 * y

/-- The actual inverse branch on the largest puncture-free round
disk (the finite minimum is specified below). -/
theorem actual_round_inverse {d n M:ℕ}(hd:0<d){c α:ℂ}
    {r y:ℝ}(hr:0<r)(hnM:n≤M)
    (hle:∀ (i : ℕ), 1 ≤ i → i ≤ M → r ≤ ‖criticalOrbit d c i-α‖)
    (heq:∃ (i : ℕ), 1 ≤ i ∧ i ≤ M ∧ r = ‖criticalOrbit d c i-α‖)
    (hα:(criticalIter d c)^[n] α=α)
    (h71:‖deriv (criticalIter d c)^[n] α‖⁻¹≤1-2*y):
    ∃g,RoundAt d c α n M r g y:=by
  obtain ⟨g,hgD,hg0,hgE⟩:=actual_holomorphic_iterate_root_convex hd n isOpen_ball (convex_ball α r)
    (c:=fun _=>c) (g:=id) (differentiableOn_const c) differentiableOn_id
    (fun z hz=>not_mem_criticalValueSet_iff.2 fun i hi hin he=>by
      have hh:=hle i hi (hin.trans hnM)
      change z=criticalOrbit d c i at he
      rw [mem_ball_iff_norm, he] at hz
      linarith)
    (a:=α) (mem_ball_self hr) hα
  exact ⟨g,hr,hle,heq,hnM,hgD,hg0,hgE,h71⟩

namespace RoundAt
variable {d n M:ℕ}{c α:ℂ}{r y:ℝ}{g:ℂ→ℂ}(R:RoundAt d c α n M r g y)
include R
lemma avoid : ∀ z ∈ ball (α) r, ∀ l, 1 ≤ l → l ≤ n → z ≠ criticalOrbit d c l := fun z hz l hl hln h => by
  have := R.le l hl (hln.trans R.nM)
  rw [mem_ball_iff_norm, h] at hz; linarith

lemma contract (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : ∀ z, ‖z - α‖ ≤ y / 4 * r → ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ :=
  round_contract (d:=d) (c:=c) (n:=n) R.pos R.diff R.fix R.inv hy0 hy R.eq71

/-- the round disk `D(α, x r)`, `x ≤ y/4`, is a domain for the capture -/
lemma domain (hy0 : 0 < y) (hy : y ≤ 1 / 2) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ y / 4) :
    α ∈ ball (α) (x * r) ∧ ContinuousOn g (ball (α) (x * r)) ∧
    MapsTo g (ball (α) (x * r)) (ball (α) (x * r)) ∧ (∀ z ∈ ball (α) (x * r), (criticalIter d c)^[n] (g z) = z) ∧
    g (α) = α ∧ ∀ z ∈ ball (α) (x * r), Tendsto (fun m => g^[m] z) atTop (𝓝 (α)) := by
  have hr := R.pos
  have hx1 : x < 1 := by linarith
  have hsub : ball (α) (x * r) ⊆ ball (α) r := ball_subset_ball (by nlinarith)
  have hc := R.contract hy0.le hy
  have hle : ∀ z ∈ ball (α) (x * r), ‖z - α‖ ≤ y / 4 * r := fun z hz => by
    rw [mem_ball_iff_norm] at hz; nlinarith
  refine ⟨mem_ball_self (by positivity), R.diff.continuousOn.mono hsub, fun z hz => ?_, fun z hz => R.inv z (hsub hz), R.fix,
    fun z hz => ?_⟩
  · have h1 := hc z (hle z hz)
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ := h1
      _ ≤ 1 * ‖z - α‖ := by gcongr; linarith
      _ < x * r := by rwa [one_mul]
  · have h2 := iter_contract (α := α) (by linarith) (by linarith) hc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => h2 m z (hle z hz)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - y) (by linarith)).mul_const ‖z - α‖

/-- the same branch serves a smaller radius, formed with more marks -/
lemma mono {M' : ℕ} {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (hM : M ≤ M')
    (hle : ∀ i, 1 ≤ i → i ≤ M' → r' ≤ ‖criticalOrbit d c i - α‖) (heq : ∃ i, 1 ≤ i ∧ i ≤ M' ∧ r' = ‖criticalOrbit d c i - α‖) :
    RoundAt d c α n M' r' g y :=
  ⟨hr', hle, heq, R.nM.trans hM, R.diff.mono (ball_subset_ball hrr), R.fix, fun z hz => R.inv z (ball_subset_ball hrr hz), R.eq71⟩

end RoundAt
end GeneralMultibrot.UnboundedActualRoundCapture
