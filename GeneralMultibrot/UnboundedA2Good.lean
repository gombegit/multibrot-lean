/-
Private GeneralMultibrot research development.
Port of degree-neutral Kaarel Kurik MLC/LemmaA2.lean §§1--8,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Normal families and actual normalized phase geometry apply to
the separately proved general-degree named-cycle formulas.
-/
module
public import GeneralMultibrot.UnboundedA2Cycle
public import GeneralMultibrot.ElementarySchottkyConsequences

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
/-! ## 1. Normal families along an ultrafilter -/

lemma equiLip {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r B : ℝ}
    (h : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r, ‖F j w‖ ≤ B) :
    ∀ᶠ j in l, ∀ w ∈ ball x r, dist (F j w) (F j x) ≤ 2 * B / r * dist w x := by
  filter_upwards [h] with j ⟨h1, h2⟩ w hw
  rw [dist_eq_norm, dist_eq_norm]
  exact GeneralMultibrot.ElementarySchottkyConsequences.osc h1 h2 hw

/-- A bounded family of numbers converges along an ultrafilter. -/
lemma exists_lim {ι : Type*} {𝒰 : Ultrafilter ι} {u : ι → ℂ} {B : ℝ} (h : ∀ᶠ j in 𝒰, ‖u j‖ ≤ B) :
    ∃ l : ℂ, Tendsto u 𝒰 (𝓝 l) ∧ ‖l‖ ≤ B := by
  obtain ⟨l, hl, hl'⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (𝒰.map u)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (h.mono fun j hj => by simpa using hj)))
  exact ⟨l, hl', by simpa using hl⟩

/-- **Montel's theorem** along an ultrafilter: a locally bounded family of holomorphic functions converges locally
uniformly. -/
theorem montel {ι : Type*} {𝒰 : Ultrafilter ι} {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ}
    (hb : ∀ x ∈ U, ∃ r > 0, ∃ B : ℝ, ∀ᶠ j in 𝒰, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r, ‖F j w‖ ≤ B) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn F g 𝒰 U := by
  choose! r hr B hB using hb
  have hB0 : ∀ x ∈ U, 0 ≤ B x := fun x hx => by
    obtain ⟨j, hj⟩ := (hB x hx).exists
    exact (norm_nonneg _).trans (hj.2 x (mem_ball_self (hr x hx)))
  let C : ℂ → ℝ := fun x => 2 * B x / r x + 1
  have hC : ∀ x ∈ U, 0 < C x := fun x hx => by
    have := hB0 x hx; have := hr x hx; positivity
  have hL : ∀ x ∈ U, ∀ᶠ j in 𝒰, ∀ w ∈ ball x (r x), dist (F j w) (F j x) ≤ C x * dist w x := fun x hx => by
    filter_upwards [equiLip (hB x hx)] with j hj w hw
    refine (hj w hw).trans ?_
    gcongr; simp only [C]; linarith
  have hlim : ∀ u ∈ U, ∃ l, Tendsto (fun j => F j u) 𝒰 (𝓝 l) := fun u hu => by
    obtain ⟨l, hl, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun j => F j u) (B := B u)
      ((hB u hu).mono fun j hj => hj.2 u (mem_ball_self (hr u hu)))
    exact ⟨l, hl⟩
  choose! g hg using hlim
  have hgL : ∀ u ∈ U, ∀ w ∈ U, w ∈ ball u (r u) → dist (g w) (g u) ≤ C u * dist w u :=
    fun u hu w hw hwu => le_of_tendsto ((hg w hw).dist (hg u hu)) ((hL u hu).mono fun j hj => hj w hwu)
  have hloc : TendstoLocallyUniformlyOn F g 𝒰 U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε v hvU
    have hCv := hC v hvU
    have hδ : 0 < min (r v) (ε / (3 * C v)) := lt_min (hr v hvU) (by positivity)
    refine ⟨ball v (min (r v) (ε / (3 * C v))) ∩ U,
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin, ?_⟩
    filter_upwards [hL v hvU, (hg v hvU).eventually (ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))]
      with j h1 h2 w hw
    have hw1 : w ∈ ball v (r v) := ball_subset_ball (min_le_left _ _) hw.1
    have hw2 : C v * dist w v < ε / 3 := by
      have := (mem_ball.1 hw.1).trans_le (min_le_right _ _)
      calc C v * dist w v < C v * (ε / (3 * C v)) := by gcongr
        _ = ε / 3 := by field_simp
    have h3 := h1 w hw1
    have h4 := hgL v hvU w hw.2 hw1
    have h5 : dist (F j v) (g v) < ε / 3 := h2
    have h6 := dist_triangle4 (g w) (g v) (F j v) (F j w)
    rw [dist_comm (g v) (F j v), dist_comm (F j v) (F j w)] at h6
    linarith
  refine ⟨g, fun u hu => ?_, hloc⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU u hu
  have hmin : 0 < min ρ (r u) := lt_min hρ (hr u hu)
  have := (hloc.mono ((ball_subset_ball (min_le_left _ (r u))).trans hρU)).differentiableOn ((hB u hu).mono
    fun j hj => hj.1.mono (ball_subset_ball (min_le_right _ _))) isOpen_ball
  exact (this.differentiableAt (ball_mem_nhds _ hmin)).differentiableWithinAt

/-- **Hurwitz's theorem**: a locally uniform limit of zero-free holomorphic functions on a connected open set is
zero-free or vanishes identically. -/
theorem hurwitz {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F g l U) (hg : DifferentiableOn ℂ g U)
    (h0 : ∀ x ∈ U, ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r, F j w ≠ 0) :
    (∀ x ∈ U, g x ≠ 0) ∨ ∀ x ∈ U, g x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hcon
  have hga := hg.analyticOnNhd hU
  rcases (hga x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hgy (hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx h hy)
  obtain ⟨r, hr, hrF⟩ := h0 x hx
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨τ, hτ, hτg⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  set δ := min r (min ρ τ) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < r := by have := min_le_left r (min ρ τ); linarith
  have hδ2 : δ < ρ := by have := (min_le_right r (min ρ τ)).trans (min_le_left _ _); linarith
  have hδ3 : δ < τ := by have := (min_le_right r (min ρ τ)).trans (min_le_right _ _); linarith
  have hsU : closedBall x δ ⊆ U := (closedBall_subset_ball hδ2).trans hρU
  have hsc : IsCompact (sphere x δ) := isCompact_sphere x δ
  have hsn : (sphere x δ).Nonempty := NormedSpace.sphere_nonempty.2 hδ0.le
  obtain ⟨z, hz, hzm⟩ := hsc.exists_isMinOn hsn ((hg.continuousOn.mono (sphere_subset_closedBall.trans hsU)).norm)
  have hm : 0 < ‖g z‖ := norm_pos_iff.2 (hτg (by rw [mem_sphere.1 hz]; exact hδ3) (by
    rintro rfl; rw [mem_sphere, dist_self] at hz; exact hδ0.ne hz))
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF (closedBall x δ) hsU (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨j, h1, h2, h3⟩ := ((hu (‖g z‖ / 2) (by positivity)).and (hrF.and (hu (‖g z‖ / 3) (by positivity)))).exists
  have h4 : ∀ w ∈ sphere x δ, ‖(F j w)⁻¹‖ ≤ 2 / ‖g z‖ := fun w hw => by
    have h5 := h1 w (sphere_subset_closedBall hw)
    have h6 : ‖g z‖ ≤ ‖g w‖ := hzm hw
    rw [dist_eq_norm] at h5
    have h7 := norm_sub_norm_le (g w) (F j w)
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hm]; linarith
  have h5 : DiffContOnCl ℂ (fun w => (F j w)⁻¹) (ball x δ) := by
    refine ⟨((h2.1.mono (ball_subset_ball hδ1.le)).fun_inv fun w hw => h2.2 w (ball_subset_ball hδ1.le hw)), ?_⟩
    rw [closure_ball x hδ0.ne']
    exact (h2.1.continuousOn.mono (closedBall_subset_ball hδ1)).inv₀ fun w hw => h2.2 w (closedBall_subset_ball hδ1 hw)
  have h6 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball h5 (C := 2 / ‖g z‖) (by
    rw [frontier_ball x hδ0.ne']; exact h4) (subset_closure (mem_ball_self hδ0))
  have h7 := h3 x (mem_closedBall_self hδ0.le)
  rw [hgx, dist_zero_left] at h7
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 (h2.2 x (mem_ball_self hr))) hm] at h6
  linarith

/-- Hurwitz's theorem for moving omitted values. -/
theorem hurwitz_ne {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F g l U) (hg : DifferentiableOn ℂ g U)
    {a : ι → ℂ} {b : ℂ} (ha : Tendsto a l (𝓝 b))
    (h0 : ∀ x ∈ U, ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r, F j w ≠ a j) :
    (∀ x ∈ U, g x ≠ b) ∨ ∀ x ∈ U, g x = b := by
  have h1 : TendstoLocallyUniformlyOn (fun j w => F j w - a j) (fun w => g w - b) l U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hF ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h⟩ := hF (ε / 2) (by positivity) x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [h, ha.eventually (ball_mem_nhds _ (half_pos hε))] with j hj h2 y hy
    have h3 := hj y hy
    have h4 : dist (a j) b < ε / 2 := h2
    have := dist_sub_sub_le (g y) b (F j y) (a j)
    rw [dist_comm b] at this; linarith
  have := hurwitz hU hUc h1 (hg.sub_const b) fun x hx => by
    obtain ⟨r, hr, h⟩ := h0 x hx
    exact ⟨r, hr, h.mono fun j hj => ⟨hj.1.sub_const _, fun w hw => sub_ne_zero.2 (hj.2 w hw)⟩⟩
  simpa [sub_ne_zero, sub_eq_zero] using this

/-! ## 2. Convergence to the identity -/

/-- `F j → id` uniformly near the point `x`. -/
def IdAt {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∀ ε > 0, ∀ᶠ j in l, ∀ w ∈ ball x r, ‖F j w - w‖ ≤ ε

lemma IdAt.isOpen {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) : IsOpen {x | IdAt l F x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, hr, h⟩
  refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, fun ε hε => ?_⟩⟩
  filter_upwards [h ε hε] with j hj w hw
  refine hj w ?_
  rw [mem_ball] at *
  linarith [dist_triangle w y x]

lemma IdAt.compact {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ x ∈ K, IdAt l F x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in l, ∀ w ∈ K, ‖F j w - w‖ ≤ ε := by
  choose! r hr hF using h
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds _ (hr x hx)
  have : ∀ᶠ j in l, ∀ x ∈ t, ∀ w ∈ ball x (r x), ‖F j w - w‖ ≤ ε :=
    (Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx) ε hε
  filter_upwards [this] with j hj w hw
  obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (htK hw)
  exact hj x hx w hwx

/-- The maximum principle: convergence on a circle gives convergence inside. -/
lemma IdAt.of_sphere {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (closedBall x r)) (h : ∀ w ∈ sphere x r, IdAt l F w) :
    IdAt l F x := by
  refine ⟨r, hr, fun ε hε => ?_⟩
  filter_upwards [hd, IdAt.compact (isCompact_sphere x r) h hε] with j h1 h2 w hw
  refine norm_le_of_forall_mem_frontier_norm_le (f := fun w => F j w - w) isBounded_ball (C := ε) ?_ ?_ (subset_closure hw)
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball x hr.ne']; exact h1.sub differentiableOn_id
  · rw [frontier_ball x hr.ne']; exact h2

lemma IdAt.deriv_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} (h : IdAt l F x)
    (hd : ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r)) :
    Tendsto (fun j => deriv (F j) x) l (𝓝 1) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨ρ, hρ, hd⟩ := hd
  set s := min r ρ / 2
  have hs : 0 < s := by positivity
  have hs1 : s < r := by have := min_le_left r ρ; simp only [s]; linarith
  have hs2 : s < ρ := by have := min_le_right r ρ; simp only [s]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε * s / 2) (by positivity), hd] with j h1 h2
  have h3 : DifferentiableAt ℂ (F j) x := h2.differentiableAt (ball_mem_nhds _ hρ)
  have h4 : DifferentiableOn ℂ (fun w => F j w - w) (closedBall x s) :=
    (h2.mono (closedBall_subset_ball hs2)).sub differentiableOn_id
  have h5 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun w => F j w - w) hs
    (by refine h4.diffContOnCl_ball subset_rfl) (fun w hw => h1 w (sphere_subset_closedBall.trans (closedBall_subset_ball hs1) hw))
  rw [(h3.hasDerivAt.fun_sub (hasDerivAt_id' x)).deriv] at h5
  rw [dist_eq_norm]
  refine h5.trans_lt ?_
  rw [div_lt_iff₀ hs]; nlinarith

/-- Injective maps that converge to the identity near the center of a disk of fixed size do so on the concentric disk
of half the radius. (This replaces the continuation of inverse branches in the paper.) -/
theorem IdAt.spread {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r)) (hi : ∀ᶠ j in l, InjOn (F j) (ball x r))
    (h : IdAt l F x) : ∀ y ∈ ball x (r / 2), IdAt l F y := by
  intro y hy
  have hy' := mem_ball.1 hy
  have hρ : 0 < (r / 2 - dist y x) / 2 := by linarith
  refine ⟨(r / 2 - dist y x) / 2, hρ, fun ε hε => ?_⟩
  have hK : closedBall y ((r / 2 - dist y x) / 2) ⊆ ball x (r / 2) := fun w hw => by
    rw [mem_closedBall] at hw
    rw [mem_ball]; linarith [dist_triangle w y x]
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have hx0 : Tendsto (fun j => F j x) l (𝓝 x) := by
    obtain ⟨s, hs, h⟩ := h
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h (ε / 2) (by positivity)] with j hj
    rw [dist_eq_norm]; exact (hj x (mem_ball_self hs)).trans_lt (by linarith)
  have hx1 := h.deriv_tendsto ⟨r, hr, hd⟩
  have hb : ∀ᶠ j in l, ∀ w ∈ ball x (r / 2), ‖F j w‖ ≤ ‖x‖ + 1 + 6 * r := by
    filter_upwards [hd, hi, hx0.eventually (ball_mem_nhds _ one_pos), hx1.eventually (ball_mem_nhds _ one_pos)]
      with j h1 h2 h3 h4 w hw
    have h3' : dist (F j x) x < 1 := h3
    have h4' : dist (deriv (F j) x) 1 < 1 := h4
    rw [dist_eq_norm] at h3' h4'
    have hm : ∀ u ∈ ball (0 : ℂ) r, x + u ∈ ball x r := fun u hu => by simpa [mem_ball_iff_norm] using hu
    have hD : HasDerivAt (fun u => F j (x + u) - F j x) (deriv (F j) x) 0 := by
      have h5 : HasDerivAt (F j) (deriv (F j) x) (x + 0) := by
        rw [add_zero]; exact (h1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
      simpa using (h5.comp_const_add x 0).sub_const (F j x)
    have h5 := near_affine (F := fun u => F j (x + u) - F j x) hr
      ((h1.comp (by fun_prop) hm).sub_const _) (fun a ha b hb hab => add_left_cancel (h2 (hm a ha) (hm b hb) (by
        simpa using hab))) (by simp) (x := w - x) (by rw [← mem_ball_iff_norm]; exact hw)
    rw [hD.deriv, add_sub_cancel] at h5
    have hw' : ‖w - x‖ < r / 2 := by rw [← mem_ball_iff_norm]; exact hw
    have h6 : ‖deriv (F j) x‖ ≤ 2 := by
      have := norm_add_le (deriv (F j) x - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have h7 : 10 * ‖deriv (F j) x‖ * ‖w - x‖ ^ 2 / r ≤ 5 * r := by
      rw [div_le_iff₀ hr]
      have : ‖w - x‖ ^ 2 ≤ (r / 2) ^ 2 := by gcongr
      nlinarith [norm_nonneg (deriv (F j) x), sq_nonneg ‖w - x‖]
    have h8 : ‖deriv (F j) x * (w - x)‖ ≤ r := by
      rw [norm_mul]; nlinarith [norm_nonneg (deriv (F j) x), norm_nonneg (w - x)]
    calc ‖F j w‖ = ‖(F j w - F j x - deriv (F j) x * (w - x)) + deriv (F j) x * (w - x) + (F j x - x) + x‖ := by ring_nf
      _ ≤ ‖F j w - F j x - deriv (F j) x * (w - x)‖ + ‖deriv (F j) x * (w - x)‖ + ‖F j x - x‖ + ‖x‖ :=
          norm_add₄_le
      _ ≤ _ := by linarith
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  obtain ⟨g, hg, hFg⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := x) (ε := r / 2)) (F := F) fun z hz => by
    obtain ⟨s, hs, hsz⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨s, hs, _, h𝒰 (by
      filter_upwards [hb, hd] with j h1 h2 using ⟨h2.mono (hsz.trans hsub), fun w hw => h1 w (hsz hw)⟩)⟩
  have hgid : EqOn g (fun w => w) (ball x (r / 2)) := by
    refine (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) ?_
    obtain ⟨s, hs, h⟩ := h
    filter_upwards [ball_mem_nhds x hs, ball_mem_nhds x (show 0 < r / 2 by positivity)] with w hw hw2
    refine tendsto_nhds_unique (hFg.tendsto_at hw2) ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h𝒰 (h (ε / 2) (by positivity))] with j hj
    rw [dist_eq_norm]; exact (hj w hw).trans_lt (by linarith)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hFg _ hK (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu ε hε] with j hj w hw
  have h1 := hj w (ball_subset_closedBall hw)
  rw [hgid (hK (ball_subset_closedBall hw)), dist_comm, dist_eq_norm] at h1
  exact h1.le

/-! ## 3. Local convergence of sets -/

/-- `A i` converges locally to `S`: for every `R` and `ε > 0`, eventually every point of `A i` in the disk of radius
`R` is within `ε` of `S`, and conversely. -/
def LocConv {ι : Type*} (l : Filter ι) (A : ι → Set ℂ) (S : Set ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, (∀ x ∈ A i, ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε) ∧
    ∀ y ∈ S, ‖y‖ ≤ R → ∃ x ∈ A i, ‖x - y‖ ≤ ε

/-- Every sequence of sets that contain `0` has a locally convergent subsequence. -/
theorem exists_locConv {A : ℕ → Set ℂ} (h0 : ∀ n, (0 : ℂ) ∈ A n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Set ℂ, IsClosed S ∧ LocConv atTop (fun n => A (φ n)) S := by
  let q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let d : ℕ → ℂ → ℝ := fun n x => infDist x (A n)
  have hd : ∀ n i, d n (q i) ∈ Icc 0 ‖q i‖ := fun n i =>
    ⟨infDist_nonneg, by simpa using infDist_le_dist_of_mem (x := q i) (h0 n)⟩
  have hK : IsCompact (Set.pi univ fun i => Icc (0 : ℝ) ‖q i‖) := isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨D, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n i => d n (q i)) fun n i _ => hd n i
  rw [tendsto_pi_nhds] at hl
  have hlip : ∀ n x y, |d n x - d n y| ≤ dist x y := fun n x y => by
    rw [← Real.dist_eq]; exact (lipschitz_infDist_pt (A n)).dist_le_mul x y |>.trans (by simp)
  have hcv : ∀ x, ∃ a, Tendsto (fun n => d (φ n) x) atTop (𝓝 a) := fun x => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x (show 0 < ε / 4 by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hl i).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hlip (φ n) x (q i)
    have h3 := hlip (φ N) x (q i)
    simp only [Function.comp_apply, Real.dist_eq] at h1 ⊢
    have h4 : dist x (q i) < ε / 4 := hi
    rw [abs_le] at h2 h3
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨φ, hφ, {x | Tendsto (fun n => d (φ n) x) atTop (𝓝 0)}, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro x y hx hxy
    rw [mem_ofPred_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨i, hi⟩ := (hxy.eventually (ball_mem_nhds _ (half_pos hε))).exists
    have hxi : Tendsto (fun n => d (φ n) (x i)) atTop (𝓝 0) := hx i
    filter_upwards [hxi.eventually (ball_mem_nhds _ (half_pos hε))] with n hn
    have h1 := hlip (φ n) y (x i)
    have h2 : dist (x i) y < ε / 2 := hi
    have h3 : dist (d (φ n) (x i)) 0 < ε / 2 := hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h3 ⊢
    rw [dist_comm] at h2
    rw [abs_le] at h1; linarith [h1.2]
  · intro R ε hε
    refine Filter.Eventually.and ?_ ?_ <;> refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    · by_contra hcon
      rw [← Ultrafilter.compl_mem_iff_notMem] at hcon
      have hcon : ∀ᶠ n in 𝒰, ∃ x, x ∈ A (φ n) ∧ ‖x‖ ≤ R ∧
          ∀ y, Tendsto (fun n => d (φ n) y) atTop (𝓝 0) → ε < ‖x - y‖ := by
        filter_upwards [hcon] with n hn
        simpa using hn
      obtain ⟨x, hx⟩ := hcon.choice
      obtain ⟨z, hz, -⟩ := exists_lim (𝒰 := 𝒰) (u := x) (B := R) (hx.mono fun n hn => hn.2.1)
      obtain ⟨a, ha⟩ := hcv z
      have h1 : Tendsto (fun n => d (φ n) z) 𝒰 (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n => infDist_nonneg) (g := fun n => dist z (x n)) ?_ ?_
        · filter_upwards [hx] with n hn using infDist_le_dist_of_mem hn.1
        · simpa using (tendsto_const_nhds (x := z)).dist hz
      rw [tendsto_nhds_unique (ha.mono_left h𝒰) h1] at ha
      obtain ⟨n, hn, hn'⟩ := (hx.and (hz.eventually (ball_mem_nhds _ hε))).exists
      have h2 := hn.2.2 z ha
      rw [← dist_eq_norm] at h2
      exact absurd hn' (not_lt.2 h2.le)
    · by_contra hcon
      rw [← Ultrafilter.compl_mem_iff_notMem] at hcon
      have hcon : ∀ᶠ n in 𝒰, ∃ y, Tendsto (fun n => d (φ n) y) atTop (𝓝 0) ∧ ‖y‖ ≤ R ∧
          ∀ x ∈ A (φ n), ε < ‖x - y‖ := by
        filter_upwards [hcon] with n hn
        simpa using hn
      obtain ⟨x, hx⟩ := hcon.choice
      obtain ⟨z, hz, -⟩ := exists_lim (𝒰 := 𝒰) (u := x) (B := R) (hx.mono fun n hn => hn.2.1)
      have h1 : Tendsto (fun n => d (φ n) z) 𝒰 (𝓝 0) := by
        obtain ⟨a, ha⟩ := hcv z
        suffices a = 0 by rw [← this]; exact ha.mono_left h𝒰
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
          (ge_of_tendsto' ha fun n => infDist_nonneg)
        obtain ⟨n, hn, hn'⟩ := (hx.and (hz.eventually (ball_mem_nhds _ hε))).exists
        have h5 : Tendsto (fun m => d (φ m) (x n) + dist z (x n)) atTop (𝓝 (0 + dist z (x n))) :=
          hn.1.add_const _
        have h6 := le_of_tendsto_of_tendsto' ha h5 fun m => by
          have := hlip (φ m) z (x n); rw [abs_le] at this; linarith [this.2]
        have h7 : dist (x n) z < ε := hn'
        rw [dist_comm] at h7; linarith
      obtain ⟨n, hn, hn1, hn2⟩ := (hx.and ((h1.eventually (ball_mem_nhds _ (half_pos hε))).and
        (hz.eventually (ball_mem_nhds _ (half_pos hε))))).exists
      have h3 : dist (d (φ n) z) 0 < ε / 2 := hn1
      have h4 : dist (x n) z < ε / 2 := hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h3
      obtain ⟨w, hw, hw'⟩ := (infDist_lt_iff ⟨_, h0 _⟩).1 h3
      have h5 := hn.2.2 w hw
      rw [← dist_eq_norm] at h5
      have := dist_triangle w z (x n)
      rw [dist_comm w z, dist_comm z (x n)] at this
      linarith

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
/-- One member of the sequence is `(L, ε)`-good: on the disk of radius `L`, `G` is injective, and `G` and all `T_m`,
`m ≤ p`, are within `ε` of the identity. -/
structure Good (j : ℕ) (L ε : ℝ) : Prop where
  mult_ne : B.mult ≠ 0
  ell_ne : ell B j ≠ 0
  inj : InjOn (GG B j) (ball 0 L)
  G_near : ∀ x : ℂ, ‖x‖ ≤ L → ‖GG B j x - x‖ ≤ ε
  T_near : ∀ m ≤ p, ∀ x : ℂ, ‖x‖ ≤ L → ‖TT B j m x - x‖ ≤ ε

/-- A holomorphic function within `1/2` of the identity on a larger disk is injective. -/
lemma inj_of_near {F : ℂ → ℂ} (hF : Differentiable ℂ F) {L : ℝ} (h : ∀ x : ℂ, ‖x‖ ≤ L + 1 → ‖F x - x‖ ≤ 1 / 2) :
    InjOn F (ball 0 L) := by
  have h1 : ∀ x ∈ ball (0 : ℂ) L, ‖deriv (fun x => F x - x) x‖ ≤ 1 / 2 := fun x hx => by
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun x => F x - x) (c := x) (R := 1) one_pos
      ((hF.sub differentiable_id).diffContOnCl) (C := 1 / 2) fun w hw => h w (by
        rw [mem_ball_zero_iff] at hx
        rw [mem_sphere_iff_norm] at hw
        have := norm_add_le (w - x) x
        rw [sub_add_cancel] at this; linarith)
    simpa using this
  intro x hx y hy hxy
  have h2 := (convex_ball (0 : ℂ) L).norm_image_sub_le_of_norm_deriv_le (f := fun x => F x - x)
    (fun x _ => (hF x).sub differentiableAt_id) h1 hx hy
  have h3 : F y - y - (F x - x) = -(y - x) := by rw [hxy]; ring
  simp only [h3, norm_neg] at h2
  have h4 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

end one

/-- `F i → id` locally uniformly on the plane. -/
def ToId {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℂ, ‖x‖ ≤ R → ‖F i x - x‖ ≤ ε

lemma toId_of_idAt {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} (h : ∀ x, IdAt l F x) : ToId l F :=
  fun R ε hε => (IdAt.compact (isCompact_closedBall (0 : ℂ) R) (fun x _ => h x) hε).mono
    fun i hi x hx => hi x (by simpa using hx)

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- **(A.9)** and its consequence: if `G → id` locally uniformly, the members of the sequence are eventually good. -/
theorem eventually_good (h0 : ∀ᶠ n in l, (B n).mult ≠ 0 ∧ ell (B n) (j n) ≠ 0)
    (hG : ToId l fun n => GG (B n) (j n)) (L : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, Good (B n) (j n) L ε := by
  set L₁ := max L 1
  have hL₁ : 1 ≤ L₁ := le_max_right _ _
  set L₂ := max (2 * L₁ + 1) (10 * L₁ ^ 2 / ε)
  have hL₂ : 2 * L₁ + 1 ≤ L₂ := le_max_left _ _
  have hL₃ : 10 * L₁ ^ 2 / ε ≤ L₂ := le_max_right _ _
  filter_upwards [h0, hG (L₂ + 1) (1 / 2) (by norm_num), hG L ε hε] with n ⟨h1, h2⟩ h3 h4
  have h5 := inj_of_near (differentiable_GG (B n)) h3
  have hLL : L ≤ L₁ := le_max_left _ _
  refine ⟨h1, h2, h5.mono (ball_subset_ball (by linarith)), h4, fun m hm x hx => ?_⟩
  refine (TT_near (B n) h1 h2 hm (by linarith) h5 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hε] at hL₃
  have : ‖x‖ ^ 2 ≤ L₁ ^ 2 := by gcongr; linarith
  linarith

end seq

section good
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε : ℝ}

lemma Good.mono (g : Good B j L ε) {L' ε' : ℝ} (hL : L' ≤ L) (hε : ε ≤ ε') : Good B j L' ε' :=
  ⟨g.mult_ne, g.ell_ne, g.inj.mono (ball_subset_ball hL), fun x hx => (g.G_near x (hx.trans hL)).trans hε,
    fun m hm x hx => (g.T_near m hm x (hx.trans hL)).trans hε⟩

/-- `T_m` covers a slightly smaller disk. -/
lemma Good.surj (g : Good B j L ε) (hε : 0 < ε) {m : ℕ} (hm : m ≤ p) {y : ℂ} (hy : 2 * ‖y‖ + 3 * ε ≤ L) :
    ∃ x, TT B j m x = y ∧ ‖x - y‖ ≤ ε := by
  have hy0 := norm_nonneg y
  have hL : 0 < 2 * ‖y‖ + 3 * ε := by linarith
  have h1 : ball (TT B j m 0) ((2 * ‖y‖ + 2 * ε) / 2) ⊆ TT B j m '' closedBall 0 (2 * ‖y‖ + 3 * ε) := by
    refine (differentiable_TT B m).diffContOnCl.ball_subset_image_closedBall hL (fun z hz => ?_) ?_
    · rw [TT_zero, sub_zero]
      rw [mem_sphere_zero_iff_norm] at hz
      have h2 := g.T_near m hm z (by linarith)
      have h3 := norm_sub_norm_le z (TT B j m z)
      rw [norm_sub_rev] at h3; linarith
    · refine Eventually.frequently (f := 𝓝[≠] (0 : ℂ)) ?_ |>.filter_mono nhdsWithin_le_nhds
      have h2 : HasDerivAt (TT B j m) 1 0 := by
        have := (differentiable_TT B (j := j) m 0).hasDerivAt
        rwa [deriv_TT B g.mult_ne g.ell_ne] at this
      exact h2.eventually_ne one_ne_zero
  obtain ⟨x, hx, hxy⟩ := h1 (show y ∈ _ by rw [TT_zero, mem_ball_zero_iff]; linarith)
  refine ⟨x, hxy, ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  rw [norm_sub_rev, ← hxy]
  exact g.T_near m hm x (by linarith)

/-- A point near `b_0` that `f^m` maps into the cycle belongs to the cycle. -/
lemma Good.mem_pts (g : Good B j L ε) {m : ℕ} (hm : m ≤ p) {x : ℂ} (hx : ‖x‖ < L) (hx' : ‖x‖ + ε < L)
    (h : (f c)^[m] (Psi B j 0 x) ∈ pts B) : Psi B j 0 x ∈ pts B ∧ GG B j x = x := by
  obtain ⟨k, -, hk⟩ := exists_pt B h
  have h1 : Psi B j 0 (GG B j x) = pt B (k + (p - m)) := by
    rw [Psi_GG B g.mult_ne g.ell_ne, ← iter_pt, hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  have h2 : (f c)^[m] (Psi B j 0 (GG B j x)) = (f c)^[m] (Psi B j 0 x) := by
    rw [h1, iter_pt, show k + (p - m) + m = k + p by omega, pt_add_p, hk]
  have h3 : GG B j x = x := by
    refine TT_inj B g.mult_ne g.ell_ne hm g.inj ?_ (by simpa using hx) (by rw [TT, TT, h2])
    have := g.G_near x hx.le
    have h4 := norm_add_le (GG B j x - x) x
    rw [sub_add_cancel] at h4
    rw [mem_ball_zero_iff]; linarith
  rw [h3] at h1
  exact ⟨h1 ▸ pt_mem B _, h3⟩

end good

/-! ## 5. Lemma A.2(b) for one good member -/

section good
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε R : ℝ}

/-- `b_0, b_j` is a closest pair of `B`. -/
def Closest (B : Cycle c p) (j : ℕ) : Prop := ∀ i k, i ≠ k → ‖ell B j‖ ≤ ‖B.b i - B.b k‖

lemma Closest.sep (hcl : Closest B j) {z w : ℂ} (hz : z ∈ pts B) (hw : w ∈ pts B) (h : z ≠ w) :
    ‖ell B j‖ ≤ ‖z - w‖ := by
  obtain ⟨i, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := hw
  exact hcl i k fun hik => h (by rw [hik])

/-- Distinct marks have distance at least `1`. -/
lemma Closest.marks (hcl : Closest B j) (hj : ell B j ≠ 0) {z w : ℂ} (hz : z ∈ pts B) (hw : w ∈ pts B)
    (h : z ≠ w) : 1 ≤ ‖PsiI B j 0 z - PsiI B j 0 w‖ := by
  rw [PsiI_sub, lm_zero, norm_div, one_le_div (norm_pos_iff.2 hj)]
  exact hcl.sep hz hw h

lemma TT_mark (g : Good B j L ε) (m : ℕ) (w : ℂ) : TT B j m (PsiI B j 0 w) = PsiI B j m ((f c)^[m] w) := by
  rw [TT, Psi_PsiI B g.mult_ne g.ell_ne]

lemma iter_mem {w : ℂ} (hw : w ∈ pts B) (m : ℕ) : (f c)^[m] w ∈ pts B := by
  obtain ⟨k, -, rfl⟩ := exists_pt B hw
  rw [iter_pt]; exact pt_mem B _

/-- The points of `Ψ_m⁻¹(B)` in a disk are images under `T_m` of marks. -/
lemma Good.exists_mark (g : Good B j L ε) (hε : 0 < ε) {m : ℕ} (hm : m ≤ p) {z : ℂ} (hz : z ∈ pts B)
    (hR : 2 * ‖PsiI B j m z‖ + 3 * ε ≤ L) :
    ∃ w ∈ pts B, (f c)^[m] w = z ∧ GG B j (PsiI B j 0 w) = PsiI B j 0 w ∧ ‖PsiI B j 0 w - PsiI B j m z‖ ≤ ε := by
  obtain ⟨x, hx, hx'⟩ := g.surj hε hm hR
  have h1 : (f c)^[m] (Psi B j 0 x) = z := by
    rw [← Psi_TT B g.mult_ne g.ell_ne, hx, Psi_PsiI B g.mult_ne g.ell_ne]
  have h2 : ‖x‖ ≤ ‖PsiI B j m z‖ + ε := by
    have := norm_add_le (x - PsiI B j m z) (PsiI B j m z)
    rw [sub_add_cancel] at this; linarith
  have h0 := norm_nonneg (PsiI B j m z)
  obtain ⟨h3, h4⟩ := g.mem_pts hm (x := x) (by linarith) (by linarith) (h1 ▸ hz)
  refine ⟨_, h3, h1, ?_, ?_⟩ <;> rw [PsiI_Psi B g.mult_ne g.ell_ne]
  · exact h4
  · exact hx'

/-- Distinct points of `Ψ_m⁻¹(B)` in a disk have distance at least `1 - 2ε`. -/
lemma Good.sep (g : Good B j L ε) (hε : 0 < ε) (hcl : Closest B j) {m : ℕ} (hm : m ≤ p) {z w : ℂ}
    (hz : z ∈ pts B) (hw : w ∈ pts B) (hzw : z ≠ w)
    (hzR : 2 * ‖PsiI B j m z‖ + 3 * ε ≤ L) (hwR : 2 * ‖PsiI B j m w‖ + 3 * ε ≤ L) :
    1 - 2 * ε ≤ ‖PsiI B j m z - PsiI B j m w‖ := by
  obtain ⟨z', hz', rfl, -, h1⟩ := g.exists_mark hε hm hz hzR
  obtain ⟨w', hw', rfl, -, h2⟩ := g.exists_mark hε hm hw hwR
  have h3 := hcl.marks g.ell_ne hz' hw' fun h => hzw (by rw [h])
  set a := PsiI B j 0 z'
  set b := PsiI B j 0 w'
  set a' := PsiI B j m ((f c)^[m] z')
  set b' := PsiI B j m ((f c)^[m] w')
  have h4 : a - b = (a - a') + (a' - b') - (b - b') := by ring
  have h5 := norm_sub_le ((a - a') + (a' - b')) (b - b')
  have h6 := norm_add_le (a - a') (a' - b')
  rw [← h4] at h5; linarith

lemma norm_PsiI (m : ℕ) (z : ℂ) : ‖PsiI B j m z‖ = ‖z - pt B m‖ / ‖lm B j m‖ := norm_div _ _

lemma pt_add_ne (hj : ell B j ≠ 0) (m : ℕ) : pt B (m + j) ≠ pt B m := by
  intro h
  rw [pt, pt, Nat.cast_add] at h
  have h1 := B.inj h
  apply hj
  have h2 : (j : ZMod p) = 0 := by simpa using h1
  rw [ell, pt, pt, h2]; simp

/-- **Lemma A.2(b), first assertion** for one good member: `s_m / |ℓ_m|` is within `2ε` of `1`. -/
lemma Good.spacing (g : Good B j L ε) (hε : 0 < ε) (hcl : Closest B j) {m : ℕ} (hm : m ≤ p) (hL : 2 + 3 * ε ≤ L) :
    |sp B m / ‖lm B j m‖ - 1| ≤ 2 * ε := by
  have hl : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne g.ell_ne m)
  have hmem : pt B (m + j) ∈ pts B \ {pt B m} := ⟨pt_mem B _, pt_add_ne g.ell_ne m⟩
  have h1 : sp B m ≤ (1 + ε) * ‖lm B j m‖ := by
    refine (infDist_le_dist_of_mem hmem).trans ?_
    have h2 : TT B j m 1 = PsiI B j m (pt B (m + j)) := by
      rw [TT, Psi_one, iter_pt, add_comm]
    have h3 := g.T_near m hm 1 (by rw [norm_one]; linarith)
    have h4 := norm_add_le (TT B j m 1 - 1) 1
    rw [sub_add_cancel, norm_one, h2, norm_PsiI, ← h2, div_le_iff₀ hl] at h4
    rw [dist_comm, dist_eq_norm]
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  have h2 : (1 - 2 * ε) * ‖lm B j m‖ ≤ sp B m := by
    refine (le_infDist ⟨_, hmem⟩).2 fun z ⟨hz, hz'⟩ => ?_
    rw [dist_comm, dist_eq_norm, ← le_div_iff₀ hl, ← norm_PsiI (B := B) (j := j)]
    rcases le_total ‖PsiI B j m z‖ 1 with h | h
    · have := g.sep hε hcl hm hz (pt_mem B m) hz' (by linarith) (by rw [PsiI_pt, norm_zero]; linarith)
      rwa [PsiI_pt, sub_zero] at this
    · linarith
  rw [abs_le]
  constructor
  · have := (le_div_iff₀ hl).2 h2; linarith
  · have := (div_le_iff₀ hl).2 h1; linarith

/-- **Lemma A.2(b), second assertion** for one good member. The index `m + m'` is reduced modulo `p`. -/
lemma Good.step (g : Good B j L ε) (hε : 0 < ε) {m m' : ℕ} (hm : m < p) (hm' : m' ≤ p) {y : ℂ}
    (hy : 2 * ‖y‖ + 3 * ε ≤ L) : ‖PsiI B j ((m + m') % p) ((f c)^[m'] (Psi B j m y)) - y‖ ≤ 3 * ε := by
  obtain ⟨x, rfl, hx⟩ := g.surj hε hm.le hy
  set y := TT B j m x
  have hy0 := norm_nonneg y
  have hx1 : ‖x‖ ≤ ‖y‖ + ε := by
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this; linarith
  have h1 : (f c)^[m'] (Psi B j m y) = (f c)^[m' + m] (Psi B j 0 x) := by
    rw [Psi_TT B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]
  rw [h1]
  rcases lt_or_ge (m + m') p with h | h
  · rw [Nat.mod_eq_of_lt h, add_comm m' m]
    have h2 := g.T_near (m + m') h.le x (by linarith)
    have h3 := norm_add_le (TT B j (m + m') x - x) (x - y)
    rw [sub_add_sub_cancel] at h3
    exact h3.trans (by linarith)
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
    have hq' : q < p := by omega
    have h2 : (m + m') % p = q := by rw [hq, Nat.add_mod_left, Nat.mod_eq_of_lt hq']
    have h3 : (f c)^[m' + m] (Psi B j 0 x) = (f c)^[q] (Psi B j 0 (GG B j x)) := by
      rw [Psi_GG B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]; congr 1; omega
    rw [h2, h3]
    have h4 := g.G_near x (by linarith)
    have h5 : ‖GG B j x‖ ≤ ‖x‖ + ε := by
      have := norm_add_le (GG B j x - x) x
      rw [sub_add_cancel] at this; linarith
    have h6 := g.T_near q hq'.le (GG B j x) (by linarith)
    have h7 : TT B j q (GG B j x) - y = (TT B j q (GG B j x) - GG B j x) + (GG B j x - x) + (x - y) := by ring
    change ‖TT B j q (GG B j x) - y‖ ≤ _
    rw [h7]
    exact norm_add₃_le.trans (by linarith)

/-- **Lemma A.2(b), last assertion** for one good member: `f^{m'}` is univalent on `D(b_m, R s_m)`. -/
lemma Good.univalent (g : Good B j L ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hcl : Closest B j) {m m' : ℕ} (hm : m < p)
    (hm' : m' ≤ p) (hR : 0 ≤ R) (hL : 4 * R + 4 * ε + 2 ≤ L) :
    InjOn (f c)^[m'] (ball (pt B m) (R * sp B m)) := by
  have hl : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne g.ell_ne m)
  have hs : sp B m ≤ 2 * ‖lm B j m‖ := by
    have := (abs_le.1 (g.spacing hε hcl hm.le (by linarith))).2
    have h2 : sp B m / ‖lm B j m‖ ≤ 2 := by linarith
    exact (div_le_iff₀ hl).1 h2
  have key : ∀ z ∈ ball (pt B m) (R * sp B m), ∃ x, (f c)^[m] (Psi B j 0 x) = z ∧ ‖x‖ + ε < L := fun z hz => by
    have h1 : ‖PsiI B j m z‖ ≤ 2 * R := by
      rw [norm_PsiI, div_le_iff₀ hl]
      rw [mem_ball_iff_norm] at hz
      nlinarith
    obtain ⟨x, hx, hx'⟩ := g.surj hε hm.le (y := PsiI B j m z) (by linarith)
    refine ⟨x, by rw [← Psi_TT B g.mult_ne g.ell_ne, hx, Psi_PsiI B g.mult_ne g.ell_ne], ?_⟩
    have := norm_add_le (x - PsiI B j m z) (PsiI B j m z)
    rw [sub_add_cancel] at this; linarith
  intro z hz w hw hzw
  obtain ⟨x, rfl, hx⟩ := key z hz
  obtain ⟨y, rfl, hy⟩ := key w hw
  suffices x = y by rw [this]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hzw
  have hxL : x ∈ ball (0 : ℂ) L := by rw [mem_ball_zero_iff]; linarith
  have hyL : y ∈ ball (0 : ℂ) L := by rw [mem_ball_zero_iff]; linarith
  have hGm : ∀ u : ℂ, ‖u‖ + ε < L → GG B j u ∈ ball (0 : ℂ) L := fun u hu => by
    have h1 := g.G_near u (by linarith)
    have := norm_add_le (GG B j u - u) u
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith
  rcases le_total (m' + m) p with h | h
  · exact TT_inj B g.mult_ne g.ell_ne h g.inj hxL hyL (by rw [TT, TT, hzw])
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
    have h3 : ∀ u, (f c)^[m' + m] (Psi B j 0 u) = (f c)^[q] (Psi B j 0 (GG B j u)) := fun u => by
      rw [Psi_GG B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]; congr 1; omega
    rw [h3, h3] at hzw
    exact g.inj hxL hyL (TT_inj B g.mult_ne g.ell_ne (show q ≤ p by omega) g.inj (hGm x hx) (hGm y hy)
      (by rw [TT, TT, hzw]))

end good

/-! ## 6. Lemma A.2(c): symmetric sets of marks -/

lemma LocConv.mem {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S)
    (hS : IsClosed S) {x : ι → ℂ} {a : ℂ} (hx : ∀ᶠ n in l, x n ∈ A n) (hxa : Tendsto x l (𝓝 a)) : a ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, h1, h2, h3⟩ := (hx.and ((hxa.eventually (ball_mem_nhds a (show 0 < min (ε / 2) 1 by positivity))).and
    (h (‖a‖ + 1) (ε / 3) (by positivity)))).exists
  have h2' : dist (x n) a < min (ε / 2) 1 := h2
  have h4 : ‖x n‖ ≤ ‖a‖ + 1 := by
    have := norm_add_le (x n - a) a
    rw [sub_add_cancel, ← dist_eq_norm] at this
    linarith [h2'.trans_le (min_le_right _ _)]
  obtain ⟨y, hy, hxy⟩ := h3.1 _ h1 h4
  rw [← dist_eq_norm] at hxy
  refine ⟨y, hy, ?_⟩
  have := dist_triangle a (x n) y
  rw [dist_comm a (x n)] at this
  linarith [h2'.trans_le (min_le_left _ _)]

lemma LocConv.exists_tendsto {ι : Type*} {l : Filter ι} {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S)
    (hf : ∀ n, (A n).Finite) (hne : ∀ n, (A n).Nonempty) {a : ℂ} (ha : a ∈ S) :
    ∃ x : ι → ℂ, (∀ n, x n ∈ A n) ∧ Tendsto x l (𝓝 a) := by
  have := fun n => (hf n).isCompact.exists_isMinOn (hne n) (f := fun x => ‖x - a‖) (by fun_prop)
  choose x hx hm using this
  refine ⟨x, hx, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ‖a‖ (ε / 2) (by positivity)] with n hn
  obtain ⟨y, hy, hya⟩ := hn.2 a ha le_rfl
  rw [dist_eq_norm]
  exact ((hm n hy).trans hya).trans_lt (by linarith)

/-- The number `η_a` with `g_a(x) = a + η_a x`, read off from the limit set `S`: `1` if `S` is infinite, and
`1 - N a / Σ` if `S` is finite with `N` points of sum `Σ` (so that `g_a` is the rotation about the mean of `S`). -/
noncomputable def etaOf (S : Set ℂ) (a : ℂ) : ℂ := by
  classical
  exact if h : S.Finite then 1 - h.toFinset.card * a / ∑ b ∈ h.toFinset, b else 1

/-- The algebra of Lemma A.2(c). `S` is a set with mutual distances at least `1` that contains `0` and `1`, and the
maps `g_a(x) = a + η_a x`, `a ∈ S`, commute at `0` and map `S` onto itself. -/
structure Sym (S : Set ℂ) (η : ℂ → ℂ) : Prop where
  zero : (0 : ℂ) ∈ S
  one : (1 : ℂ) ∈ S
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖
  norm : ∀ a ∈ S, ‖η a‖ = 1
  comm : ∀ a ∈ S, ∀ b ∈ S, a + η a * b = b + η b * a
  maps : ∀ a ∈ S, ∀ b ∈ S, a + η a * b ∈ S
  surj : ∀ a ∈ S, ∀ b ∈ S, (b - a) / η a ∈ S

lemma finite_of_sep {S : Set ℂ} (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖) {R : ℝ} (hR : ∀ a ∈ S, ‖a‖ ≤ R) :
    S.Finite := by
  have h1 : TotallyBounded S := (isCompact_closedBall (0 : ℂ) R).totallyBounded.subset fun a ha => by
    simpa using hR a ha
  obtain ⟨t, -, htf, ht⟩ := Metric.finite_approx_of_totallyBounded h1 (1 / 2) (by norm_num)
  have h2 : ∀ a ∈ S, ∃ y ∈ t, dist a y < 1 / 2 := fun a ha => by simpa using ht ha
  choose! y hy hy' using h2
  refine Set.Finite.of_injOn (f := y) (fun a ha => hy a ha) (fun a ha b hb hab => ?_) htf
  by_contra hne
  have h3 := hs a ha b hb hne
  rw [← dist_eq_norm] at h3
  have h4 := dist_triangle_right a b (y a)
  have h5 := hy' a ha
  have h6 := hy' b hb
  rw [← hab] at h6; linarith

namespace Sym
variable {S : Set ℂ} {η : ℂ → ℂ} (s : Sym S η)
include s

lemma ne {a : ℂ} (ha : a ∈ S) : η a ≠ 0 := norm_pos_iff.1 (by rw [s.norm a ha]; exact one_pos)

lemma center {b : ℂ} (hb : b ∈ S) (h : η b ≠ 1) {a : ℂ} (ha : a ∈ S) : a = b / (1 - η b) * (1 - η a) := by
  have h1 : 1 - η b ≠ 0 := sub_ne_zero.2 h.symm
  have := s.comm a ha b hb
  field_simp
  linear_combination this

lemma finite_of_rotation {b : ℂ} (hb : b ∈ S) (h : η b ≠ 1) : S.Finite :=
  finite_of_sep s.sep (R := ‖b / (1 - η b)‖ * 2) fun a ha => by
    rw [s.center hb h ha, norm_mul]
    gcongr
    have := norm_sub_le 1 (η a)
    rw [norm_one, s.norm a ha] at this; linarith

/-- If `S` is infinite, every `g_a` is a translation. -/
theorem translation (h : S.Infinite) {a : ℂ} (ha : a ∈ S) : η a = 1 := by
  by_contra h1
  exact h (s.finite_of_rotation ha h1)

lemma not_all (h : S.Finite) : ∃ b ∈ S, η b ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, (n : ℂ) ∈ S := fun n => by
    induction n with
    | zero => simpa using s.zero
    | succ n ih =>
      have := s.maps 1 s.one n ih
      rw [hcon 1 s.one, one_mul, add_comm] at this
      simpa using this
  exact (Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective)
    (h.subset (by rintro _ ⟨n, rfl⟩; exact this n))

/-- `η` is determined by `S`. -/
theorem eta_eq {a : ℂ} (ha : a ∈ S) : η a = etaOf S a := by
  classical
  unfold etaOf
  split_ifs with h
  swap; · exact s.translation h ha
  set T := h.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ S := fun x => h.mem_toFinset
  have key : ∀ a ∈ S, ∑ b ∈ T, b = T.card * a + η a * ∑ b ∈ T, b := fun a ha => by
    have h1 : ∑ b ∈ T, b = ∑ b ∈ T, (a + η a * b) := by
      refine Finset.sum_bij' (fun b _ => (b - a) / η a) (fun b _ => a + η a * b) ?_ ?_ ?_ ?_ ?_
      · exact fun b hb => (hT _).2 (s.surj a ha b ((hT _).1 hb))
      · exact fun b hb => (hT _).2 (s.maps a ha b ((hT _).1 hb))
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  have hN : (T.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, (hT 0).2 s.zero⟩).ne'
  have h0 : ∑ b ∈ T, b ≠ 0 := fun h0 => by
    have := key 1 s.one
    rw [h0, mul_zero, mul_one, add_zero] at this
    exact hN this.symm
  have := key a ha
  field_simp
  linear_combination -this

/-- **The finite case**: `S` is a regular polygon with center `x₀` (the points `x₀ - ω x₀` with `ω^N = 1`,
`N = #S`), and every `g_a` is a rotation about `x₀`; it takes `0` to `a`. -/
theorem polygon (h : S.Finite) : ∃ x₀ : ℂ, x₀ ≠ 0 ∧ (∀ a ∈ S, a + η a * x₀ = x₀) ∧
    S = {z | ∃ ω : ℂ, ω ^ S.ncard = 1 ∧ z = x₀ - ω * x₀} := by
  classical
  obtain ⟨b, hb, hb1⟩ := s.not_all h
  have h1 : 1 - η b ≠ 0 := sub_ne_zero.2 hb1.symm
  set x₀ := b / (1 - η b)
  have hc : ∀ a ∈ S, a = x₀ * (1 - η a) := fun a ha => s.center hb hb1 ha
  have hx₀ : x₀ ≠ 0 := fun h0 => by
    have := hc 1 s.one; rw [h0, zero_mul] at this; exact one_ne_zero this
  refine ⟨x₀, hx₀, fun a ha => by linear_combination hc a ha, ?_⟩
  set T := h.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ S := fun x => h.mem_toFinset
  have hcard : S.ncard = T.card := Set.ncard_eq_toFinset_card S h
  have hinj : InjOn η S := fun a ha a' ha' he => by rw [hc a ha, hc a' ha', he]
  have hmul : ∀ a ∈ S, ∀ d ∈ S, η (a + η a * d) = η a * η d := fun a ha d hd => by
    have h2 := hc _ (s.maps a ha d hd)
    have h3 : x₀ * (η (a + η a * d) - η a * η d) = 0 := by
      linear_combination h2 - hc a ha - η a * hc d hd
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hx₀)
  have hpow : ∀ a ∈ S, η a ^ S.ncard = 1 := fun a ha => by
    have h2 : ∏ d ∈ T, η d = ∏ d ∈ T, (η a * η d) := by
      refine Finset.prod_bij' (fun d _ => (d - a) / η a) (fun d _ => a + η a * d) ?_ ?_ ?_ ?_ ?_
      · exact fun b hb => (hT _).2 (s.surj a ha b ((hT _).1 hb))
      · exact fun b hb => (hT _).2 (s.maps a ha b ((hT _).1 hb))
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
      · intro d hd
        rw [← hmul a ha _ (s.surj a ha d ((hT _).1 hd))]
        congr 1; have := s.ne ha; field_simp; ring
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h2
    have h3 : ∏ d ∈ T, η d ≠ 0 := Finset.prod_ne_zero_iff.2 fun d hd => s.ne ((hT d).1 hd)
    rw [hcard]
    exact mul_right_cancel₀ h3 (by rw [one_mul]; exact h2.symm)
  have hpos : 0 < S.ncard := by rw [hcard]; exact Finset.card_pos.2 ⟨0, (hT 0).2 s.zero⟩
  have hsub : T.image η ⊆ Polynomial.nthRootsFinset S.ncard (1 : ℂ) := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    exact (Polynomial.mem_nthRootsFinset hpos 1).2 (hpow a ((hT a).1 ha))
  have heq : T.image η = Polynomial.nthRootsFinset S.ncard (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj ((hT a).1 ha) ((hT b).1 hb) hab), ← hcard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  ext z
  constructor
  · intro hz
    exact ⟨η z, hpow z hz, by linear_combination hc z hz⟩
  · rintro ⟨ω, hω, rfl⟩
    have h2 : ω ∈ T.image η := heq ▸ (Polynomial.mem_nthRootsFinset hpos 1).2 hω
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
    have := hc a ((hT a).1 ha)
    rw [show x₀ - η a * x₀ = a by linear_combination -this]
    exact (hT a).1 ha

end Sym

/-! ## 7. Lemma A.2(c) along a sequence -/

/-- `F i → g` locally uniformly on the plane. -/
def ToFun {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℂ, ‖x‖ ≤ R → ‖F i x - g x‖ ≤ ε

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε R : ℝ}

/-- `Ψ⁻¹ ∘ f^m ∘ Ψ = Ψ⁻¹(b_m) + (ℓ_m/ℓ) T_m`. -/
lemma partial_eq (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) :
    PsiI B j 0 ((f c)^[m] (Psi B j 0 x)) = PsiI B j 0 (pt B m) + Dm B m * TT B j m x := by
  rw [← Psi_TT B hμ hj m x, Psi, PsiI, PsiI, lm_zero, lm]
  field_simp; ring

/-- If the mark of `b_m` is bounded, `|ℓ_m/ℓ|` is close to `1`. -/
lemma Good.ratio (g : Good B j L ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hcl : Closest B j) {m : ℕ} (hm : m ≤ p)
    (hR : ‖PsiI B j 0 (pt B m)‖ ≤ R) (hL : 4 * R + 10 ≤ L) :
    1 - 2 * ε ≤ ‖Dm B m‖⁻¹ ∧ ‖Dm B m‖⁻¹ ≤ 1 + 2 * ε := by
  have hR0 := (norm_nonneg _).trans hR
  have hl : 0 < ‖ell B j‖ := norm_pos_iff.2 g.ell_ne
  have hD : 0 < ‖Dm B m‖ := norm_pos_iff.2 (Dm_ne B g.mult_ne m)
  have hlm : ‖lm B j m‖ = ‖ell B j‖ * ‖Dm B m‖ := norm_mul _ _
  have hlm0 : 0 < ‖lm B j m‖ := by rw [hlm]; positivity
  have hinv : ‖Dm B m‖⁻¹ = ‖ell B j‖ / ‖lm B j m‖ := by rw [hlm]; field_simp
  have h1 : ‖ell B j‖ ≤ sp B m := by
    have hmem : pt B (m + j) ∈ pts B \ {pt B m} := ⟨pt_mem B _, pt_add_ne g.ell_ne m⟩
    refine (le_infDist ⟨_, hmem⟩).2 fun z ⟨hz, hz'⟩ => ?_
    rw [dist_comm, dist_eq_norm]
    exact hcl.sep hz (pt_mem B m) hz'
  have h2 : ‖Dm B m‖⁻¹ ≤ 1 + 2 * ε := by
    have h3 := (abs_le.1 (g.spacing hε hcl hm (by linarith))).2
    rw [hinv]
    have : ‖ell B j‖ / ‖lm B j m‖ ≤ sp B m / ‖lm B j m‖ := by gcongr
    linarith
  refine ⟨?_, h2⟩
  have h4 : ‖PsiI B j m (pt B 0)‖ ≤ 2 * R := by
    have : ‖PsiI B j m (pt B 0)‖ = ‖PsiI B j 0 (pt B m)‖ * ‖Dm B m‖⁻¹ := by
      rw [norm_PsiI, norm_PsiI, lm_zero, hlm, norm_sub_rev]; field_simp
    rw [this]
    have : ‖Dm B m‖⁻¹ ≤ 2 := by linarith
    calc _ ≤ R * 2 := by gcongr
      _ = _ := by ring
  have h5 : PsiI B j m (pt B 0) - PsiI B j m (pt B j) = -(ell B j / lm B j m) := by
    rw [PsiI_sub, ell]; ring
  have h6 : ‖PsiI B j m (pt B 0) - PsiI B j m (pt B j)‖ = ‖Dm B m‖⁻¹ := by
    rw [h5, norm_neg, norm_div, hinv]
  have h7 : ‖PsiI B j m (pt B j)‖ ≤ 2 * R + 2 := by
    have := norm_sub_le (PsiI B j m (pt B 0)) (PsiI B j m (pt B 0) - PsiI B j m (pt B j))
    rw [sub_sub_cancel, h6] at this; linarith
  rw [← h6]
  exact g.sep hε hcl hm (pt_mem B 0) (pt_mem B j) (fun h => g.ell_ne (by rw [ell, h, sub_self]))
    (by linarith) (by linarith)

end one

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- The marks `Ψ⁻¹(B)`. -/
noncomputable def marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m : ℕ) : Set ℂ := PsiI B j m '' pts B

/-- The hypotheses under which (c) is proved: all disks are eventually good, `b_0, b_j` is a closest pair, and the
marks converge to `S`. -/
structure Lim (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) (S : Set ℂ) : Prop where
  good : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in l, Good (B n) (j n) L ε
  closest : ∀ n, Closest (B n) (j n)
  closed : IsClosed S
  conv : LocConv l (fun n => marks (B n) (j n) 0) S

lemma Lim.mono {S : Set ℂ} (h : Lim l B j S) {l' : Filter ι} (hl : l' ≤ l) : Lim l' B j S :=
  ⟨fun L ε hε => hl (h.good L ε hε), h.closest, h.closed, fun R ε hε => hl (h.conv R ε hε)⟩

lemma marks_finite {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m : ℕ) : (marks B j m).Finite :=
  (pts_finite B).image _

lemma pt_mem_marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m k : ℕ) : PsiI B j m (pt B k) ∈ marks B j m :=
  mem_image_of_mem _ (pt_mem B k)

/-- For every `a` in the limit set there are indices `m(a)`. -/
lemma Lim.exists_index {S : Set ℂ} (h : Lim l B j S) {a : ℂ} (ha : a ∈ S) :
    ∃ m : ι → ℕ, (∀ n, m n < p n) ∧ Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a) := by
  obtain ⟨x, hx, hxa⟩ := h.conv.exists_tendsto (fun _ => marks_finite _ _ _) (fun _ => ⟨_, pt_mem_marks _ _ _ 0⟩) ha
  have : ∀ n, ∃ m < p n, PsiI (B n) (j n) 0 (pt (B n) m) = x n := fun n => by
    obtain ⟨z, hz, hzx⟩ := hx n
    obtain ⟨m, hm, rfl⟩ := exists_pt (B n) hz
    exact ⟨m, hm, hzx⟩
  choose m hm hmx using this
  exact ⟨m, hm, by simpa only [hmx] using hxa⟩

lemma Lim.sep [l.NeBot] {S : Set ℂ} (h : Lim l B j S) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    1 ≤ ‖a - b‖ := by
  obtain ⟨m, hm, hma⟩ := h.exists_index ha
  obtain ⟨k, hk, hkb⟩ := h.exists_index hb
  refine ge_of_tendsto (hma.sub hkb).norm ?_
  have h1 := (hma.sub hkb).eventually_ne (sub_ne_zero.2 hab)
  filter_upwards [h1, h.good 1 1 one_pos] with n hn g
  exact (h.closest n).marks g.ell_ne (pt_mem _ _) (pt_mem _ _) fun he => hn (by rw [he, sub_self])

lemma Lim.zero_mem [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : (0 : ℂ) ∈ S :=
  h.conv.mem h.closed (x := fun n => PsiI (B n) (j n) 0 (pt (B n) 0)) (Eventually.of_forall fun _ => pt_mem_marks _ _ _ 0)
    (by simp only [PsiI_pt]; exact tendsto_const_nhds)

lemma PsiI_ptj {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} (hj : ell B j ≠ 0) : PsiI B j 0 (pt B j) = 1 := by
  rw [PsiI, lm_zero, ell]; exact div_self hj

lemma Lim.one_mem [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : (1 : ℂ) ∈ S :=
  h.conv.mem h.closed (x := fun n => PsiI (B n) (j n) 0 (pt (B n) (j n)))
    (Eventually.of_forall fun _ => pt_mem_marks _ _ _ _)
    (tendsto_const_nhds.congr' ((h.good 1 1 one_pos).mono fun n g => (PsiI_ptj g.ell_ne).symm))

/-- `|(f^m)'(b_0)| → 1` if the marks of `b_m` stay bounded. -/
lemma Lim.norm_Dm {S : Set ℂ} (h : Lim l B j S) {m : ι → ℕ} (hm : ∀ᶠ n in l, m n ≤ p n) {R : ℝ}
    (hR : ∀ᶠ n in l, ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ R) : Tendsto (fun n => ‖Dm (B n) (m n)‖) l (𝓝 1) := by
  suffices H : Tendsto (fun n => ‖Dm (B n) (m n)‖⁻¹) l (𝓝 1) by simpa using H.inv₀ one_ne_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := min (ε / 4) (1 / 4)
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ ε / 4 := min_le_left _ _
  filter_upwards [h.good (4 * R + 10) ε' h0, hm, hR] with n g hn hRn
  have := g.ratio h0 (min_le_right _ _) (h.closest n) hn hRn le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [this.1, this.2]

/-- The partial returns converge once their derivatives at `0` do. -/
lemma Lim.toFun {S : Set ℂ} (h : Lim l B j S) {m : ι → ℕ} (hm : ∀ᶠ n in l, m n ≤ p n) {a η : ℂ}
    (ha : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a))
    (hη : Tendsto (fun n => Dm (B n) (m n)) l (𝓝 η)) :
    ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))) (fun x => a + η * x) := by
  intro R ε hε
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hq : 0 < ε / (3 * (R' + 1)) := by positivity
  have hq2 : 0 < ε / (3 * (‖η‖ + 1)) := by positivity
  filter_upwards [h.good R' _ hq2, hm, ha.eventually (ball_mem_nhds _ (show 0 < ε / 3 by positivity)),
    hη.eventually (ball_mem_nhds _ hq), hη.eventually (ball_mem_nhds _ one_pos)] with n g hn h1 h2 h3 x hx
  have h1 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < ε / 3 := by rw [← dist_eq_norm]; exact h1
  have h2 : ‖Dm (B n) (m n) - η‖ < ε / (3 * (R' + 1)) := by rw [← dist_eq_norm]; exact h2
  have h3 : ‖Dm (B n) (m n) - η‖ < 1 := by rw [← dist_eq_norm]; exact h3
  have hxR : ‖x‖ ≤ R' := hx.trans (le_max_left _ _)
  have h4 := g.T_near (m n) hn x hxR
  have h5 : ‖Dm (B n) (m n)‖ ≤ ‖η‖ + 1 := by
    have := norm_add_le (Dm (B n) (m n) - η) η
    rw [sub_add_cancel] at this; linarith
  rw [partial_eq g.mult_ne g.ell_ne]
  have h6 : PsiI (B n) (j n) 0 (pt (B n) (m n)) + Dm (B n) (m n) * TT (B n) (j n) (m n) x - (a + η * x) =
      (PsiI (B n) (j n) 0 (pt (B n) (m n)) - a) + Dm (B n) (m n) * (TT (B n) (j n) (m n) x - x) +
        (Dm (B n) (m n) - η) * x := by ring
  rw [h6]
  have h7 : ‖Dm (B n) (m n) * (TT (B n) (j n) (m n) x - x)‖ ≤ ε / 3 := by
    rw [norm_mul]
    calc _ ≤ (‖η‖ + 1) * (ε / (3 * (‖η‖ + 1))) := by gcongr
      _ = ε / 3 := by field_simp
  have h8 : ‖(Dm (B n) (m n) - η) * x‖ ≤ ε / 3 := by
    rw [norm_mul]
    calc _ ≤ ε / (3 * (R' + 1)) * (R' + 1) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  exact norm_add₃_le.trans (by linarith)

lemma ToFun.tendsto {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ToFun l F g) (hg : Continuous g) {x : ι → ℂ} {a : ℂ}
    (hx : Tendsto x l (𝓝 a)) : Tendsto (fun n => F n (x n)) l (𝓝 (g a)) := by
  have h1 : Tendsto (fun n => g (x n)) l (𝓝 (g a)) := (hg.tendsto a).comp hx
  have h2 : Tendsto (fun n => F n (x n) - g (x n)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h (‖a‖ + 1) (ε / 2) (by positivity), hx.eventually (ball_mem_nhds a one_pos)] with n h3 h4
    have h4 : dist (x n) a < 1 := h4
    rw [dist_zero_right]
    refine (h3 _ ?_).trans_lt (by linarith)
    have := norm_add_le (x n - a) a
    rw [sub_add_cancel, ← dist_eq_norm] at this; linarith
  simpa using h2.add h1

/-- Along an ultrafilter the derivatives converge, and the limits have the algebraic structure `Sym`. -/
theorem Lim.sym {𝒰 : Ultrafilter ι} {S : Set ℂ} (h : Lim (𝒰 : Filter ι) B j S) :
    ∃ η : ℂ → ℂ, Sym S η ∧ ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in 𝒰, m n < p n) →
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) → Tendsto (fun n => Dm (B n) (m n)) 𝒰 (𝓝 (η a)) := by
  have h1 : ∀ a ∈ S, ∃ m : ι → ℕ, (∀ n, m n < p n) ∧
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := fun a ha => h.exists_index ha
  choose! m hm hma using h1
  have hb : ∀ a, ∀ k : ι → ℕ, Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (k n))) 𝒰 (𝓝 a) →
      ∀ᶠ n in 𝒰, ‖PsiI (B n) (j n) 0 (pt (B n) (k n))‖ ≤ ‖a‖ + 1 := fun a k hk =>
    (hk.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hn.le
  have h2 : ∀ a ∈ S, ∃ η, Tendsto (fun n => Dm (B n) (m a n)) 𝒰 (𝓝 η) ∧ ‖η‖ = 1 := fun a ha => by
    have h3 := h.norm_Dm (m := m a) (Eventually.of_forall fun n => (hm a ha n).le) (hb a _ (hma a ha))
    obtain ⟨η, hη, -⟩ := exists_lim (𝒰 := 𝒰) (B := 2) (h3.eventually_le_const one_lt_two)
    exact ⟨η, hη, tendsto_nhds_unique hη.norm h3⟩
  choose! η hη hη1 using h2
  have hW : ∀ a ∈ S, ToFun 𝒰 (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m a n] (Psi (B n) (j n) 0 x)))
      (fun x => a + η a * x) := fun a ha =>
    h.toFun (Eventually.of_forall fun n => (hm a ha n).le) (hma a ha) (hη a ha)
  have hsum : ∀ a ∈ S, ∀ b ∈ S, Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m b n + m a n))) 𝒰 (𝓝 (a + η a * b)) :=
    fun a ha b hb => by
      refine ((hW a ha).tendsto (by fun_prop) (hma b hb)).congr' ?_
      filter_upwards [h.good 1 1 one_pos] with n g
      rw [Psi_PsiI _ g.mult_ne g.ell_ne, iter_pt]
  have hne : ∀ a ∈ S, η a ≠ 0 := fun a ha => norm_pos_iff.1 (by rw [hη1 a ha]; exact one_pos)
  refine ⟨η, ⟨h.zero_mem, h.one_mem, fun a ha b hb => h.sep ha hb, hη1, fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩, fun a ha k hk hka => ?_⟩
  · have := hsum b hb a ha
    simp only [add_comm (m a _)] at this
    exact tendsto_nhds_unique (hsum a ha b hb) this
  · exact h.conv.mem h.closed (Eventually.of_forall fun n => pt_mem_marks _ _ _ _) (hsum a ha b hb)
  · -- the point of the cycle that `f^{m(a)}` maps to `b_{m(b)}`
    have h3 : Tendsto (fun n => PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) 𝒰 (𝓝 ((b - a) / η a)) := by
      refine (((hma b hb).sub (hma a ha)).div (hη a ha) (hne a ha)).congr' ?_
      filter_upwards [h.good 1 1 one_pos] with n g
      have h4 := Dm_ne (B n) g.mult_ne (m a n)
      have h5 := g.ell_ne
      rw [Pi.div_apply, PsiI_sub, lm_zero, PsiI, lm]; field_simp
    have h4 : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x ∈ marks (B n) (j n) 0,
        ‖x - PsiI (B n) (j n) (m a n) (pt (B n) (m b n))‖ ≤ ε := fun ε hε => by
      filter_upwards [h.good (2 * (‖(b - a) / η a‖ + 1) + 3 * ε) ε hε,
        h3.norm.eventually_lt_const (lt_add_one _)] with n g h5
      obtain ⟨w, hw, -, -, h6⟩ := g.exists_mark hε (hm a ha n).le (pt_mem (B n) (m b n)) (by linarith)
      exact ⟨_, mem_image_of_mem _ hw, h6⟩
    rw [← h.closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, ⟨x, hx, h5⟩, h6, h7⟩ := ((h4 (min (ε / 4) 1) (by positivity)).and ((h3.eventually (ball_mem_nhds _
      (show 0 < min (ε / 4) 1 by positivity))).and (h.conv (‖(b - a) / η a‖ + 2) (ε / 4) (by positivity)))).exists
    have h6 : dist (PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) ((b - a) / η a) < min (ε / 4) 1 := h6
    rw [← dist_eq_norm] at h5
    have h8 := dist_triangle x (PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) ((b - a) / η a)
    have h9 := min_le_left (ε / 4) 1
    have h10 := min_le_right (ε / 4) 1
    obtain ⟨y, hy, hxy⟩ := h7.1 x hx (by
      have := norm_add_le (x - (b - a) / η a) ((b - a) / η a)
      rw [sub_add_cancel, ← dist_eq_norm] at this; linarith)
    rw [← dist_eq_norm] at hxy
    refine ⟨y, hy, ?_⟩
    have := dist_triangle_left ((b - a) / η a) y x
    linarith
  · refine (hη a ha).congr' ?_
    have h3 := ((hma a ha).sub hka).norm
    rw [sub_self, norm_zero] at h3
    filter_upwards [h3.eventually_lt_const one_pos, hk, h.good 1 1 one_pos] with n h4 h5 g
    by_cases he : pt (B n) (m a n) = pt (B n) (k n)
    · rw [pt_inj (B n) (hm a ha n) h5 he]
    · exact absurd h4 (not_lt.2 ((h.closest n).marks g.ell_ne (pt_mem _ _) (pt_mem _ _) he))

end seq

/-! ## 8. The conclusions of Lemma A.2 -/

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- **Lemma A.2(b)**, as a property of the sequence. The index `m + m'` is reduced modulo `p`. -/
structure PartB (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) : Prop where
  /-- `|ℓ_m| / s_m → 1` uniformly in `m`. -/
  spacing : ∀ ε > 0, ∀ᶠ n in l, ∀ m < p n, |‖lm (B n) (j n) m‖ / sp (B n) m - 1| ≤ ε
  /-- `Ψ_{m+m'}⁻¹ ∘ f^{m'} ∘ Ψ_m → id` locally uniformly on the plane, uniformly in `m` and `m'`. -/
  toId : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ m < p n, ∀ m', 1 ≤ m' → m' ≤ p n → ∀ x : ℂ, ‖x‖ ≤ R →
    ‖PsiI (B n) (j n) ((m + m') % p n) ((f (c n))^[m'] (Psi (B n) (j n) m x)) - x‖ ≤ ε
  /-- `f^{m'}` is univalent on `D(b_m, R s_m)`. -/
  univalent : ∀ R : ℝ, ∀ᶠ n in l, ∀ m < p n, ∀ m', 1 ≤ m' → m' ≤ p n →
    InjOn (f (c n))^[m'] (ball (pt (B n) m) (R * sp (B n) m))

theorem partB (hg : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in l, Good (B n) (j n) L ε) (hcl : ∀ n, Closest (B n) (j n)) :
    PartB l B j where
  spacing ε hε := by
    set ε' := min (ε / 4) (1 / 4)
    have h0 : 0 < ε' := by positivity
    have h1 : ε' ≤ ε / 4 := min_le_left _ _
    have h2 : ε' ≤ 1 / 4 := min_le_right _ _
    filter_upwards [hg 3 ε' h0] with n g m hm
    have h3 := abs_le.1 (g.spacing h0 (hcl n) hm.le (by linarith))
    have hl : 0 < ‖lm (B n) (j n) m‖ := norm_pos_iff.2 (lm_ne _ g.mult_ne g.ell_ne m)
    set q := sp (B n) m / ‖lm (B n) (j n) m‖ with hq
    have hq0 : 1 / 2 ≤ q := by linarith [h3.1]
    have h4 : ‖lm (B n) (j n) m‖ / sp (B n) m = q⁻¹ := by rw [hq, inv_div]
    have hq1 : 0 < q := by linarith
    have h5 : q⁻¹ - 1 = (1 - q) / q := by field_simp
    rw [h4, h5, abs_div, abs_of_pos hq1, div_le_iff₀ hq1, abs_sub_comm]
    have := abs_le.2 h3
    nlinarith
  toId R ε hε := by
    filter_upwards [hg (2 * R + 3 * (ε / 3)) (ε / 3) (by positivity)] with n g m hm m' _ hm' x hx
    exact (g.step (by positivity) hm hm' (by linarith)).trans (by linarith)
  univalent R := by
    filter_upwards [hg (4 * max R 0 + 4 * (1 / 4) + 2) (1 / 4) (by norm_num)] with n g m hm m' _ hm'
    exact (g.univalent (by norm_num) le_rfl (hcl n) hm hm' (le_max_right R 0) le_rfl).mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right (le_max_left _ _) infDist_nonneg))

/-- **Lemma A.2(c)**, as a property of a (sub)sequence and the limit set `S = B_*`, with `g_a(x) = a + η_a x`. -/
structure PartC (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) (S : Set ℂ) (η : ℂ → ℂ) : Prop where
  closed : IsClosed S
  zero : (0 : ℂ) ∈ S
  one : (1 : ℂ) ∈ S
  /-- mutual distances at least `1`; in particular `S` is discrete -/
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖
  /-- `Ψ_m⁻¹(B) → S` locally, uniformly in `m` -/
  conv : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ m < p n,
    (∀ x ∈ PsiI (B n) (j n) m '' pts (B n), ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε) ∧
      ∀ y ∈ S, ‖y‖ ≤ R → ∃ x ∈ PsiI (B n) (j n) m '' pts (B n), ‖x - y‖ ≤ ε
  /-- the index `m(a)` -/
  index : ∀ a ∈ S, ∀ᶠ n in l, ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2
  norm : ∀ a ∈ S, ‖η a‖ = 1
  /-- `Ψ⁻¹ ∘ f^{m(a)} ∘ Ψ → g_a` -/
  limit : ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in l, m n < p n) →
    Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a) →
    ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))) (fun x => a + η a * x)
  comm : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a + η a * (b + η b * x) = b + η b * (a + η a * x)
  onto : ∀ a ∈ S, (fun x => a + η a * x) '' S = S
  /-- if `S` is infinite, `g_a` is the translation by `a` -/
  infinite : S.Infinite → ∀ a ∈ S, η a = 1
  /-- if `S` is finite, it is a regular polygon, and `g_a` fixes its center (and takes `0` to `a`) -/
  finite : S.Finite → ∃ x₀ : ℂ, x₀ ≠ 0 ∧ (∀ a ∈ S, a + η a * x₀ = x₀) ∧
    S = {z | ∃ ω : ℂ, ω ^ S.ncard = 1 ∧ z = x₀ - ω * x₀}
  /-- the last statement of (c) -/
  general : ∀ a ∈ S, ∀ m m' : ι → ℕ, (∀ᶠ n in l, m n < p n) → (∀ᶠ n in l, m' n < p n) →
    Tendsto (fun n => PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))) l (𝓝 a) →
    Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n))) l (𝓝 a) ∧
    ToFun l (fun n x => PsiI (B n) (j n) (m n) ((f (c n))^[m' n] (Psi (B n) (j n) (m n) x))) (fun x => a + η a * x)

lemma toFun_iff_ultrafilter {F : ι → ℂ → ℂ} {g : ℂ → ℂ} :
    ToFun l F g ↔ ∀ 𝒰 : Ultrafilter ι, ↑𝒰 ≤ l → ToFun (𝒰 : Filter ι) F g :=
  ⟨fun h _ h𝒰 R ε hε => h𝒰 (h R ε hε), fun h R ε hε => mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => h 𝒰 h𝒰 R ε hε⟩

/-- Lemma A.2(c), once the marks converge. No further subsequence is needed: `η` is `etaOf S`. -/
theorem partC [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : PartC l B j S (etaOf S) := by
  obtain ⟨𝒰₀, h𝒰₀⟩ := Ultrafilter.exists_le l
  obtain ⟨η₀, s₀, -⟩ := (h.mono h𝒰₀).sym
  have hs : Sym S (etaOf S) :=
    ⟨s₀.zero, s₀.one, s₀.sep, fun a ha => by rw [← s₀.eta_eq ha]; exact s₀.norm a ha,
      fun a ha b hb => by rw [← s₀.eta_eq ha, ← s₀.eta_eq hb]; exact s₀.comm a ha b hb,
      fun a ha b hb => by rw [← s₀.eta_eq ha]; exact s₀.maps a ha b hb,
      fun a ha b hb => by rw [← s₀.eta_eq ha]; exact s₀.surj a ha b hb⟩
  have hlim : ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in l, m n < p n) →
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a) →
      ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)))
        (fun x => a + etaOf S a * x) := fun a ha m hm hma => by
    refine toFun_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨η, s, hη⟩ := (h.mono h𝒰).sym
    rw [← s.eta_eq ha]
    exact (h.mono h𝒰).toFun (h𝒰 (hm.mono fun n hn => hn.le)) (hma.mono_left h𝒰)
      (hη a ha m (h𝒰 hm) (hma.mono_left h𝒰))
  refine ⟨h.closed, s₀.zero, s₀.one, s₀.sep, fun R ε hε => ?_, fun a ha => ?_, hs.norm, hlim, fun a ha b hb x => ?_,
    fun a ha => ?_, fun hi a ha => hs.translation hi ha, fun hf => hs.polygon hf, fun a ha m m' hm hm' hma => ?_⟩
  · filter_upwards [h.conv (R + ε) (ε / 2) (by positivity), h.good (2 * |R| + 3 * ε) (ε / 2) (by positivity)]
      with n h1 g m hm
    refine ⟨?_, fun y hy hyR => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzR
      obtain ⟨w, hw, -, -, h2⟩ := g.exists_mark (by positivity) hm.le hz (by linarith [le_abs_self R])
      obtain ⟨y, hy, h3⟩ := h1.1 _ (mem_image_of_mem _ hw) (by
        have := norm_add_le (PsiI (B n) (j n) 0 w - PsiI (B n) (j n) m z) (PsiI (B n) (j n) m z)
        rw [sub_add_cancel] at this; linarith)
      refine ⟨y, hy, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) m z) (PsiI (B n) (j n) 0 w) y
      rw [norm_sub_rev (PsiI (B n) (j n) m z) (PsiI (B n) (j n) 0 w)] at this; linarith
    · obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := h1.2 y hy (by linarith)
      refine ⟨_, mem_image_of_mem _ (iter_mem hw m), ?_⟩
      rw [← TT_mark g]
      have h4 := g.T_near m hm.le (PsiI (B n) (j n) 0 w) (by
        have := norm_add_le (PsiI (B n) (j n) 0 w - y) y
        rw [sub_add_cancel] at this; linarith [le_abs_self R, abs_nonneg R])
      have := norm_sub_le_norm_sub_add_norm_sub (TT (B n) (j n) m (PsiI (B n) (j n) 0 w)) (PsiI (B n) (j n) 0 w) y
      linarith
  · obtain ⟨m, hm, hma⟩ := h.exists_index ha
    filter_upwards [hma.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)), h.good 1 1 one_pos] with n h1 g
    have h1 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < 1 / 2 := by rw [← dist_eq_norm]; exact h1
    refine ⟨m n, ⟨hm n, h1⟩, fun k ⟨hk, h2⟩ => ?_⟩
    by_contra hne
    have h3 := (h.closest n).marks g.ell_ne (pt_mem _ k) (pt_mem _ (m n)) fun he => hne (pt_inj _ hk (hm n) he)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 (pt (B n) k)) a (PsiI (B n) (j n) 0 (pt (B n) (m n)))
    rw [norm_sub_rev a] at h4; linarith
  · linear_combination hs.comm a ha b hb
  · ext y
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hs.maps a ha b hb
    · intro hy
      refine ⟨_, hs.surj a ha y hy, ?_⟩
      have := hs.ne ha
      field_simp; ring
  · have key : ∀ ε > 0, ∀ᶠ n in l, ‖PsiI (B n) (j n) 0 (pt (B n) (m' n)) -
        PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))‖ ≤ ε := fun ε hε => by
      filter_upwards [h.good (2 * (‖a‖ + 1) + 3 * ε) ε hε, hm, hm', hma.norm.eventually_lt_const (lt_add_one _)]
        with n g h1 h2 h3
      obtain ⟨w, hw, hwm, -, h4⟩ := g.exists_mark hε h1.le (pt_mem (B n) (m n + m' n)) (by linarith)
      obtain ⟨k, hk, rfl⟩ := exists_pt _ hw
      rw [iter_pt, pt_eq_iff, Nat.ModEq.symm (Nat.ModEq.refl _)] at hwm
      have h5 : k = m' n := by
        have h6 : m n + k ≡ m n + m' n [MOD p n] := by rw [Nat.ModEq, ← hwm, add_comm]
        have h7 := Nat.ModEq.add_left_cancel' _ h6
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h2] at h7
      rwa [h5] at h4
    have h0 : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n))) l (𝓝 a) := by
      have h1 : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n)) -
          PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))) l (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [key (ε / 2) (by positivity)] with n hn
        rw [dist_zero_right]; linarith
      simpa using h1.add hma
    refine ⟨h0, fun R ε hε => ?_⟩
    set R' := max R 0
    set η := etaOf S a
    have hη : ‖η‖ = 1 := hs.norm a ha
    have h1 := hlim a ha m' hm' h0
    filter_upwards [h1 (R' + 1) (min (ε / 3) 1) (by positivity), h.good (2 * R' + ‖a‖ + 5) (min (ε / 3) 1) (by positivity),
      hm] with n h2 g h3 y hy
    have e1 := min_le_left (ε / 3) 1
    have e2 := min_le_right (ε / 3) 1
    have e3 : 0 < min (ε / 3) 1 := by positivity
    have hyR : ‖y‖ ≤ R' := hy.trans (le_max_left _ _)
    have ha0 := norm_nonneg a
    obtain ⟨x, hx, hxy⟩ := g.surj e3 h3.le (y := y) (by linarith)
    have hx1 : ‖x‖ ≤ R' + 1 := by
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this; linarith
    set W := PsiI (B n) (j n) 0 ((f (c n))^[m' n] (Psi (B n) (j n) 0 x)) with hW
    have h4 : (f (c n))^[m' n] (Psi (B n) (j n) (m n) y) = (f (c n))^[m n] (Psi (B n) (j n) 0 W) := by
      rw [← hx, Psi_TT _ g.mult_ne g.ell_ne, hW, Psi_PsiI _ g.mult_ne g.ell_ne, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm]
    have h5 := h2 x hx1
    have h6 : ‖a + η * x‖ ≤ ‖a‖ + (R' + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hη, one_mul]; gcongr
    have h7 : ‖W‖ ≤ 2 * R' + ‖a‖ + 5 := by
      have := norm_add_le (W - (a + η * x)) (a + η * x)
      rw [sub_add_cancel] at this
      linarith [le_max_right R 0]
    have h8 := g.T_near (m n) h3.le W h7
    rw [h4]
    change ‖TT (B n) (j n) (m n) W - _‖ ≤ ε
    have h9 : TT (B n) (j n) (m n) W - (a + η * y) = (TT (B n) (j n) (m n) W - W) + (W - (a + η * x)) + η * (x - y) := by
      ring
    rw [h9]
    have h10 : ‖η * (x - y)‖ ≤ ε / 3 := by rw [norm_mul, hη, one_mul]; linarith
    exact norm_add₃_le.trans (by linarith)

end seq


end GeneralMultibrot.UnboundedA2
