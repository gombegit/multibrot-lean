/-
Degree-free logarithmic order of planar arcs near a common landing.
Adapted from Kaarel Kurik, mandelbrot-mlc, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/ArcOrder.lean,
MLC/Sides.lean, MLC/Linearize.lean (Apache-2.0).
All copied lemmas here are purely analytic/topological and contain
no quadratic-specific dynamics.
-/
module
public import GeneralMultibrot.ActualLocalBranchSwitch
public import GeneralMultibrot.PrimitiveHullInversion
@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace GeneralMultibrot.ArcOrder

lemma exists_log2 {H : ℝ × ℝ → ℂ} (hH : Continuous H) (h0 : ∀ x, H x ≠ 0) : ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, exp (L x) = H x := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ))
    (a₀ := (0, 0)) (e₀ := log (H (0, 0))) (exp_log (h0 _)) (fun x => h0 x)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

lemma lift_sub_log {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {L v : X → ℂ} (hL : ContinuousOn L S) (hv : ContinuousOn v S) (hvs : ∀ x ∈ S, v x ∈ slitPlane)
    {κ : ℂ} (he : ∀ x ∈ S, exp (L x) = κ * v x) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    L x - log (v x) = L y - log (v y) := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  have h1 : ∀ z ∈ S, exp (L z - log (v z)) = κ := fun z hz => by
    have := slitPlane_ne_zero (hvs z hz)
    rw [exp_sub, he z hz, exp_log this, mul_div_cancel_right₀ _ this]
  have hκ : κ ≠ 0 := h1 x hx ▸ exp_ne_zero _
  have := hS.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩
    (f := fun z => L z - log (v z) - (L x - log (v x)))
    ((hL.sub (hv.clog hvs)).sub continuousOn_const) (fun z hz => by
      have h2 : exp (L z - log (v z) - (L x - log (v x))) = 1 := by
        rw [exp_sub, h1 z hz, h1 x hx, div_self hκ]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp only [hn]; simp⟩) hx hy
  exact sub_left_injective this

/-! ## Order of disjoint arcs that go to `Re = -∞` -/

/-- a path in the logarithmic coordinate that goes to `Re = -∞`, that is, to the vertex, at `-∞` -/
structure Arc (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  bot : Tendsto (fun s => (g s).re) atBot atBot

/-- `g` reaches the level `Re (g s)` at the time `s` for the first time -/
def Good (g : ℝ → ℂ) (s : ℝ) : Prop := ∀ u < s, (g u).re < (g s).re

/-- the arcs have no common point -/
def Dis (g d : ℝ → ℂ) : Prop := ∀ s t, g s ≠ d t

/-- `d` lies above `g`: at some level, reached for the first time by both, `d` is above `g` -/
def Below (g d : ℝ → ℂ) : Prop := ∃ s t, Good g s ∧ Good d t ∧ (g s).re = (d t).re ∧ (g s).im < (d t).im

lemma Dis.symm {g d : ℝ → ℂ} (h : Dis g d) : Dis d g := fun s t e => h t s e.symm

lemma exists_log1 {H : ℝ → ℂ} (hH : Continuous H) (h0 : ∀ x, H x ≠ 0) : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ x, exp (L x) = H x := by
  obtain ⟨L, h1, h2⟩ := exists_log2 (H := fun x => H x.1) (by fun_prop) fun x => h0 _
  exact ⟨fun x => L (x, 0), by fun_prop, fun x => h2 _⟩

/-- far to the left an arc lies left of a compact piece of another one -/
lemma Arc.left {g d : ℝ → ℂ} (hg : Continuous g) (hd : Arc d) (a b : ℝ) : ∀ᶠ t in atBot, ∀ s ∈ uIcc a b, (d t).re < (g s).re := by
  obtain ⟨s₀, -, h1⟩ := (isCompact_uIcc (a := a) (b := b)).exists_isMinOn ⟨a, left_mem_uIcc⟩ ((continuous_re.comp hg).continuousOn)
  filter_upwards [hd.bot.eventually_lt_atBot (g s₀).re] with t ht s hs
  exact ht.trans_le (h1 hs)

lemma log_mul_near {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : log (b / a) = log b - log a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have e : b / a = exp (log b - log a) := by rw [exp_sub, exp_log ha0, exp_log hb0]
  rw [e, log_exp]
  · simp [log_im]; linarith
  · simp [log_im]; linarith

/-- The main topological lemma. `g, d` are arcs without common point, and `g' - d'` is close to `g - d`. Then the order at any pair of
first times is the same for `(g, d)` and for `(g', d')`. (The difference `g s - d t` has a continuous logarithm on the plane.) -/
lemma sign {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g') (hd' : Arc d') (h : Dis g d)
    (hc : ∀ s t, ‖(g' s - d' t) - (g s - d t)‖ ≤ 1 / 2 * ‖g s - d t‖) {s₀ t₀ s₁ t₁ : ℝ}
    (a1 : Good g s₀) (a2 : Good d t₀) (a3 : (g s₀).re = (d t₀).re) (b1 : Good g' s₁) (b2 : Good d' t₁) (b3 : (g' s₁).re = (d' t₁).re)
    (hlt : (g s₀).im < (d t₀).im) : (g' s₁).im < (d' t₁).im := by
  set H : ℝ × ℝ → ℂ := fun x => g x.1 - d x.2 with hH
  set H' : ℝ × ℝ → ℂ := fun x => g' x.1 - d' x.2 with hH'
  have gc := hg.cont
  have dc := hd.cont
  have gc' := hg'.cont
  have dc' := hd'.cont
  have h0 : ∀ x, H x ≠ 0 := fun x => sub_ne_zero.2 (h _ _)
  have hq : ∀ x, ‖H' x / H x - 1‖ ≤ 1 / 2 := fun x => by
    have : H' x / H x - 1 = (H' x - H x) / H x := by rw [sub_div (H' x), div_self (h0 x)]
    rw [this, norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 x))]; exact hc _ _
  have hqs : ∀ x, H' x / H x ∈ slitPlane := fun x => by
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (H' x / H x - 1)).trans (hq x)
    rw [sub_re, one_re] at h1
    linarith [(abs_le.1 h1).1]
  have h0' : ∀ x, H' x ≠ 0 := fun x hx => by
    have := slitPlane_ne_zero (hqs x); rw [hx, zero_div] at this; exact this rfl
  have cH : Continuous H := by fun_prop
  have cH' : Continuous H' := by fun_prop
  obtain ⟨L, cL, hL⟩ := exists_log2 cH h0
  set L' : ℝ × ℝ → ℂ := fun x => L x + log (H' x / H x) with hL'
  have cL' : Continuous L' := cL.add ((cH'.div cH h0).clog hqs)
  have eL' : ∀ x, exp (L' x) = H' x := fun x => by
    rw [hL', exp_add, hL, exp_log (slitPlane_ne_zero (hqs x)), mul_div_cancel₀ _ (h0 x)]
  -- far left times
  obtain ⟨T, T1, T2, T3, T4⟩ : ∃ T, T ≤ t₀ ∧ T ≤ t₁ ∧ (∀ s ∈ uIcc s₀ s₁, 0 < (H (s, T)).re) ∧ ∀ s ∈ uIcc s₀ s₁, 0 < (H' (s, T)).re := by
    obtain ⟨T, h1, h2, h3, h4⟩ := ((eventually_le_atBot t₀).and ((eventually_le_atBot t₁).and
      ((Arc.left gc hd s₀ s₁).and (Arc.left gc' hd' s₀ s₁)))).exists
    exact ⟨T, h1, h2, fun s hs => by simpa [hH] using h3 s hs, fun s hs => by simpa [hH'] using h4 s hs⟩
  obtain ⟨S, S1, S2, S3, S4⟩ : ∃ S, S ≤ s₀ ∧ S ≤ s₁ ∧ (∀ t ∈ uIcc t₀ t₁, (H (S, t)).re < 0) ∧ ∀ t ∈ uIcc t₀ t₁, (H' (S, t)).re < 0 := by
    obtain ⟨T, h1, h2, h3, h4⟩ := ((eventually_le_atBot s₀).and ((eventually_le_atBot s₁).and
      ((Arc.left dc hg t₀ t₁).and (Arc.left dc' hg' t₀ t₁)))).exists
    exact ⟨T, h1, h2, fun s hs => by simpa [hH] using h3 s hs, fun s hs => by simpa [hH'] using h4 s hs⟩
  -- generic pieces
  have slit : ∀ {z : ℂ}, z ≠ 0 → 0 ≤ z.re → z ∈ slitPlane := fun {z} hz hr => by
    rcases hr.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun h2 => hz (Complex.ext h1.symm h2)
  have pieceT : ∀ (K : ℝ × ℝ → ℂ) (M : ℝ × ℝ → ℂ), Continuous K → Continuous M → (∀ x, exp (M x) = K x) → (∀ x, K x ≠ 0) →
      ∀ s t, T ≤ t → (∀ u ∈ Icc T t, 0 ≤ (K (s, u)).re) → M (s, t) - log (K (s, t)) = M (s, T) - log (K (s, T)) := by
    intro K M cK cM e K0 s t ht hr
    have := lift_sub_log (S := Icc T t) isPreconnected_Icc (L := fun u => M (s, u)) (v := fun u => K (s, u)) (κ := 1)
      (by fun_prop) (by fun_prop) (fun u hu => slit (K0 _) (hr u hu)) (fun u hu => by rw [e, one_mul])
      (right_mem_Icc.2 ht) (left_mem_Icc.2 ht)
    exact this
  have pieceS : ∀ (K : ℝ × ℝ → ℂ) (M : ℝ × ℝ → ℂ), Continuous K → Continuous M → (∀ x, exp (M x) = K x) → (∀ x, K x ≠ 0) →
      ∀ s t, S ≤ s → (∀ u ∈ Icc S s, (K (u, t)).re ≤ 0) → M (s, t) - log (-K (s, t)) = M (S, t) - log (-K (S, t)) := by
    intro K M cK cM e K0 s t hs hr
    have := lift_sub_log (S := Icc S s) isPreconnected_Icc (L := fun u => M (u, t)) (v := fun u => -K (u, t)) (κ := -1)
      (by fun_prop) (by fun_prop) (fun u hu => slit (neg_ne_zero.2 (K0 _)) (by rw [neg_re]; linarith [hr u hu]))
      (fun u hu => by rw [e]; ring) (right_mem_Icc.2 hs) (left_mem_Icc.2 hs)
    exact this
  have wk : ∀ {k : ℝ → ℂ} {a : ℝ}, Good k a → ∀ u ≤ a, (k u).re ≤ (k a).re := fun {k a} hk u hu => by
    rcases hu.lt_or_eq with h1 | rfl
    · exact (hk u h1).le
    · exact le_rfl
  have p1 := pieceT H L cH cL hL h0 s₀ t₀ T1 fun u hu => by have := wk a2 u hu.2; simp only [hH, sub_re]; linarith
  have p2 := pieceS H L cH cL hL h0 s₀ t₀ S1 fun u hu => by have := wk a1 u hu.2; simp only [hH, sub_re]; linarith
  have p3 := pieceT H' L' cH' cL' eL' h0' s₁ t₁ T2 fun u hu => by have := wk b2 u hu.2; simp only [hH', sub_re]; linarith
  have p4 := pieceS H' L' cH' cL' eL' h0' s₁ t₁ S2 fun u hu => by have := wk b1 u hu.2; simp only [hH', sub_re]; linarith
  -- along the far left
  have p5 : L (s₀, T) - log (H (s₀, T)) = L (s₁, T) - log (H (s₁, T)) :=
    lift_sub_log (S := uIcc s₀ s₁) isPreconnected_uIcc (L := fun u => L (u, T)) (v := fun u => H (u, T)) (κ := 1)
      (by fun_prop) (by fun_prop) (fun u hu => Or.inl (T3 u hu)) (fun u hu => by rw [hL, one_mul]) left_mem_uIcc right_mem_uIcc
  have p6 : L (S, t₀) - log (-H (S, t₀)) = L (S, t₁) - log (-H (S, t₁)) :=
    lift_sub_log (S := uIcc t₀ t₁) isPreconnected_uIcc (L := fun u => L (S, u)) (v := fun u => -H (S, u)) (κ := -1)
      (by fun_prop) (by fun_prop) (fun u hu => Or.inl (by rw [neg_re]; linarith [S3 u hu])) (fun u hu => by rw [hL]; ring) left_mem_uIcc right_mem_uIcc
  have p7 : L' (s₁, T) - log (H' (s₁, T)) = L (s₁, T) - log (H (s₁, T)) := by
    simp only [hL']; rw [log_mul_near (T3 _ right_mem_uIcc) (T4 _ right_mem_uIcc)]; ring
  have p8 : L' (S, t₁) - log (-H' (S, t₁)) = L (S, t₁) - log (-H (S, t₁)) := by
    simp only [hL']; rw [← neg_div_neg_eq, log_mul_near (by rw [neg_re]; linarith [S3 _ right_mem_uIcc]) (by rw [neg_re]; linarith [S4 _ right_mem_uIcc])]; ring
  have key : log (H (s₀, t₀)) - log (-H (s₀, t₀)) = log (H' (s₁, t₁)) - log (-H' (s₁, t₁)) := by
    linear_combination -p1 + p2 + p3 - p4 - p5 + p6 + p7 - p8
  have r1 : (H (s₀, t₀)).re = 0 := by simp only [hH, sub_re]; linarith
  have r2 : (H' (s₁, t₁)).re = 0 := by simp only [hH', sub_re]; linarith
  have i1 : (H (s₀, t₀)).im < 0 := by simp only [hH, sub_im]; linarith
  by_contra hcon
  have i2 : 0 < (H' (s₁, t₁)).im := by
    have h1 : 0 ≤ (H' (s₁, t₁)).im := by simp only [hH', sub_im]; linarith
    exact lt_of_le_of_ne h1 fun h2 => h0' _ (Complex.ext r2 h2.symm)
  have k1 := congrArg Complex.im key
  simp only [sub_im, log_im] at k1
  rw [arg_eq_neg_pi_div_two_iff.2 ⟨r1, i1⟩, arg_eq_pi_div_two_iff.2 ⟨by simp [r1], by simpa using i1⟩,
    arg_eq_pi_div_two_iff.2 ⟨r2, i2⟩, arg_eq_neg_pi_div_two_iff.2 ⟨by simp [r2], by simpa using i2⟩] at k1
  linarith [Real.pi_pos]

/-- the order does not depend on the level -/
lemma Below.good {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (hb : Below g d) {s t : ℝ} (a1 : Good g s) (a2 : Good d t)
    (a3 : (g s).re = (d t).re) : (g s).im < (d t).im := by
  obtain ⟨s₀, t₀, b1, b2, b3, b4⟩ := hb
  exact sign hg hd hg hd h (fun s t => by simp) b1 b2 b3 a1 a2 a3 b4

/-- every level between is reached, for the first time -/
lemma Arc.exists_good {g : ℝ → ℂ} (hg : Arc g) {b x : ℝ} (hx : x ≤ (g b).re) : ∃ s ≤ b, Good g s ∧ (g s).re = x := by
  have hc : Continuous fun s => (g s).re := continuous_re.comp hg.cont
  set A : Set ℝ := {s | x ≤ (g s).re} with hA
  have hAc : IsClosed A := isClosed_le continuous_const hc
  obtain ⟨m, hm⟩ := eventually_atBot.1 (hg.bot.eventually_lt_atBot x)
  have hbd : BddBelow A := ⟨m, fun s hs => by by_contra hlt; exact absurd (hm s (not_le.1 hlt).le) (not_lt.2 hs)⟩
  have hmem : sInf A ∈ A := hAc.csInf_mem ⟨b, hx⟩ hbd
  have hlt : ∀ u < sInf A, (g u).re < x := fun u hu => by
    by_contra h; exact absurd (csInf_le hbd (not_lt.1 h : u ∈ A)) (not_le.2 hu)
  have hle : (g (sInf A)).re ≤ x := by
    have h1 : Tendsto (fun s => (g s).re) (𝓝[<] sInf A) (𝓝 (g (sInf A)).re) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with u hu using (hlt u hu).le)
  have e : (g (sInf A)).re = x := le_antisymm hle hmem
  exact ⟨sInf A, csInf_le hbd hx, fun u hu => by rw [e]; exact hlt u hu, e⟩

/-- a common low level -/
lemma exists_good2 {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (a : ℝ) : ∃ s ≤ a, ∃ t ≤ a, Good g s ∧ Good d t ∧ (g s).re = (d t).re := by
  obtain ⟨s, h1, h2, h3⟩ := hg.exists_good (min_le_left (g a).re (d a).re)
  obtain ⟨t, h4, h5, h6⟩ := hd.exists_good (min_le_right (g a).re (d a).re)
  exact ⟨s, h1, t, h4, h2, h5, h3.trans h6.symm⟩

lemma Below.trans {g d e : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (he : Arc e) (h : Dis g d) (h' : Dis d e) (h1 : Below g d) (h2 : Below d e) :
    Below g e := by
  obtain ⟨s, a1, a2, a3⟩ := hg.exists_good ((min_le_left (g 0).re (min (d 0).re (e 0).re)))
  obtain ⟨t, b1, b2, b3⟩ := hd.exists_good ((min_le_right (g 0).re (min (d 0).re (e 0).re)).trans (min_le_left _ _))
  obtain ⟨u, c1, c2, c3⟩ := he.exists_good ((min_le_right (g 0).re (min (d 0).re (e 0).re)).trans (min_le_right _ _))
  exact ⟨s, u, a2, c2, a3.trans c3.symm, (h1.good hg hd h a2 b2 (a3.trans b3.symm)).trans (h2.good hd he h' b2 c2 (b3.trans c3.symm))⟩

lemma Below.not {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (h1 : Below g d) : ¬ Below d g := fun h2 => by
  obtain ⟨s, t, b1, b2, b3, b4⟩ := h2
  exact absurd (h1.good hg hd h b2 b1 b3.symm) (not_lt.2 b4.le)

lemma below_or {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) : Below g d ∨ Below d g := by
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 hg hd 0
  rcases lt_trichotomy (g s).im (d t).im with h4 | h4 | h4
  · exact Or.inl ⟨s, t, h1, h2, h3, h4⟩
  · exact absurd (Complex.ext h3 h4) (h s t)
  · exact Or.inr ⟨t, s, h2, h1, h3.symm, h4⟩

/-- change of the parameter by a translation -/
lemma Arc.shift {g : ℝ → ℂ} (hg : Arc g) (a : ℝ) : Arc fun s => g (s + a) :=
  ⟨by have := hg.cont; fun_prop, hg.bot.comp (tendsto_atBot_add_const_right _ a tendsto_id)⟩

lemma Good.shift {g : ℝ → ℂ} {a s : ℝ} (h : Good (fun s => g (s + a)) s) : Good g (s + a) := fun u hu => by
  have := h (u - a) (by linarith)
  simpa using this

lemma below_shift {g d : ℝ → ℂ} {a b : ℝ} (h : Below (fun s => g (s + a)) fun s => d (s + b)) : Below g d := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s + a, t + b, h1.shift, h2.shift, h3, h4⟩

/-- vertical translations -/
lemma Arc.add {g : ℝ → ℂ} (hg : Arc g) (y : ℝ) : Arc fun s => g s + y * I :=
  ⟨by have := hg.cont; fun_prop, by simpa using hg.bot⟩

lemma good_add {g : ℝ → ℂ} {y s : ℝ} : Good (fun s => g s + y * I) s ↔ Good g s := by simp [Good]

lemma Below.add {g d : ℝ → ℂ} (h : Below g d) (y : ℝ) : Below (fun s => g s + y * I) fun s => d s + y * I := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, good_add.2 h1, good_add.2 h2, by simpa using h3, by simpa using h4⟩

/-- a map of a left half-plane that is close to a translation preserves the order -/
lemma Below.map {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g') (hd' : Arc d') (h : Dis g d)
    {G : ℂ → ℂ} {R : ℝ} (hG : ∀ z w : ℂ, z.re < R → w.re < R → ‖(G z - G w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖)
    (e1 : ∀ᶠ s in atBot, g' s = G (g s)) (e2 : ∀ᶠ s in atBot, d' s = G (d s)) (hb : Below g d) : Below g' d' := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (e1.and (e2.and ((hg.bot.eventually_lt_atBot R).and (hd.bot.eventually_lt_atBot R))))
  have hT : ∀ {g : ℝ → ℂ}, Arc g → Arc fun s => g (min s a) := fun {g} hg =>
    ⟨hg.cont.comp (by fun_prop), hg.bot.congr' (by filter_upwards [eventually_le_atBot a] with s hs; rw [min_eq_left hs])⟩
  have hTg : ∀ {g : ℝ → ℂ} {s : ℝ}, s ≤ a → Good g s → Good (fun s => g (min s a)) s := fun {g s} hs h u hu => by
    simp only [min_eq_left hs, min_eq_left (hu.le.trans hs)]; exact h u hu
  obtain ⟨s₀, a1, t₀, a2, a3, a4, a5⟩ := exists_good2 hg hd a
  obtain ⟨s₁, b1, t₁, b2, b3, b4, b5⟩ := exists_good2 hg' hd' a
  refine ⟨s₁, t₁, b3, b4, b5, ?_⟩
  have := sign (hT hg) (hT hd) (hT hg') (hT hd') (fun s t => h _ _) (fun s t => by
    obtain ⟨c1, -, c3, -⟩ := ha (min s a) (min_le_right _ _)
    obtain ⟨-, c2, -, c4⟩ := ha (min t a) (min_le_right _ _)
    rw [c1, c2]; exact hG _ _ c3 c4) (hTg a1 a3) (hTg a2 a4) (by simpa only [min_eq_left a1, min_eq_left a2] using a5) (hTg b1 b3) (hTg b2 b4)
    (by simpa only [min_eq_left b1, min_eq_left b2] using b5) (by simpa only [min_eq_left a1, min_eq_left a2] using hb.good hg hd h a3 a4 a5)
  simpa only [min_eq_left b1, min_eq_left b2] using this

/-- the order at the other ends of the arcs -/
lemma Below.le_end {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (hb : Below g d)
    (H : ∀ s, ∀ᶠ t in atTop, (g s).re < (g t).re ∧ (d s).re < (g t).re ∧ (g s).re < (d t).re ∧ (d s).re < (d t).re) {a b : ℝ}
    (ha : Tendsto (fun s => (g s).im) atTop (𝓝 a)) (hb' : Tendsto (fun s => (d s).im) atTop (𝓝 b)) : a ≤ b := by
  by_contra hlt
  have h1 := ha.eventually_const_lt (show (a + b) / 2 < a by linarith)
  have h2 := hb'.eventually_lt_const (show b < (a + b) / 2 by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and h2)
  -- maxima up to the time `T`
  have hmax : ∀ {k : ℝ → ℂ}, Arc k → ∃ m, ∀ s ≤ T, (k s).re ≤ (k m).re := fun {k} hk => by
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hk.bot.eventually_le_atBot (k T).re)
    obtain ⟨x, -, hx⟩ := (isCompact_uIcc (a := m) (b := T)).exists_isMaxOn ⟨T, right_mem_uIcc⟩ ((continuous_re.comp hk.cont).continuousOn)
    refine ⟨x, fun s hs => ?_⟩
    rcases le_total s m with h3 | h3
    · exact (hm s h3).trans (hx right_mem_uIcc)
    · exact hx (Icc_subset_uIcc ⟨h3, hs⟩)
  obtain ⟨m, hm⟩ := hmax hg
  obtain ⟨m', hm'⟩ := hmax hd
  obtain ⟨t, ⟨c1, c2, c3, c4⟩, c5, c6, c7, c8⟩ := ((H m).and (H m')).exists
  obtain ⟨s₁, -, a2, a3⟩ := hg.exists_good (min_le_left (g t).re (d t).re)
  obtain ⟨t₁, -, b2, b3⟩ := hd.exists_good (min_le_right (g t).re (d t).re)
  have hs : T ≤ s₁ := by
    by_contra h5
    have := hm s₁ (not_le.1 h5).le
    rw [a3] at this
    exact absurd this (not_le.2 (lt_min c1 c3))
  have ht : T ≤ t₁ := by
    by_contra h5
    have := hm' t₁ (not_le.1 h5).le
    rw [b3] at this
    exact absurd this (not_le.2 (lt_min c6 c8))
  have := hb.good hg hd h a2 b2 (a3.trans b3.symm)
  linarith [(hT s₁ hs).1, (hT t₁ ht).2]

/-! ## Continuous logarithms, and the local form of a map in the logarithmic coordinate -/

/-- continuous logarithms of the same function on a connected set differ by a multiple of `2πi` -/
lemma log_unique {S : Set ℝ} (hS : IsPreconnected S) (hne : S.Nonempty) {L M : ℝ → ℂ} (hL : ContinuousOn L S) (hM : ContinuousOn M S)
    (h : ∀ s ∈ S, exp (L s) = exp (M s)) : ∃ n : ℤ, ∀ s ∈ S, L s = M s + (2 * π * n : ℝ) * I := by
  obtain ⟨a, ha⟩ := hne
  have e : ∀ s ∈ S, exp (L s - M s) = 1 := fun s hs => by rw [exp_sub, h s hs, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (e a ha)
  refine ⟨n, fun s hs => ?_⟩
  have := lift_sub_log hS (L := fun s => L s - M s) (v := fun _ => 1) (κ := 1) (hL.sub hM) continuousOn_const
    (fun _ _ => one_mem_slitPlane) (fun s hs => by rw [e s hs, one_mul]) hs ha
  simp only [log_one, sub_zero] at this
  rw [hn] at this
  push_cast; linear_combination this

/-- a continuous logarithm of a convergent function converges -/
lemma log_tendsto {M : ℝ → ℂ} (hM : Continuous M) {ζ : ℂ} (hζ : ζ ≠ 0) (h : Tendsto (fun s => exp (M s)) atTop (𝓝 ζ)) :
    ∃ l : ℂ, exp l = ζ ∧ Tendsto M atTop (𝓝 l) := by
  have h1 : Tendsto (fun s => exp (M s) / ζ) atTop (𝓝 1) := by simpa [div_self hζ] using h.div_const ζ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  have h2 : ∀ s ∈ Ici T, M s - log (exp (M s) / ζ) = M T - log (exp (M T) / ζ) := fun s hs =>
    lift_sub_log (S := Ici T) isPreconnected_Ici (L := M) (v := fun s => exp (M s) / ζ) (κ := ζ) hM.continuousOn
      (by fun_prop) (fun s hs => hT s hs) (fun s hs => by field_simp) hs self_mem_Ici
  have h3 : Tendsto M atTop (𝓝 (M T - log (exp (M T) / ζ))) := by
    have := (h1.clog one_mem_slitPlane).const_add (M T - log (exp (M T) / ζ))
    rw [log_one, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop T] with s hs
    linear_combination -(h2 s hs)
  exact ⟨_, tendsto_nhds_unique ((continuous_exp.tendsto _).comp h3) h, h3⟩

/-- the logarithmic coordinate of a path to the vertex `a` -/
lemma arc_of {g p : ℝ → ℂ} {a : ℂ} (hg : Continuous g) (he : ∀ s, exp (g s) = p s - a) (hp : Tendsto p atBot (𝓝 a)) : Arc g := by
  refine ⟨hg, ?_⟩
  have h1 : Tendsto (fun s => ‖p s - a‖) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hp.sub_const a).norm, Eventually.of_forall fun s => ?_⟩
    rw [← he, mem_Ioi, norm_exp]; exact Real.exp_pos _
  refine (Real.tendsto_log_nhdsGT_zero.comp h1).congr fun s => ?_
  rw [Function.comp_apply, ← he, norm_exp, Real.log_exp]

/-- the local form of a holomorphic map with nonzero derivative in the logarithmic coordinates -/
structure LogForm (F : ℂ → ℂ) (a b : ℂ) (R : ℝ) (G : ℂ → ℂ) : Prop where
  eq : ∀ z : ℂ, z.re < R → exp (G z) = F (a + exp z) - b
  add : ∀ (z : ℂ) (n : ℤ), G (z + (2 * π * n : ℝ) * I) = G z + (2 * π * n : ℝ) * I
  near : ∀ z w : ℂ, z.re < R → w.re < R → ‖(G z - G w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖
  cont : ContinuousOn G {z | z.re < R}

lemma exists_logForm {F : ℂ → ℂ} {a b μ : ℂ} (hF : AnalyticAt ℂ F a) (hb : F a = b) (hd : HasDerivAt F μ a) (hμ : μ ≠ 0) :
    ∃ R G, LogForm F a b R G := by
  set q : ℂ → ℂ := dslope F a with hq
  have hqa : AnalyticAt ℂ q a := by
    obtain ⟨p, hp⟩ := hF; exact ⟨_, hp.dslope_fslope⟩
  have hq0 : q a = μ := by rw [hq, dslope_same, hd.deriv]
  have hqe : ∀ x, F x - b = (x - a) * q x := fun x => by rw [← hb]; exact (sub_smul_dslope F a x).symm
  set ψ : ℂ → ℂ := fun h => log (q (a + h) / μ) with hψ
  have hψa : AnalyticAt ℂ ψ 0 := by
    have h1 : AnalyticAt ℂ (fun h : ℂ => q (a + h)) 0 := 
      AnalyticAt.comp_of_eq (g := q) (f := fun h => a + h) hqa (by fun_prop) (by simp)
    refine AnalyticAt.clog (h1.div_const) ?_
    simp only [add_zero, hq0, div_self hμ]; exact one_mem_slitPlane
  have hqc : ∀ᶠ h in 𝓝 (0 : ℂ), q (a + h) ≠ 0 := by
    have : ContinuousAt (fun h => q (a + h)) 0 := 
      ContinuousAt.comp_of_eq (g := q) (f := fun h => a + h) hqa.continuousAt (by fun_prop) (by simp)
    refine this.eventually_ne ?_
    simpa [hq0] using hμ
  set K := ‖deriv ψ 0‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  have hdb : ∀ᶠ h in 𝓝 (0 : ℂ), ‖deriv ψ h‖ < K := hψa.deriv.continuousAt.norm.eventually_lt_const (by rw [hK]; linarith)
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff_ball.1 (hqc.and (hdb.and hψa.eventually_analyticAt))
  set r := min ρ (1 / (2 * K)) with hr
  have hr0 : 0 < r := lt_min hρ (by positivity)
  have hmem : ∀ z : ℂ, z.re < Real.log r → ‖exp z‖ < r := fun z hz => by
    rw [norm_exp]; exact (Real.lt_log_iff_exp_lt hr0).1 hz
  have hmem' : ∀ z : ℂ, z.re < Real.log r → exp z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff]; exact (hmem z hz).trans_le (min_le_left _ _)
  have hder : ∀ z : ℂ, z.re < Real.log r → HasDerivAt (fun z => ψ (exp z)) (deriv ψ (exp z) * exp z) z := fun z hz =>
    HasDerivAt.comp (h₂ := ψ) (h := exp) z (hall _ (hmem' z hz)).2.2.differentiableAt.hasDerivAt (hasDerivAt_exp z)
  refine ⟨Real.log r, fun z => z + log μ + ψ (exp z), fun z hz => ?_, fun z n => ?_, fun z w hz hw => ?_, ?_⟩
  · have h1 := (hall _ (hmem' z hz)).1
    rw [exp_add, exp_add, exp_log hμ, hψ, exp_log (div_ne_zero h1 hμ), hqe]
    field_simp; ring
  · have : exp (z + (2 * π * n : ℝ) * I) = exp z := by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    simp only [this]; ring
  · have hconv : Convex ℝ {z : ℂ | z.re < Real.log r} := convex_halfSpace_re_lt _
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun z => ψ (exp z)) (C := 1 / 2)
      (fun x hx => (hder x hx).hasDerivWithinAt) (fun x hx => by
        rw [norm_mul]
        have h1 := (hall _ (hmem' x hx)).2.1
        have h2 := (hmem x hx).trans_le (min_le_right _ _)
        calc _ ≤ K * (1 / (2 * K)) := by gcongr
          _ = 1 / 2 := by field_simp) hw hz
    convert this using 2; ring
  · exact (continuousOn_id.add continuousOn_const).add fun z hz => (hder z hz).continuousAt.continuousWithinAt

/-- a logarithmic lift of an arc `p` to the vertex `a`, and one of its image under `F`, differ near the vertex by `G` and a constant
translation, which can be removed -/
lemma LogForm.adjust {F G : ℂ → ℂ} {a b : ℂ} {R : ℝ} (hG : LogForm F a b R G) {g g' : ℝ → ℂ} (hg : Arc g) (hg' : Continuous g')
    (he : ∀ s, exp (g' s) = F (a + exp (g s)) - b) : ∃ n : ℤ, ∀ᶠ s in atBot, G (g s) = g' s + (2 * π * n : ℝ) * I := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hg.bot.eventually_lt_atBot R)
  obtain ⟨n, hn⟩ := log_unique (S := Iic T) isPreconnected_Iic ⟨T, self_mem_Iic⟩ (L := fun s => G (g s)) (M := g')
    (hG.cont.comp hg.cont.continuousOn fun s hs => hT s hs) hg'.continuousOn fun s hs => by rw [hG.eq _ (hT s hs), he]
  exact ⟨n, eventually_atBot.2 ⟨T, fun s hs => hn s hs⟩⟩

/-- `α` is a logarithmic lift of the arc `p` to the vertex `v` -/
structure IsLog (v : ℂ) (p α : ℝ → ℂ) : Prop where
  arc : Arc α
  eq : ∀ s, exp (α s) = p s - v

lemma IsLog.add {v : ℂ} {p α : ℝ → ℂ} (h : IsLog v p α) (n : ℤ) : IsLog v p fun s => α s + (2 * π * n : ℝ) * I :=
  ⟨h.arc.add _, fun s => by rw [← h.eq, exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩⟩

lemma IsLog.unique {v : ℂ} {p α β : ℝ → ℂ} (h : IsLog v p α) (h' : IsLog v p β) : ∃ n : ℤ, β = fun s => α s + (2 * π * n : ℝ) * I := by
  obtain ⟨n, hn⟩ := log_unique isPreconnected_univ univ_nonempty h'.arc.cont.continuousOn h.arc.cont.continuousOn
    fun s _ => by rw [h.eq, h'.eq]
  exact ⟨n, funext fun s => hn s (mem_univ _)⟩

lemma exists_isLog {v : ℂ} {p : ℝ → ℂ} (hp : Continuous p) (h0 : ∀ s, p s ≠ v) (hl : Tendsto p atBot (𝓝 v)) : ∃ α, IsLog v p α := by
  obtain ⟨α, h1, h2⟩ := exists_log1 (H := fun s => p s - v) (by fun_prop) fun s => sub_ne_zero.2 (h0 s)
  exact ⟨α, arc_of h1 h2 hl, h2⟩


end GeneralMultibrot.ArcOrder
