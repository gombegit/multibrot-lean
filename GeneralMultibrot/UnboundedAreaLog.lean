/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Degree-neutral continuous cylinder increment and calibrated normalized
old logarithm (source Vertex.lean AreaMap). The scale function is the
actual chosen degree-d boundary expansion β, not quadratic formula. -/
module
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.UnboundedActualOrdinaryExponent
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedAreaLog
set_option maxHeartbeats 2200000
structure AreaMap (k:ℕ)(mm:ℂ→ℂ)(β:ℂ→ℝ)(E:ℂ→ℂ→ℂ):Prop where
  beta_gt:∀μ∈ball (0:ℂ) 1,1<β μ
  beta_cont:ContinuousOn β (ball (0:ℂ) 1)
  diff:∀μ∈ball (0:ℂ) 1,DifferentiableOn ℂ (E μ) UnboundedPLYLin.uhp
  ne:∀μ∈ball (0:ℂ) 1,∀w∈UnboundedPLYLin.uhp,E μ w≠0
  scale:∀μ∈ball (0:ℂ) 1,∀w∈UnboundedPLYLin.uhp,E μ ((β μ:ℂ)*w)=mm μ^k*E μ w
  inj:∀μ∈ball (0:ℂ) 1,∀w∈UnboundedPLYLin.uhp,∀w'∈UnboundedPLYLin.uhp,∀j:ℤ,E μ w/E μ w'=mm μ^j→
    ∃i:ℤ,w/w'=(β μ:ℂ)^i
  cont:ContinuousOn (fun p:ℂ × ℂ=>E p.1 p.2) (ball 0 1×ˢUnboundedPLYLin.uhp)
def lb (β:ℂ→ℝ)(μ:ℂ):ℝ:=Real.log (β μ)
lemma lb_pos {k:ℕ}{mm:ℂ→ℂ}{β:ℂ→ℝ}{E:ℂ→ℂ→ℂ}(h:AreaMap k mm β E){μ:ℂ}(hμ:μ∈ball 0 1):0<lb β μ:=Real.log_pos (h.beta_gt μ hμ)
lemma continuousOn_lb {k:ℕ}{mm:ℂ→ℂ}{β:ℂ→ℝ}{E:ℂ→ℂ→ℂ}(h:AreaMap k mm β E):ContinuousOn (lb β) (ball 0 1):=
  fun μ hμ=>(h.beta_cont μ hμ).log (by have:=h.beta_gt μ hμ;linarith)
lemma strip_add {s : ℂ} (hs : s ∈ UnboundedPLYCylinder.strip) (x : ℝ) : s + x ∈ UnboundedPLYCylinder.strip := by simpa [UnboundedPLYCylinder.strip] using hs

/-- `AreaMap.exists_nu`, and `ν(μ)` is the increment of a branch of `log E(eˢ)`. -/
lemma AreaMap.exists_nu' {k : ℕ} {mm : ℂ → ℂ} {E : ℂ → ℂ → ℂ} {β:ℂ→ℝ} (h : AreaMap k mm β E)
    (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖) : ∃ ν : ℂ → ℂ, ContinuousOn ν (ball 0 1) ∧ ∀ μ ∈ ball (0 : ℂ) 1,
      (exp (ν μ) = mm μ ^ k ∧ ‖ν μ‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb β μ) ∧ ∃ l : ℂ → ℂ, DifferentiableOn ℂ l UnboundedPLYCylinder.strip ∧
        (∀ s ∈ UnboundedPLYCylinder.strip, exp (l s) = E μ (exp s)) ∧ ∀ s ∈ UnboundedPLYCylinder.strip, l (s + lb β μ) = l s + ν μ := by
  have hs0 : (((π / 2 : ℝ) : ℂ) * I) ∈ UnboundedPLYCylinder.strip := by
    have := Real.pi_pos; constructor <;> simp <;> linarith
  set s₀ : ℂ := ((π / 2 : ℝ) : ℂ) * I
  have hconvs : Convex ℝ UnboundedPLYCylinder.strip := by
    have : UnboundedPLYCylinder.strip = Complex.im ⁻¹' Ioo 0 π := rfl
    rw [this]; exact (convex_Ioo 0 π).linear_preimage Complex.imLm
  have hl : ∀ μ, ∃ l : ℂ → ℂ, μ ∈ ball (0 : ℂ) 1 → DifferentiableOn ℂ l UnboundedPLYCylinder.strip ∧
      ∀ s ∈ UnboundedPLYCylinder.strip, exp (l s) = E μ (exp s) := fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨l, h1, h2⟩ := UnboundedPLYLin.exists_log UnboundedPLYCylinder.isOpen_strip hconvs ⟨_, hs0⟩ (f := fun s => E μ (exp s))
        ((h.diff μ hμ).comp (by fun_prop) fun s hs => UnboundedPLYLin.exp_mem_uhp hs)
        (fun s hs => h.ne μ hμ _ (UnboundedPLYLin.exp_mem_uhp hs))
      exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose l hl using hl
  have hν : ∀ μ, ∃ ν : ℂ, μ ∈ ball (0 : ℂ) 1 → (∀ s ∈ UnboundedPLYCylinder.strip, l μ (s + lb β μ) = l μ s + ν) ∧
      exp ν = mm μ ^ k ∧ ‖ν‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb β μ := fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨ν, h1, h2, h3⟩ := UnboundedPLYCylinder.lemma_3_6 (h.beta_gt _ hμ) (hmm μ hμ) k (fun w hw => h.ne μ hμ w hw)
        (fun w hw => h.scale μ hμ w hw) (fun w w' hw hw' j he => h.inj μ hμ w hw w' hw' j he)
        (hl μ hμ).1 (hl μ hμ).2
      exact ⟨ν, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose ν hν using hν
  refine ⟨ν, fun μ₁ hμ₁ => ?_, fun μ hμ => ⟨(hν μ hμ).2, l μ, (hl μ hμ).1, (hl μ hμ).2, (hν μ hμ).1⟩⟩
  -- continuity at `μ₁`
  refine ContinuousAt.continuousWithinAt ?_
  have hμn := isOpen_ball.mem_nhds hμ₁
  have hlbc : ContinuousAt (lb β) μ₁ := (continuousOn_lb h).continuousAt hμn
  rw [Metric.continuousAt_iff']
  intro e he
  set e' := min (e / 8) (1 / 2)
  have he' : 0 < e' := by positivity
  -- the compact segment
  set P : Set ℂ := (fun x : ℝ => s₀ + x) '' Icc 0 (lb β μ₁ + 1)
  have hP : IsCompact P := isCompact_Icc.image (by fun_prop)
  have hPc : IsPreconnected P := isPreconnected_Icc.image _ (by fun_prop)
  have hPs : P ⊆ UnboundedPLYCylinder.strip := by rintro _ ⟨x, -, rfl⟩; exact strip_add hs0 x
  have hclose : ∀ᶠ μ in 𝓝 μ₁, ∀ s ∈ P, ‖E μ (exp s) / E μ₁ (exp s) - 1‖ < e' := by
    refine hP.eventually_forall_of_forall_eventually fun s hs => ?_
    have hsu := UnboundedPLYLin.exp_mem_uhp (hPs hs)
    have hopen : IsOpen (ball (0 : ℂ) 1 ×ˢ UnboundedPLYLin.uhp) := isOpen_ball.prod UnboundedPLYLin.isOpen_uhp
    have c0 : ContinuousAt (fun p : ℂ × ℂ => E p.1 p.2) (μ₁, exp s) :=
      h.cont.continuousAt (hopen.mem_nhds ⟨hμ₁, hsu⟩)
    have c1 : ContinuousAt (fun p : ℂ × ℂ => E p.1 (exp p.2)) (μ₁, s) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => E p.1 p.2) (f := fun p : ℂ × ℂ => (p.1, exp p.2)) c0
        (by fun_prop)
    have c2 : ContinuousAt (fun p : ℂ × ℂ => E μ₁ (exp p.2)) (μ₁, s) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => E p.1 p.2) (f := fun p : ℂ × ℂ => (μ₁, exp p.2)) c0
        (by fun_prop)
    have hne : E μ₁ (exp s) ≠ 0 := h.ne μ₁ hμ₁ _ hsu
    have c3 : ContinuousAt (fun p : ℂ × ℂ => ‖E p.1 (exp p.2) / E μ₁ (exp p.2) - 1‖) (μ₁, s) :=
      ((c1.div c2 hne).sub continuousAt_const).norm
    refine c3.eventually (gt_mem_nhds ?_)
    simp [div_self hne, he']
  have hl₁c : ContinuousOn (l μ₁) UnboundedPLYCylinder.strip := (hl μ₁ hμ₁).1.continuousOn
  have hinc : ∀ᶠ μ in 𝓝 μ₁, dist (l μ₁ (s₀ + lb β μ)) (l μ₁ (s₀ + lb β μ₁)) < e / 4 := by
    have c : ContinuousAt (fun μ => l μ₁ (s₀ + lb β μ)) μ₁ := by
      refine ContinuousAt.comp (g := l μ₁) (f := fun μ => s₀ + (lb β μ : ℂ))
        (hl₁c.continuousAt (UnboundedPLYCylinder.isOpen_strip.mem_nhds (strip_add hs0 _))) ?_
      exact continuousAt_const.add (Complex.continuous_ofReal.continuousAt.comp hlbc)
    exact Metric.continuousAt_iff'.1 c _ (by positivity)
  filter_upwards [hclose, hinc, hμn, hlbc.eventually (gt_mem_nhds (lt_add_one (lb β μ₁)))] with μ h1 h2 hμ h3
  have hlbμ := lb_pos h hμ
  have hlb₁ := lb_pos h hμ₁
  have hp0 : s₀ ∈ P := ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩
  have hp1 : s₀ + lb β μ ∈ P := ⟨lb β μ, ⟨hlbμ.le, h3.le⟩, rfl⟩
  set q : ℂ → ℂ := fun s => E μ (exp s) / E μ₁ (exp s)
  have hqs : ∀ s ∈ P, q s ∈ slitPlane := fun s hs => by
    refine Or.inl ?_
    have := (abs_lt.1 ((abs_re_le_norm _).trans_lt (h1 s hs))).1
    simp only [sub_re, one_re] at this
    linarith [min_le_right (e / 8) (1 / 2 : ℝ)]
  have hqc : ContinuousOn q P := by
    have a1 : ContinuousOn (fun s => E μ (exp s)) P :=
      ((h.diff μ hμ).continuousOn).comp (by fun_prop) fun s hs => UnboundedPLYLin.exp_mem_uhp (hPs hs)
    have a2 : ContinuousOn (fun s => E μ₁ (exp s)) P :=
      ((h.diff μ₁ hμ₁).continuousOn).comp (by fun_prop) fun s hs => UnboundedPLYLin.exp_mem_uhp (hPs hs)
    exact a1.div a2 fun s hs => h.ne μ₁ hμ₁ _ (UnboundedPLYLin.exp_mem_uhp (hPs hs))
  have h4 := UnboundedPLYLin.lift_sub_log hPc (L := fun s => l μ s - l μ₁ s) (v := q) (κ := 1)
    (((hl μ hμ).1.continuousOn.mono hPs).sub (hl₁c.mono hPs)) hqc hqs (fun s hs => by
      rw [exp_sub, (hl μ hμ).2 s (hPs hs), (hl μ₁ hμ₁).2 s (hPs hs), one_mul]) hp1 hp0
  have h5 := (hν μ hμ).1 s₀ hs0
  have h6 := (hν μ₁ hμ₁).1 s₀ hs0
  have hlog : ∀ s ∈ P, ‖log (q s)‖ ≤ e / 4 := fun s hs => by
    have h7 := (h1 s hs).le
    have h8 := Complex.norm_log_one_add_half_le_self (z := q s - 1) (h7.trans (min_le_right _ _))
    rw [add_sub_cancel] at h8
    have := h7.trans (min_le_left _ _)
    linarith
  have e1 : ν μ - ν μ₁ = (l μ₁ (s₀ + lb β μ) - l μ₁ (s₀ + lb β μ₁)) + (log (q (s₀ + lb β μ)) - log (q s₀)) := by
    linear_combination h4 - h5 + h6
  rw [dist_eq_norm, e1]
  rw [dist_eq_norm] at h2
  have := norm_add_le (l μ₁ (s₀ + lb β μ) - l μ₁ (s₀ + lb β μ₁)) (log (q (s₀ + lb β μ)) - log (q s₀))
  have := norm_sub_le (log (q (s₀ + lb β μ))) (log (q s₀))
  linarith [hlog _ hp0, hlog _ hp1]

/-- The logarithm `ν(μ)` of `μ₋^k` given by Lemma 3.6 depends continuously on `μ`. -/
lemma AreaMap.exists_nu {k : ℕ} {mm : ℂ → ℂ} {E : ℂ → ℂ → ℂ} {β:ℂ→ℝ} (h : AreaMap k mm β E)
    (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖) : ∃ ν : ℂ → ℂ, ContinuousOn ν (ball 0 1) ∧ ∀ μ ∈ ball (0 : ℂ) 1,
      exp (ν μ) = mm μ ^ k ∧ ‖ν μ‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb β μ :=
  let ⟨ν, h1, h2⟩ := h.exists_nu' hmm; ⟨ν, h1, fun μ hμ => (h2 μ hμ).1⟩



/-- The branch is genuinely calibrated by ANY approach on which the
log and its area bound tend to zero. A degree-d boundary expansion
may be unbounded at the designated root; its product with the true
local old logarithm is what matters. -/
theorem calibrated_area_bound {k:ℕ}(hk:0<k){mm Z:ℂ→ℂ}{β:ℂ→ℝ}{E:ℂ→ℂ→ℂ}
    {ξ:ℂ}(hξ:ξ^k=1)(h:AreaMap k mm β E)
    (hmm:∀μ∈ball (0:ℂ) 1,1<‖mm μ‖)
    (hZ:ContinuousOn Z (ball 0 1))
    (hZm:∀μ∈ball (0:ℂ) 1,mm μ=ξ*exp (Z μ/(k:ℂ)^2))
    {l:Filter ℂ}[NeBot l](hl:∀ᶠ μ in l,μ∈ball (0:ℂ) 1)
    (hZlim:Tendsto Z l (𝓝 0))
    (hProd:Tendsto (fun μ=>2*Real.log ‖mm μ‖*lb β μ) l (𝓝 0)):
    ∀μ∈ball (0:ℂ) 1,‖Z μ‖^2≤2*lb β μ*(Z μ).re:=by
  obtain ⟨ν,hνc,hν⟩:=h.exists_nu hmm
  have hkC:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have hk0:(0:ℝ)<k:=by exact_mod_cast hk
  have hξn:‖ξ‖=1:=norm_eq_one_of_pow_eq_one hξ hk.ne'
  have hlog : ∀ μ ∈ ball (0 : ℂ) 1, Real.log ‖mm μ‖ = (Z μ).re / k ^ 2 := fun μ hμ => by
    rw [hZm μ hμ, norm_mul, hξn, one_mul, Complex.norm_exp, Real.log_exp]
    have : Z μ / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Z μ := by push_cast; ring
    rw [this, re_ofReal_mul]; ring
  have hexp : ∀ μ ∈ ball (0 : ℂ) 1, exp (ν μ - Z μ / k) = 1 := fun μ hμ => by
    rw [exp_sub, (hν μ hμ).1, hZm μ hμ, mul_pow, hξ, one_mul, ← exp_nat_mul]
    have : (k : ℂ) * (Z μ / k ^ 2) = Z μ / k := by field_simp
    rw [this, div_self (exp_ne_zero _)]
  have hconst : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ν x - Z x / k = ν y - Z y / k := fun x hx y hy => by
    have := UnboundedPLYLin.lift_sub_log (convex_ball (0 : ℂ) 1).isPreconnected (L := fun x => ν x - Z x / k) (v := fun _ => 1)
      (κ := 1) (hνc.sub (hZ.div_const _)) continuousOn_const (fun _ _ => one_mem_slitPlane)
      (fun x hx => by rw [hexp x hx, one_mul]) hx hy
    simpa using this
  have hνSq:Tendsto (fun x=>‖ν x‖^2) l (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hProd (Eventually.of_forall (fun x=>sq_nonneg ‖ν x‖)) (hl.mono (fun x hx=>(hν x hx).2))
  have hνlim:Tendsto ν l (𝓝 0):=by
    have h7 := (Real.continuous_sqrt.tendsto 0).comp hνSq
    rw [Real.sqrt_zero] at h7
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h7.congr fun x => ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hzero : ∀ x ∈ ball (0 : ℂ) 1, ν x = Z x / k := fun x hx => by
    have h1 : Tendsto (fun y => ν y - Z y / k) l (𝓝 (0 - 0 / k)) := hνlim.sub (hZlim.div_const _)
    have h2 : Tendsto (fun y => ν y - Z y / k) l (𝓝 (ν x - Z x / k)) :=
      tendsto_const_nhds.congr' (hl.mono (fun y hy=>hconst x hx y hy))
    have h3 := tendsto_nhds_unique h2 h1
    rw [zero_div, sub_zero] at h3
    exact sub_eq_zero.1 h3
  intro μ hμ
  have h1 := (hν μ hμ).2
  rw [hzero μ hμ, hlog μ hμ, norm_div, Complex.norm_natCast, div_pow] at h1
  have h2 : 2 * ((Z μ).re / k ^ 2) * lb β μ = 2 * lb β μ * (Z μ).re / k ^ 2 := by ring
  rw [h2] at h1
  exact (div_le_div_iff_of_pos_right (by positivity)).1 h1

/-- **`|μ₋ - 1| ≥ 1/(C l)`**, for `k ≤ k₀`; the constant depends on `k₀`, which is absolute in the proof of Lemma 5.3. -/
lemma away_of_area {k k₀ : ℕ} (hk : 2 ≤ k) (hk₀ : k ≤ k₀) {ξ Zv : ℂ} (hξ : IsPrimitiveRoot ξ k) {L : ℝ} (hL : 0 < L)
    (h : ‖Zv‖ ^ 2 ≤ 2 * L * Zv.re) : min (1 / (2 * (k₀ : ℝ))) (1 / (32 * L)) ≤ ‖ξ * exp (Zv / k ^ 2) - 1‖ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hξn : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hwn : ‖Zv / (k : ℂ) ^ 2‖ = ‖Zv‖ / k ^ 2 := by rw [norm_div, norm_pow, Complex.norm_natCast]
  by_cases hs : ‖Zv‖ ≤ k / 4
  · refine (min_le_left _ _).trans ?_
    have h1 : ‖Zv‖ / k ^ 2 ≤ 1 / (4 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 := Complex.norm_exp_sub_one_le (x := Zv / (k : ℂ) ^ 2) (by rw [hwn]; linarith)
    rw [hwn] at h3
    have h4:1/(k:ℝ)≤‖ξ-1‖:=by simpa using (ActualOrdinaryExponent.normalized_attachment_separation (d:=2) (by norm_num) hk hξn (by simpa using hξ))
    have e : ξ * exp (Zv / k ^ 2) - 1 = (ξ - 1) + ξ * (exp (Zv / k ^ 2) - 1) := by ring
    have h5 := norm_sub_le_norm_add (ξ - 1) (ξ * (exp (Zv / k ^ 2) - 1))
    rw [← e, norm_mul, hξn, one_mul] at h5
    have h6 : 1 / (2 * (k₀ : ℝ)) ≤ 1 / (2 * k) := by gcongr
    have h7 : 1 / (k : ℝ) - 2 * (1 / (4 * k)) = 1 / (2 * k) := by field_simp; ring
    linarith
  · push Not at hs
    refine (min_le_right _ _).trans ?_
    have h1 : (k : ℝ) ^ 2 / (32 * L) ≤ Zv.re := by
      rw [div_le_iff₀ (by positivity)]
      have : ((k : ℝ) / 4) ^ 2 ≤ ‖Zv‖ ^ 2 := by gcongr
      nlinarith
    have h2 : ‖ξ * exp (Zv / k ^ 2)‖ = Real.exp (Zv.re / k ^ 2) := by
      rw [norm_mul, hξn, one_mul, Complex.norm_exp]
      have : Zv / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Zv := by push_cast; ring
      rw [this, re_ofReal_mul]; congr 1; ring
    have h3 := norm_sub_norm_le (ξ * exp (Zv / k ^ 2)) 1
    rw [h2, norm_one] at h3
    have h4 := Real.add_one_le_exp (Zv.re / k ^ 2)
    have h5 : 1 / (32 * L) ≤ Zv.re / k ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = (k : ℝ) ^ 2 / (32 * L) := by ring
        _ ≤ _ := h1
    linarith


end GeneralMultibrot.UnboundedAreaLog
