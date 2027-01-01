/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Degree-general actual dynamical AreaMap assembly from pinned Section 8:
continuous local E and quotient injectivity by distinct actual basin
phases. Boundary scale is genuine selected β, not a quadratic formula. -/
module
public import GeneralMultibrot.UnboundedAreaLocalCoords
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedAreaBoundaryModel GeneralMultibrot.UnboundedAreaKoenigsParam
open GeneralMultibrot.UnboundedAreaActualTrap GeneralMultibrot.UnboundedAreaLocalCoords GeneralMultibrot.UnboundedAreaLog
namespace GeneralMultibrot.UnboundedAreaActualAssembly
set_option maxHeartbeats 3200000

lemma Bl_iter_mem {Bl:ℂ→ℂ→ℂ}{bet:ℂ→ℝ}(hB:Model Bl bet){μ z:ℂ}
    (hμ:μ∈ball (0:ℂ) 1)(hz:z∈ball (0:ℂ) 1)(i:ℕ):(Bl μ)^[i] z∈ball (0:ℂ) 1:=by
  induction i with
  | zero=>simpa using hz
  | succ i ih=>rw [iterate_succ_apply'];exact hB.maps μ hμ _ ih
lemma BasinData.iter {d n:ℕ}{c:ℂ}{Bl:ℂ→ℂ→ℂ}{bet:ℂ→ℝ}{μ:ℂ}{φ:ℂ→ℂ}
    (h:BasinData d n c (Bl μ) φ)(hB:Model Bl bet)(hμ:μ∈ball (0:ℂ) 1){z:ℂ}(hz:z∈ball 0 1)(i:ℕ):
    ((criticalIter d c)^[n])^[i] (φ z)=φ ((Bl μ)^[i] z):=by
  induction i with
  |zero=>simp
  |succ i ih=>rw [iterate_succ_apply',ih,h.eqn _ (Bl_iter_mem hB hμ hz i),iterate_succ_apply']
section
variable {d:ℕ} {Bl:ℂ→ℂ→ℂ} {bet:ℂ→ℝ} {ψ y : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n q r : ℕ}

/-- **The local form of `E`**: near `(μ₀, w₀)` there is a continuous function `e`, holomorphic in `w`, with
`y + χ (λ^{-rj} e) = φ (Φ (β^{-j} w))` for all `j ≥ j₀`. -/
theorem local_E (hB:Model Bl bet) (hn : 0 < n) (hqr : q * r = n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, BasinData d n (ψ μ) (Bl μ) (φ μ))
    (hJoint:ContinuousOn (fun p:ℂ × ℂ=>φ p.1 p.2) (ball 0 1×ˢball 0 1)) (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (criticalIter d (ψ μ))^[q] (y μ) = y μ) (hland : ∀ μ ∈ ball (0 : ℂ) 1, Land (φ μ) (y μ))
    {μ₀ : ℂ} {s ρ ρ' : ℝ} {Φ χ : ℂ → ℂ → ℂ} (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ (e : ℂ × ℂ → ℂ) (j₀ : ℕ), ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ ContinuousAt e p ∧
      DifferentiableAt ℂ (fun w => e (p.1, w)) p.2 ∧ ∀ j ≥ j₀, sc bet p.1 j p.2 ∈ ball (0 : ℂ) ρ ∧
        ((cycleMultiplier d (ψ p.1) (y p.1) q ^ r)⁻¹) ^ j * e p ∈ ball (0 : ℂ) ρ' ∧
        y p.1 + χ p.1 (((cycleMultiplier d (ψ p.1) (y p.1) q ^ r)⁻¹) ^ j * e p) = φ p.1 (Φ p.1 (sc bet p.1 j p.2)) := by
  have hμs : μ₀ ∈ ball μ₀ s := mem_ball_self L.s_pos
  have hμ₀ : μ₀ ∈ ball (0 : ℂ) 1 := L.sub hμs
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hψc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt ψ μ := fun μ hμ => (hψ.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hyc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt y μ := fun μ hμ => (hy.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hFn : ∀ μ ∈ ball (0 : ℂ) 1, (criticalIter d (ψ μ))^[n] (y μ) = y μ := fun μ hμ => by
    rw [← hqr, iterate_mul]
    exact (show IsFixedPt ((criticalIter d (ψ μ))^[q]) (y μ) from hf μ hμ).iterate r
  have hmn : ∀ μ ∈ ball (0 : ℂ) 1, cycleMultiplier d (ψ μ) (y μ) n = cycleMultiplier d (ψ μ) (y μ) q ^ r := fun μ hμ => by
    have hq:0<q:=Nat.pos_of_ne_zero (by intro hq; subst q; simp at hqr;omega)
    rw [←hqr,cycleMultiplier_multiple (show PeriodicPointOfPeriod d (ψ μ) (y μ) q from ⟨hq,hf μ hμ⟩)]
  set Λ : ℂ → ℂ := fun μ => cycleMultiplier d (ψ μ) (y μ) q ^ r
  have hΛ1 : ∀ μ ∈ ball μ₀ s, 1 < ‖Λ μ‖ := fun μ hμ => by
    simp only [Λ]; rw [norm_pow]; exact one_lt_pow₀ (L.rep μ hμ) hr0
  have hΛc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt Λ μ := fun μ hμ =>
    ContinuousAt.pow (f := fun μ => cycleMultiplier d (ψ μ) (y μ) q) (((continuous_cycleMultiplier_joint d q).continuousAt.comp ((hψc μ hμ).prodMk (hyc μ hμ)))) r
  set B := ‖Λ μ₀‖ + 1
  have hB2 : 2 < B := by have := hΛ1 μ₀ hμs; simp only [B]; linarith
  have hρ' := L.ρ'_pos
  set r₀ := ρ' / (8 * B)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀B : 4 * r₀ * B = ρ' / 2 := by simp only [r₀]; field_simp; ring
  have hr₀2 : 2 * r₀ < ρ' / 4 := by nlinarith
  obtain ⟨ε₀, hε₀, hT⟩ := trap hB hn hψ.continuousOn h hJoint hμ₀ (hFn μ₀ hμ₀) (hland μ₀ hμ₀) (by rw [hmn μ₀ hμ₀]; exact hΛ1 μ₀ hμs)
    L.s_pos L.sub L.Φc L.hΦ hw₀ hr₀
  obtain ⟨b, hb1, hb2⟩ := exists_between (hB.bet_gt _ hμ₀)
  have hb0 : 0 < b := by linarith
  obtain ⟨j₀, hj₀⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := b⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hb1)).eventually_le_const
    hε₀)).exists
  set x : ℕ → ℂ × ℂ → ℂ := fun j p => φ p.1 (Φ p.1 (sc bet p.1 j p.2)) - y p.1
  set ej : ℕ → ℂ × ℂ → ℂ := fun j p => Loc.X χ ρ' p.1 (x j p)
  refine ⟨fun p => Λ p.1 ^ j₀ * ej j₀ p, j₀, ?_⟩
  have e1 : ∀ᶠ μ in 𝓝 μ₀, ‖y μ - y μ₀‖ < r₀ ∧ ‖Λ μ‖ < B ∧ b < bet μ := by
    have h1 : ∀ᶠ μ in 𝓝 μ₀, ‖y μ - y μ₀‖ < r₀ := by
      have := ((hyc μ₀ hμ₀).sub continuousAt_const).norm (f := fun μ => y μ - y μ₀)
      exact this.eventually (gt_mem_nhds (by simpa using hr₀))
    exact h1.and (((hΛc μ₀ hμ₀).norm.eventually (gt_mem_nhds (lt_add_one _))).and
      ((hB.bet_cont _ hμ₀).eventually (lt_mem_nhds hb2)))
  filter_upwards [hT, (continuous_fst.tendsto (μ₀, w₀)).eventually e1] with p ⟨hp1, hp2, hp3⟩ ⟨hp4, hp5, hp6⟩
  have hp0 := L.sub hp1
  have hpn : ‖p.1‖ < 1 := by simpa using hp0
  have hΛ0 : Λ p.1 ≠ 0 := norm_pos_iff.1 (one_pos.trans (hΛ1 _ hp1))
  have hbp : 0 < bet p.1 := hb0.trans hp6
  -- the scaled points
  have hscale : ∀ j ≥ j₀, (bet p.1)⁻¹ ^ j ∈ Ioc (0 : ℝ) ε₀ := fun j hj => by
    refine ⟨by positivity, ?_⟩
    calc (bet p.1)⁻¹ ^ j ≤ b⁻¹ ^ j := by gcongr
      _ ≤ b⁻¹ ^ j₀ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb1.le) hj
      _ ≤ ε₀ := hj₀
  have hsc : ∀ j ≥ j₀, sc bet p.1 j p.2 ∈ ball (0 : ℂ) ρ := fun j hj => (hp3 _ (hscale j hj)).1
  have hin : ∀ j ≥ j₀, Φ p.1 (sc bet p.1 j p.2) ∈ ball (0 : ℂ) 1 := fun j hj => (L.hΦ _ hp1).maps _ (hsc j hj) (sc_im hB hpn j hp2)
  have hx : ∀ j ≥ j₀, ‖x j p‖ < 2 * r₀ := fun j hj => by
    have h1 := (hp3 _ (hscale j hj)).2
    have e : x j p = (φ p.1 (Φ p.1 (sc bet p.1 j p.2)) - y μ₀) - (y p.1 - y μ₀) := by simp only [x]; ring
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    have h1' : ‖φ p.1 (Φ p.1 (sc bet p.1 j p.2)) - y μ₀‖ < r₀ := h1
    linarith
  have hX : ∀ j ≥ j₀, ej j p ∈ ball (0 : ℂ) ρ' ∧ χ p.1 (ej j p) = x j p ∧ ‖ej j p‖ ≤ 2 * ‖x j p‖ := fun j hj =>
    L.X_spec hp1 ((hx j hj).trans hr₀2)
  have hstep : ∀ j ≥ j₀, Λ p.1 * ej (j + 1) p = ej j p := fun j hj => by
    have hj1 : j₀ ≤ j + 1 := by omega
    obtain ⟨a1, a2, a3⟩ := hX (j + 1) hj1
    have h1 : Λ p.1 * ej (j + 1) p ∈ ball (0 : ℂ) ρ' := by
      rw [mem_ball_zero_iff, norm_mul]
      have h2 := hx (j + 1) hj1
      calc _ ≤ B * (4 * r₀) := by gcongr; linarith
        _ < ρ' := by linarith
    refine L.injχ hp1 h1 (hX j hj).1 ?_
    have h2 := L.χ_iter hp1 r h1
    rw [hqr, a2, (show y p.1 + x (j + 1) p = φ p.1 (Φ p.1 (sc bet p.1 (j + 1) p.2)) by simp only [x]; ring),
      (h _ hp0).eqn _ (hin _ hj1), (L.hΦ _ hp1).eqn _ (hsc _ hj1) (by rw [sc_succ hB hpn]; exact hsc j hj), sc_succ hB hpn] at h2
    rw [(hX j hj).2.1]
    simp only [x]; rw [h2]; ring
  have hall : ∀ i, Λ p.1 ^ i * ej (j₀ + i) p = ej j₀ p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, ← add_assoc, hstep _ (by omega), ih]
  -- regularity
  have hsc_c : ContinuousAt (fun p : ℂ × ℂ => (p.1, sc bet p.1 j₀ p.2)) p := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (((bet p.1)⁻¹ ^ j₀ : ℝ) : ℂ)) p := by
      have h2 : ContinuousAt (fun p : ℂ × ℂ => bet p.1) p := ContinuousAt.comp (g := bet) (hB.bet_cont _ hp0) continuousAt_fst
      exact continuous_ofReal.continuousAt.comp ((h2.inv₀ hbp.ne').pow j₀)
    exact continuousAt_fst.prodMk (h1.mul continuousAt_snd)
  have hx_c : ContinuousAt (x j₀) p := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (p.1, Φ p.1 (sc bet p.1 j₀ p.2))) p :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := fun p : ℂ × ℂ => Φ p.1 p.2) (f := fun p : ℂ × ℂ => (p.1, sc bet p.1 j₀ p.2))
        (L.Φc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp1, hsc j₀ le_rfl⟩)) hsc_c)
    have h2 := ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun p : ℂ × ℂ => (p.1, Φ p.1 (sc bet p.1 j₀ p.2))) (x := p)
      ((hJoint.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp0,hin j₀ le_rfl⟩))) h1
    exact h2.sub (ContinuousAt.comp (g := y) (hyc _ hp0) continuousAt_fst)
  have hx4 := (hx j₀ le_rfl).trans hr₀2
  refine ⟨hp1, ?_, ?_, fun j hj => ⟨hsc j hj, ?_⟩⟩
  · refine ContinuousAt.mul (ContinuousAt.pow (ContinuousAt.comp (g := Λ) (hΛc _ hp0) continuousAt_fst) _) ?_
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ => Loc.X χ ρ' p.1 p.2) (f := fun p => (p.1, x j₀ p)) (L.X_cont hp1 hx4)
      (continuousAt_fst.prodMk hx_c)
  · have d1 : DifferentiableAt ℂ (fun w => Φ p.1 (sc bet p.1 j₀ w)) p.2 := DifferentiableAt.comp (g := Φ p.1) (f := fun w => sc bet p.1 j₀ w) p.2
      ((L.hΦ _ hp1).diff.differentiableAt (isOpen_ball.mem_nhds (hsc j₀ le_rfl))) (by unfold sc; fun_prop)
    have d2 : DifferentiableAt ℂ (fun w => φ p.1 (Φ p.1 (sc bet p.1 j₀ w))) p.2 :=
      DifferentiableAt.comp (g := φ p.1) (f := fun w => Φ p.1 (sc bet p.1 j₀ w)) p.2 ((h _ hp0).da (hin j₀ le_rfl)) d1
    have d3 : DifferentiableAt ℂ (fun w => x j₀ (p.1, w)) p.2 := d2.sub_const (y p.1)
    have d4 : DifferentiableAt ℂ (fun w => ej j₀ (p.1, w)) p.2 :=
      DifferentiableAt.comp (g := Loc.X χ ρ' p.1) (f := fun w => x j₀ (p.1, w)) p.2 (L.X_diff hp1 hx4) d3
    exact d4.const_mul (Λ p.1 ^ j₀)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e : (Λ p.1)⁻¹ ^ (j₀ + i) * (Λ p.1 ^ j₀ * ej j₀ p) = ej (j₀ + i) p := by
      rw [← hall i, inv_pow, pow_add]; field_simp
    change (Λ p.1)⁻¹ ^ (j₀ + i) * (Λ p.1 ^ j₀ * ej j₀ p) ∈ _ ∧ y p.1 + χ p.1 ((Λ p.1)⁻¹ ^ (j₀ + i) * (Λ p.1 ^ j₀ * ej j₀ p)) = _
    rw [e]
    refine ⟨(hX _ hj).1, ?_⟩
    rw [(hX _ hj).2.1]; simp only [x]; ring

/-- How `E μ` is made of the coordinates `Φ` of `B` at `1` and `χ` of `f^q` at `y`: `y + χ(κ^{-j} E(w)) = φ(Φ(β^{-j} w))` for large `j`,
`κ = λ^r`. -/
def ELink (d:ℕ)(Bl:ℂ→ℂ→ℂ)(bet:ℂ→ℝ)(c : ℂ) (φ : ℂ → ℂ) (q : ℕ) (μ y lam κ : ℂ) (E : ℂ → ℂ) : Prop := ∃ (ρ ρ' : ℝ) (Φ χ : ℂ → ℂ), PhiG Bl bet μ ρ Φ ∧ 0 < ρ' ∧
  DifferentiableOn ℂ χ (ball 0 ρ') ∧ χ 0 = 0 ∧ HasDerivAt χ 1 0 ∧
  (∀ v ∈ ball (0 : ℂ) ρ', lam * v ∈ ball (0 : ℂ) ρ' → (criticalIter d c)^[q] (y + χ v) = y + χ (lam * v)) ∧
  ∀ w : ℂ, 0 < w.im → ∀ᶠ j in atTop, sc bet μ j w ∈ ball (0 : ℂ) ρ ∧ (κ⁻¹) ^ j * E w ∈ ball (0 : ℂ) ρ' ∧ y + χ ((κ⁻¹) ^ j * E w) = φ (Φ (sc bet μ j w))

/-- **[Jas26b, Appendix B.3]**, with joint continuity: the map `E`. Here `f^q` fixes the landing point `y(μ)` of the arm of `D_0`, with multiplier
`λ(μ)`, and `n = q r`. -/
theorem exists_areaMap (hB:Model Bl bet) (hn : 0 < n) (hqr : q * r = n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, BasinData d n (ψ μ) (Bl μ) (φ μ))
    (hJoint:ContinuousOn (fun p:ℂ × ℂ=>φ p.1 p.2) (ball 0 1×ˢball 0 1)) (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (criticalIter d (ψ μ))^[q] (y μ) = y μ) (hland : ∀ μ ∈ ball (0 : ℂ) 1, Land (φ μ) (y μ))
    (hyf : ∀ μ ∈ ball (0 : ℂ) 1, y μ ∉ φ μ '' ball 0 1) (hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖cycleMultiplier d (ψ μ) (y μ) q‖) :
    ∃ E : ℂ → ℂ → ℂ, AreaMap r (fun μ => cycleMultiplier d (ψ μ) (y μ) q) bet E ∧
      ∀ μ ∈ ball (0 : ℂ) 1, ELink d Bl bet (ψ μ) (φ μ) q μ (y μ) (cycleMultiplier d (ψ μ) (y μ) q) (cycleMultiplier d (ψ μ) (y μ) q ^ r) (E μ) := by
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hdat : ∀ μ, ∃ (s ρ ρ' : ℝ) (Φ χ : ℂ → ℂ → ℂ), μ ∈ ball (0 : ℂ) 1 → Loc d Bl bet ψ y q μ s ρ ρ' Φ χ := fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨s, ρ, ρ', Φ, χ, L⟩ := exists_loc hB hψ hy hf hrep hμ
      exact ⟨s, ρ, ρ', Φ, χ, fun _ => L⟩
    · exact ⟨0, 0, 0, 0, 0, fun a => absurd a hμ⟩
  choose s ρ ρ' Φ χ hL using hdat
  set l : ℂ → ℂ := fun μ => cycleMultiplier d (ψ μ) (y μ) q
  set E : ℂ → ℂ → ℂ := fun μ w => limUnder atTop fun j : ℕ => (φ μ (Φ μ μ (sc bet μ j w)) - y μ) / ((l μ ^ r)⁻¹) ^ j
  have hl1 : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖l μ ^ r‖ := fun μ hμ => by rw [norm_pow]; exact one_lt_pow₀ (hrep μ hμ) hr0
  -- `E` has the local form
  have key : ∀ μ₀ ∈ ball (0 : ℂ) 1, ∀ w₀ : ℂ, 0 < w₀.im → ∃ (e : ℂ × ℂ → ℂ) (j₀ : ℕ), ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀),
      p.1 ∈ ball μ₀ (s μ₀) ∧ ContinuousAt e p ∧ DifferentiableAt ℂ (fun w => e (p.1, w)) p.2 ∧ E p.1 p.2 = e p ∧ ∀ j ≥ j₀,
        sc bet p.1 j p.2 ∈ ball (0 : ℂ) (ρ μ₀) ∧ ((l p.1 ^ r)⁻¹) ^ j * e p ∈ ball (0 : ℂ) (ρ' μ₀) ∧
        y p.1 + χ μ₀ p.1 (((l p.1 ^ r)⁻¹) ^ j * e p) = φ p.1 (Φ μ₀ p.1 (sc bet p.1 j p.2)) := by
    intro μ₀ hμ₀ w₀ hw₀
    have L := hL μ₀ hμ₀
    obtain ⟨e, j₀, H⟩ := local_E hB hn hqr hψ h hJoint hy hf hland L hw₀
    refine ⟨e, j₀, H.mono fun p ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, ?_, a4⟩⟩
    have hp0 := L.sub a1
    have hpn : ‖p.1‖ < 1 := by simpa using hp0
    have hΛ := hl1 p.1 hp0
    have hΛ0 : l p.1 ^ r ≠ 0 := norm_pos_iff.1 (one_pos.trans hΛ)
    have h1 : Tendsto (fun j : ℕ => ((l p.1 ^ r)⁻¹) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hΛ)
    have h2 := tendsto_quot (L.χ1 _ a1) (L.χ0 _ a1) h1 (Eventually.of_forall fun j => pow_ne_zero _ (inv_ne_zero hΛ0)) (e p)
    rw [one_mul] at h2
    refine Tendsto.limUnder_eq (h2.congr' ?_)
    have hU := (sc_tendsto hB hpn p.2).eventually (PhiG.unique hB hpn ((hL p.1 hp0).hΦ p.1 (mem_ball_self (hL p.1 hp0).s_pos)) (L.hΦ _ a1))
    filter_upwards [hU, eventually_ge_atTop j₀] with j hj hj'
    rw [hj, ← (a4 j hj').2.2, add_sub_cancel_left]
  -- at one parameter
  have key1 : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → ∀ᶠ j in atTop, sc bet μ j w ∈ ball (0 : ℂ) (ρ μ) ∧
      ((l μ ^ r)⁻¹) ^ j * E μ w ∈ ball (0 : ℂ) (ρ' μ) ∧ y μ + χ μ μ (((l μ ^ r)⁻¹) ^ j * E μ w) = φ μ (Φ μ μ (sc bet μ j w)) := by
    intro μ hμ w hw
    obtain ⟨e, j₀, H⟩ := key μ hμ w hw
    obtain ⟨-, -, -, a3, a4⟩ := H.self_of_nhds
    simp only at a3 a4
    rw [a3]
    exact (eventually_ge_atTop j₀).mono a4
  have hLμ : ∀ μ ∈ ball (0 : ℂ) 1, μ ∈ ball μ (s μ) := fun μ hμ => mem_ball_self (hL μ hμ).s_pos
  have hΦm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → ∀ j, sc bet μ j w ∈ ball (0 : ℂ) (ρ μ) → Φ μ μ (sc bet μ j w) ∈ ball (0 : ℂ) 1 :=
    fun μ hμ w hw j hj => ((hL μ hμ).hΦ μ (hLμ μ hμ)).maps _ hj (sc_im hB (by simpa using hμ) j hw)
  -- the injectivity relation with exponent `i ≥ 0`
  have hinj : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w w' : ℂ, 0 < w.im → 0 < w'.im → ∀ i : ℕ, E μ w = l μ ^ i * E μ w' →
      ∃ a : ℕ, w / w' = (bet μ : ℂ) ^ a := by
    intro μ hμ w w' hw hw' i he
    have hμn : ‖μ‖ < 1 := by simpa using hμ
    have L := hL μ hμ
    have hP := L.hΦ μ (hLμ μ hμ)
    have hN := h μ hμ
    set a := q * i / n
    have hsm : ∀ᶠ j in atTop, (bet μ : ℂ) ^ a * sc bet μ j w' ∈ ball (0 : ℂ) (ρ μ) := by
      have := (sc_tendsto hB hμn w').const_mul ((bet μ : ℂ) ^ a)
      rw [mul_zero] at this
      exact this.eventually (ball_mem_nhds _ hP.pos)
    obtain ⟨j, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1⟩ := ((key1 μ hμ w hw).and ((key1 μ hμ w' hw').and hsm)).exists
    have e1 : ((l μ ^ r)⁻¹) ^ j * E μ w = l μ ^ i * (((l μ ^ r)⁻¹) ^ j * E μ w') := by rw [he]; ring
    have h1 := L.χ_iter (hLμ μ hμ) i (v := ((l μ ^ r)⁻¹) ^ j * E μ w') (by
      change l μ ^ i * _ ∈ _
      rw [← e1]; exact a2)
    change _ = y μ + χ μ μ (l μ ^ i * _) at h1
    rw [← e1, a3, b3] at h1
    have hb' := hΦm μ hμ w' hw' j b1
    have hb := hΦm μ hμ w hw j a1
    have h2 : q * i = q * i % n + n * a := (Nat.mod_add_div _ _).symm
    rw [h2, iterate_add_apply, iterate_mul, BasinData.iter hN hB hμ hb'] at h1
    have hb'' := Bl_iter_mem hB hμ hb' a
    rcases Nat.eq_zero_or_pos (q * i % n) with h3 | h3
    · rw [h3, iterate_zero, id] at h1
      have h4 := hN.inj hb'' hb h1
      rw [UnboundedAreaLocalCoords.PhiG.iter hB hμn hP a c1] at h4
      have h5 := hP.inj c1 a1 h4
      refine ⟨a, ?_⟩
      have hw0 : w' ≠ 0 := fun e => by rw [e] at hw'; simp at hw'
      have hs0 : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < bet μ := one_pos.trans (hB.bet_gt _ hμ)
        refine ofReal_ne_zero.2 ?_; positivity
      rw [div_eq_iff hw0]
      simp only [sc] at h5
      exact mul_left_cancel₀ hs0 (by linear_combination -h5)
    · exact absurd ⟨_, hb, h1.symm⟩ (hN.disj _ h3 (Nat.mod_lt _ hn) _ hb'')
  have hE0 : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → E μ w ≠ 0 := fun μ hμ w hw h0 => by
    obtain ⟨j, a1, -, a3⟩ := (key1 μ hμ w hw).exists
    rw [h0, mul_zero, (hL μ hμ).χ0 μ (hLμ μ hμ), add_zero] at a3
    exact hyf μ hμ (a3 ▸ ⟨_, hΦm μ hμ w hw j a1, rfl⟩)
  refine ⟨E, ⟨hB.bet_gt,(fun μ hμ=>(hB.bet_cont μ hμ).continuousWithinAt),fun μ hμ w hw => ?_, fun μ hμ w hw => hE0 μ hμ w hw, fun μ hμ w hw => ?_, fun μ hμ w hw w' hw' j he => ?_, fun p hp => ?_⟩,
    fun μ hμ => ⟨ρ μ, ρ' μ, Φ μ μ, χ μ μ, (hL μ hμ).hΦ μ (hLμ μ hμ), (hL μ hμ).ρ'_pos, (hL μ hμ).χd μ (hLμ μ hμ), (hL μ hμ).χ0 μ (hLμ μ hμ),
      (hL μ hμ).χ1 μ (hLμ μ hμ), (hL μ hμ).χe μ (hLμ μ hμ), key1 μ hμ⟩⟩
  · obtain ⟨e, j₀, H⟩ := key μ hμ w hw
    have h1 : (fun w' => E μ w') =ᶠ[𝓝 w] fun w' => e (μ, w') := by
      have : Tendsto (fun w' : ℂ => (μ, w')) (𝓝 w) (𝓝 (μ, w)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      exact (this.eventually H).mono fun w' hw' => hw'.2.2.2.1
    exact (H.self_of_nhds.2.2.1.congr_of_eventuallyEq h1).differentiableWithinAt
  · -- scaling
    have hμn : ‖μ‖ < 1 := by simpa using hμ
    have hβ : 0 < bet μ := one_pos.trans (hB.bet_gt _ hμ)
    have hβw : 0 < ((bet μ : ℂ) * w).im := by rw [im_ofReal_mul]; exact mul_pos hβ hw
    have hΛ0 : l μ ^ r ≠ 0 := norm_pos_iff.1 (one_pos.trans (hl1 μ hμ))
    obtain ⟨j, ⟨a1, a2, a3⟩, b1⟩ := ((key1 μ hμ w hw).and
      ((tendsto_add_atTop_nat 1).eventually (key1 μ hμ _ hβw))).exists
    obtain ⟨b1, b2, b3⟩ := b1
    have e : sc bet μ (j + 1) ((bet μ : ℂ) * w) = sc bet μ j w := by rw [← sc_succ hB hμn j w]; simp only [sc]; ring
    rw [e, ← a3] at b3
    have h1 := (hL μ hμ).injχ (hLμ μ hμ) b2 a2 (add_left_cancel b3)
    change E μ ((bet μ : ℂ) * w) = l μ ^ r * E μ w
    rw [pow_succ, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (pow_ne_zero j (inv_ne_zero hΛ0)) h1
    rw [← h2, mul_inv_cancel_left₀ hΛ0]
  · change ∃ i : ℤ, w / w' = (bet μ : ℂ) ^ i
    change _ = l μ ^ j at he
    have hl0 : l μ ≠ 0 := norm_pos_iff.1 (one_pos.trans (hrep μ hμ))
    obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [zpow_natCast, div_eq_iff (hE0 μ hμ w' hw')] at he
      obtain ⟨a, ha⟩ := hinj μ hμ w w' hw hw' i he
      exact ⟨a, by rw [ha, zpow_natCast]⟩
    · have he' : E μ w' = l μ ^ i * E μ w := by
        rw [zpow_neg, zpow_natCast, div_eq_iff (hE0 μ hμ w' hw')] at he
        rw [he, mul_inv_cancel_left₀ (pow_ne_zero _ hl0)]
      obtain ⟨a, ha⟩ := hinj μ hμ w' w hw' hw i he'
      exact ⟨-a, by rw [zpow_neg, zpow_natCast, ← ha, inv_div]⟩
  · obtain ⟨e, j₀, H⟩ := key p.1 hp.1 p.2 hp.2
    have h1 : (fun p : ℂ × ℂ => E p.1 p.2) =ᶠ[𝓝 p] e := H.mono fun p' hp' => hp'.2.2.2.1
    exact (H.self_of_nhds.2.1.congr_of_eventuallyEq h1).continuousWithinAt

end
end GeneralMultibrot.UnboundedAreaActualAssembly
