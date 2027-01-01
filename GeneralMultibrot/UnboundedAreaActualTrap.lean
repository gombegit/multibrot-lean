/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
General-degree actual dynamical repelling trap from pinned AreaMap §7,
actual physical polynomial iteration with any true boundary chart,
continuous normalized basin family, and selected sectorial access. -/
module
public import GeneralMultibrot.UnboundedAreaBoundaryModel
public import GeneralMultibrot.UnboundedAreaLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedAreaBoundaryModel
namespace GeneralMultibrot.UnboundedAreaActualTrap
set_option maxHeartbeats 2200000
variable {Bl:ℂ→ℂ→ℂ} {bet:ℂ→ℝ}
structure BasinData (d n:ℕ)(c:ℂ)(B φ:ℂ→ℂ):Prop where
  diff:DifferentiableOn ℂ φ (ball 0 1)
  inj:InjOn φ (ball 0 1)
  eqn:∀w∈ball 0 1,(criticalIter d c)^[n] (φ w)=φ (B w)
  disj:∀j:ℕ,0<j→j<n→∀w∈ball 0 1,(criticalIter d c)^[j] (φ w)∉φ '' ball 0 1
lemma BasinData.da {d n:ℕ}{c:ℂ}{B φ:ℂ→ℂ}(h:BasinData d n c B φ){w:ℂ}(hw:w∈ball 0 1):DifferentiableAt ℂ φ w:=h.diff.differentiableAt (isOpen_ball.mem_nhds hw)
/-- `b_0⁻¹` has the sectorial limit `y` at `1`: "the arm of `D_0` lands at `y`". -/
def Land (φ : ℂ → ℂ) (y : ℂ) : Prop := ∀ w₀ : ℂ, 0 < w₀.im → Tendsto (fun p : ℝ × ℂ => φ (pt p.1 p.2)) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 y)

lemma tendsto_ofReal_zero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); rwa [ofReal_zero] at this

lemma PhiG.land {μ : ℂ} {ρ : ℝ} {Φ φ : ℂ → ℂ} {y : ℂ} (h : PhiG Bl bet μ ρ Φ) (hy : Land φ y) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun t : ℝ => φ (Φ (t * w))) (𝓝[>] 0) (𝓝 y) := by
  have h1 : HasDerivAt (fun u => (Φ u - 1) / I) 1 0 := by
    have := (h.der.sub_const 1).div_const I; rwa [div_self I_ne_zero] at this
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.2 (ne_of_gt ht)
  have h2 := tendsto_quot h1 (by simp [h.zero]) tendsto_ofReal_zero hne w
  rw [one_mul] at h2
  refine ((hy w hw).comp (tendsto_id.prodMk h2)).congr' ?_
  filter_upwards [hne] with t ht
  simp only [comp_apply, id, pt]
  congr 1; field_simp; ring

/-- **The trap.** Let the arm of the basin at `μ₀` land at the repelling point `y₀`. Then for all parameters near `μ₀` and all `w` near `w₀`,
the curves `t ↦ φ_μ(Φ_μ(t w))`, `0 < t ≤ ε₀`, stay near `y₀`. -/
theorem trap {d:ℕ}(hB:Model Bl bet) {ψ : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hψ : ContinuousOn ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, BasinData d n (ψ μ) (Bl μ) (φ μ))
    (hJoint:ContinuousOn (fun p:ℂ × ℂ=>φ p.1 p.2) (ball 0 1×ˢball 0 1)) {μ₀ y₀ : ℂ} (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) (hf : (criticalIter d (ψ μ₀))^[n] y₀ = y₀)
    (hland : Land (φ μ₀) y₀) (hrep : 1 < ‖cycleMultiplier d (ψ μ₀) y₀ n‖) {s ρ : ℝ} {Φ : ℂ → ℂ → ℂ} (hs : 0 < s) (hsb : ball μ₀ s ⊆ ball 0 1)
    (hΦc : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ)) (hΦ : ∀ μ ∈ ball μ₀ s, PhiG Bl bet μ ρ (Φ μ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ 0 < p.2.im ∧ ∀ t ∈ Ioc (0 : ℝ) ε₀, (t : ℂ) * p.2 ∈ ball (0 : ℂ) ρ ∧
      ‖φ p.1 (Φ p.1 (t * p.2)) - y₀‖ < r := by
  have hμs : μ₀ ∈ ball μ₀ s := mem_ball_self hs
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hρ := (hΦ μ₀ hμs).pos
  have hψc : ContinuousAt ψ μ₀ := hψ.continuousAt (isOpen_ball.mem_nhds hμ₀)
  -- expansion
  obtain ⟨q, hq1, hq2⟩ := exists_between hrep
  have hF : HasDerivAt (criticalIter d (ψ μ₀))^[n] (cycleMultiplier d (ψ μ₀) y₀ n) y₀ := hasDerivAt_orbitPoint d (ψ μ₀) y₀ n
  have hexp : ∀ᶠ z in 𝓝 y₀, q * ‖z - y₀‖ ≤ ‖(criticalIter d (ψ μ₀))^[n] z - y₀‖ := by
    filter_upwards [hF.isLittleO.def (sub_pos.2 hq2)] with z hz
    rw [hf, smul_eq_mul] at hz
    have h1 := norm_sub_norm_le ((z - y₀) * cycleMultiplier d (ψ μ₀) y₀ n) ((z - y₀) * cycleMultiplier d (ψ μ₀) y₀ n - ((criticalIter d (ψ μ₀))^[n] z - y₀))
    rw [sub_sub_cancel, norm_sub_rev _ ((criticalIter d (ψ μ₀))^[n] z - y₀), norm_mul] at h1
    linarith
  obtain ⟨r₂, hr₂, H⟩ := Metric.eventually_nhds_iff_ball.1 hexp
  set r₁ := min r (r₂ / 2)
  have hr₁ : 0 < r₁ := by positivity
  have hr₁2 : r₁ < r₂ := by have := min_le_right r (r₂ / 2); simp only [r₁]; linarith
  have hnear : ∀ᶠ μ in 𝓝 μ₀, ∀ z ∈ closedBall y₀ r₁, ‖(criticalIter d (ψ μ))^[n] z - (criticalIter d (ψ μ₀))^[n] z‖ < (q - 1) * r₁ := by
    refine (isCompact_closedBall y₀ r₁).eventually_forall_of_forall_eventually fun z _ => ?_
    have c1 : ContinuousAt (fun p : ℂ × ℂ => (criticalIter d (ψ p.1))^[n] p.2) (μ₀, z) :=
      (continuous_orbitPoint_joint d n).continuousAt.comp ((hψc.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
    have c2 : ContinuousAt (fun p : ℂ × ℂ => (criticalIter d (ψ μ₀))^[n] p.2) (μ₀, z) :=
      (continuous_orbitPoint_joint d n).continuousAt.comp (continuousAt_const.prodMk continuous_snd.continuousAt)
    have c3 : ContinuousAt (fun p : ℂ × ℂ => ‖(criticalIter d (ψ p.1))^[n] p.2 - (criticalIter d (ψ μ₀))^[n] p.2‖) (μ₀, z) := (c1.sub c2).norm
    refine c3.eventually (gt_mem_nhds ?_)
    simp only [sub_self, norm_zero]
    exact mul_pos (by linarith) hr₁
  -- the scale
  have hL := PhiG.land (hΦ μ₀ hμs) hland hw₀
  have hL2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖φ μ₀ (Φ μ₀ (t * w₀)) - y₀‖ < r₁ := by
    have := (hL.sub_const y₀).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const hr₁
  have hL3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (‖w₀‖ + 1) < ρ := by
    have : Tendsto (fun t : ℝ => t * (‖w₀‖ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (‖w₀‖ + 1)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact this.eventually_lt_const hρ
  obtain ⟨ε₀, hε₀, Hε⟩ : ∃ ε₀ > 0, ∀ t ∈ Ioc (0 : ℝ) ε₀, ‖φ μ₀ (Φ μ₀ (t * w₀)) - y₀‖ < r₁ ∧ t * (‖w₀‖ + 1) < ρ := by
    obtain ⟨e, he, he'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (hL2.and hL3)
    exact ⟨e, he, fun t ht => he' ht⟩
  set b := bet μ₀ + 1
  have hb : 1 < b := by have := hB.bet_gt _ hμ₀; simp only [b]; linarith
  have hb0 : 0 < b := by linarith
  have hT : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), ∀ t ∈ Icc (ε₀ / b) ε₀, ‖φ p.1 (Φ p.1 (t * p.2)) - y₀‖ < r₁ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    obtain ⟨h1, h2⟩ := Hε t ⟨ht0, ht.2⟩
    have hmem : (t : ℂ) * w₀ ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; nlinarith
    have hmem' : Φ μ₀ (t * w₀) ∈ ball (0 : ℂ) 1 := (hΦ μ₀ hμs).maps _ hmem (by rw [im_ofReal_mul]; positivity)
    have c1 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ => Φ q.1.1 (q.2 * q.1.2)) ((μ₀, w₀), t) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => Φ p.1 p.2) (f := fun q : (ℂ × ℂ) × ℝ => (q.1.1, (q.2 : ℂ) * q.1.2))
        (hΦc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hμs, hmem⟩)) (by fun_prop)
    have c2 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ => φ q.1.1 (Φ q.1.1 (q.2 * q.1.2))) ((μ₀, w₀), t) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun q : (ℂ × ℂ) × ℝ => (q.1.1, Φ q.1.1 (q.2 * q.1.2)))
        (hJoint.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hμ₀,hmem'⟩)) (ContinuousAt.prodMk (by fun_prop) c1)
    exact (c2.sub continuousAt_const).norm.eventually (gt_mem_nhds h1)
  refine ⟨ε₀, hε₀, ?_⟩
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ (∀ z ∈ closedBall y₀ r₁, ‖(criticalIter d (ψ p.1))^[n] z - (criticalIter d (ψ μ₀))^[n] z‖ < (q - 1) * r₁) ∧
      bet p.1 < b := (continuous_fst.tendsto (μ₀, w₀)).eventually ((isOpen_ball.eventually_mem hμs).and
        (hnear.and ((hB.bet_cont _ hμ₀).eventually (gt_mem_nhds (lt_add_one _)))))
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), 0 < p.2.im ∧ ‖p.2‖ < ‖w₀‖ + 1 := (continuous_snd.tendsto (μ₀, w₀)).eventually
    ((continuous_im.continuousAt.eventually (lt_mem_nhds hw₀)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))))
  filter_upwards [hT, e1, e2] with p hp1 ⟨hp2, hp3, hp4⟩ ⟨hp5, hp6⟩
  have hmem : ∀ t ∈ Ioc (0 : ℝ) ε₀, (t : ℂ) * p.2 ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left hp6.le ht.1.le).trans_lt (Hε t ht).2
  refine ⟨hp2, hp5, fun t ht => ⟨hmem t ht, lt_of_lt_of_le ?_ (min_le_left r (r₂ / 2))⟩⟩
  have hpn : ‖p.1‖ < 1 := by simpa using hsb hp2
  have hP := hΦ p.1 hp2
  have hN := h p.1 (hsb hp2)
  have hβ := hB.bet_gt _ (hsb hp2)
  set γ : ℝ → ℂ := fun t => φ p.1 (Φ p.1 (t * p.2)) - y₀
  have hin : ∀ t ∈ Ioc (0 : ℝ) ε₀, Φ p.1 (t * p.2) ∈ ball (0 : ℂ) 1 := fun t ht =>
    hP.maps _ (hmem t ht) (by rw [im_ofReal_mul]; exact mul_pos ht.1 hp5)
  have hγc : ∀ t ∈ Ioc (0 : ℝ) ε₀, ContinuousAt γ t := fun t ht => by
    have c1 : ContinuousAt (fun t : ℝ => Φ p.1 (t * p.2)) t :=
      ContinuousAt.comp (g := Φ p.1) (f := fun t : ℝ => (t : ℂ) * p.2) (hP.diff.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).continuousAt (by fun_prop)
    exact (ContinuousAt.comp (g := φ p.1) (f := fun t : ℝ => Φ p.1 (t * p.2)) (hN.da (hin t ht)).continuousAt c1).sub continuousAt_const
  by_contra! hcon
  -- the largest bad parameter
  have htb : t < ε₀ / b := by
    by_contra! h1
    exact absurd (hp1 t ⟨h1, ht.2⟩) (not_lt.2 hcon)
  set A := Icc t ε₀ ∩ {x | r₁ ≤ ‖γ x‖}
  have hsubI : Icc t ε₀ ⊆ Ioc 0 ε₀ := fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have hAc : IsCompact A := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed (f := fun x => ‖γ x‖)
      (fun x hx => (hγc x (hsubI hx)).norm.continuousWithinAt) isClosed_Icc isClosed_Ici
  obtain ⟨x, hxA, hxm⟩ := hAc.exists_isGreatest ⟨t, ⟨le_rfl, ht.2⟩, hcon⟩
  have hx0 := (hsubI hxA.1).1
  have hxb : x < ε₀ / b := by
    by_contra! h1
    exact absurd (hp1 x ⟨h1, hxA.1.2⟩) (not_lt.2 hxA.2)
  have hxε : bet p.1 * x ≤ ε₀ := by
    rw [lt_div_iff₀ hb0] at hxb
    nlinarith
  have hxlt : x < bet p.1 * x := by nlinarith
  have hbig : ∀ x', x < x' → x' ≤ ε₀ → ‖γ x'‖ < r₁ := fun x' h1 h2 => by
    by_contra! h3
    exact absurd (hxm ⟨⟨hxA.1.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  have hxle : ‖γ x‖ ≤ r₁ := by
    have h1 : Tendsto (fun x => ‖γ x‖) (𝓝[>] x) (𝓝 ‖γ x‖) := (hγc x (hsubI hxA.1)).norm.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hxlt] with x' hx'
    exact (hbig x' hx'.1 (hx'.2.le.trans hxε)).le
  have hstep : (criticalIter d (ψ p.1))^[n] (φ p.1 (Φ p.1 (x * p.2))) = φ p.1 (Φ p.1 ((bet p.1 * x : ℝ) * p.2)) := by
    have e : (bet p.1 : ℂ) * (x * p.2) = ((bet p.1 * x : ℝ) : ℂ) * p.2 := by push_cast; ring
    rw [hN.eqn _ (hin x (hsubI hxA.1)), hP.eqn _ (hmem x (hsubI hxA.1)) (by rw [e]; exact hmem _ ⟨hx0.trans hxlt, hxε⟩), e]
  set z := φ p.1 (Φ p.1 (x * p.2))
  have hz : z ∈ closedBall y₀ r₁ := by rw [mem_closedBall_iff_norm]; exact hxle
  have h1 := hbig _ hxlt hxε
  have h1' : ‖(criticalIter d (ψ p.1))^[n] z - y₀‖ < r₁ := by rw [hstep]; exact h1
  have h2 := hp3 z hz
  have h3 := H z (closedBall_subset_ball hr₁2 hz)
  have h4 : ‖(criticalIter d (ψ μ₀))^[n] z - y₀‖ ≤ ‖(criticalIter d (ψ p.1))^[n] z - y₀‖ + ‖(criticalIter d (ψ p.1))^[n] z - (criticalIter d (ψ μ₀))^[n] z‖ := by
    have : (criticalIter d (ψ μ₀))^[n] z - y₀ = ((criticalIter d (ψ p.1))^[n] z - y₀) - ((criticalIter d (ψ p.1))^[n] z - (criticalIter d (ψ μ₀))^[n] z) := by ring
    rw [this]; exact norm_sub_le _ _
  have h5 : r₁ ≤ ‖z - y₀‖ := hxA.2
  nlinarith




/-- A genuine individually continuous closed phase chart has the
sectorial interior landing required by the actual repelling trap. -/
theorem land_closed {φ:ℂ→ℂ}{y:ℂ}(hφ:ContinuousOn φ (closedBall (0:ℂ) 1))(h1:φ 1=y):Land φ y:=by
  intro w hwi
  have hPt:ContinuousAt (fun p:ℝ × ℂ=>pt p.1 p.2) (0,w):=by unfold pt;fun_prop
  have hTF:Tendsto id (𝓝[>] (0:ℝ)×ˢ𝓝 w) (𝓝 (0,w)):=tendsto_id'.2 (by
    rw [nhds_prod_eq];exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have hT:Tendsto (fun p:ℝ × ℂ=>pt p.1 p.2) (𝓝[>] (0:ℝ)×ˢ𝓝 w) (𝓝 1):=by
    simpa [pt] using hPt.tendsto.comp hTF
  obtain ⟨r,hr,hR⟩:=pt_ev hwi
  have hEv:∀ᶠ p:ℝ × ℂ in 𝓝[>] (0:ℝ)×ˢ𝓝 w,pt p.1 p.2∈closedBall (0:ℂ) 1:=by
    filter_upwards [hR.prod_mk (ball_mem_nhds _ hr)] with p hp
    exact ball_subset_closedBall (hp.1 _ hp.2)
  have hTw:Tendsto (fun p:ℝ × ℂ=>pt p.1 p.2) (𝓝[>] (0:ℝ)×ˢ𝓝 w) (𝓝[closedBall (0:ℂ) 1] 1):=tendsto_nhdsWithin_iff.2 ⟨hT,hEv⟩
  have hh:=(hφ 1 (by simp)).tendsto.comp hTw
  rw [h1] at hh
  exact hh

/-- The literal physical repelling branch identifies a locally
continued boundary angle, without assuming joint continuity of the
closed Riemann maps across varying parameters. -/
theorem actual_boundary_landing_local_match {d n:ℕ}(hB:Model Bl bet)(hn:0<n)
    {ψ W:ℂ→ℂ}{φ:ℂ→ℂ→ℂ}(hψ:ContinuousOn ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, BasinData d n (ψ μ) (Bl μ) (φ μ))
    (hJoint:ContinuousOn (fun p:ℂ × ℂ=>φ p.1 p.2) (ball 0 1×ˢball 0 1))
    {μ₀:ℂ}(hμ₀:μ₀∈ball (0:ℂ) 1)
    (hW:ContinuousOn W (ball 0 1))(hWP:∀μ∈ball (0:ℂ) 1,orbitPoint d (ψ μ) (W μ) n=W μ)
    (hRep:1<‖cycleMultiplier d (ψ μ₀) (W μ₀) n‖)
    (hClosed:∀μ∈ball (0:ℂ) 1,ContinuousOn (φ μ) (closedBall 0 1))
    (hFix:∀μ∈ball (0:ℂ) 1,orbitPoint d (ψ μ) (φ μ 1) n=φ μ 1)
    (hBase:φ μ₀ 1=W μ₀):∀ᶠ μ in 𝓝 μ₀,φ μ 1=W μ:=by
  have hNe:cycleMultiplier d (ψ μ₀) (W μ₀) n≠1:=by intro he;rw [he,norm_one] at hRep;exact (lt_irrefl _ hRep)
  obtain ⟨r,hr,hUnique⟩:=Metric.eventually_nhds_iff_ball.1 (UnboundedParameterChart.simplePeriodic_unique_near hNe)
  obtain ⟨s,ρ,Φ,hs,hsSub,hρ,hΦc,hΦ⟩:=exists_PhiG hB hμ₀ (V := univ) univ_mem
  have hSub:ball μ₀ s⊆ball (0:ℂ) 1:=fun x hx=>(hsSub hx).2
  have hLand:=land_closed (hClosed μ₀ hμ₀) hBase
  obtain ⟨ε,hε,hTrap⟩:=trap hB hn hψ h hJoint hμ₀ (hWP μ₀ hμ₀) hLand hRep hs hSub hΦc hΦ
    (show 0<(I:ℂ).im by simp) (show 0<r/2 by positivity)
  have hT:Tendsto (fun μ:ℂ=>(μ,I)) (𝓝 μ₀) (𝓝 (μ₀,I)):=tendsto_id.prodMk_nhds tendsto_const_nhds
  have hψc:=hψ.continuousAt (isOpen_ball.mem_nhds hμ₀)
  have hWc:=hW.continuousAt (isOpen_ball.mem_nhds hμ₀)
  filter_upwards [hT.eventually hTrap,(hψc.tendsto.eventually (ball_mem_nhds _ hr)),(hWc.tendsto.eventually (ball_mem_nhds _ hr))] with μ hU hμψ hμW
  have hμ:=hSub hU.1
  have hF:=hΦ μ hU.1
  have ht:Tendsto (fun t:ℝ=>(t:ℂ)*I) (𝓝[>] 0) (𝓝 0):=by
    have h:=tendsto_ofReal_zero.mul_const I
    simpa only [zero_mul] using h
  have hPhiT:Tendsto (fun t:ℝ=>Φ μ (t*I)) (𝓝[>] 0) (𝓝 1):=by
    rw [←hF.zero];exact hF.der.continuousAt.tendsto.comp ht
  have hInto:∀ᶠ t:ℝ in 𝓝[>] 0,Φ μ (t*I)∈closedBall (0:ℂ) 1:=by
    filter_upwards [Ioc_mem_nhdsGT hε] with t ht
    exact ball_subset_closedBall (hF.maps _ (hU.2.2 t ht).1 (by rw [im_ofReal_mul];simp;exact ht.1))
  have hTφ:Tendsto (fun t:ℝ=>φ μ (Φ μ (t*I))) (𝓝[>] 0) (𝓝 (φ μ 1)):=
    (hClosed μ hμ 1 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hPhiT,hInto⟩)
  have hDist:‖φ μ 1-W μ₀‖≤r/2:=le_of_tendsto ((hTφ.sub_const _).norm) (by
    filter_upwards [Ioc_mem_nhdsGT hε] with t ht;exact (hU.2.2 t ht).2.le)
  have hφnear:φ μ 1∈ball (W μ₀) r:=mem_ball_iff_norm.2 (hDist.trans_lt (by linarith))
  have hTriple:(ψ μ,(W μ,φ μ 1))∈ball (ψ μ₀,(W μ₀,W μ₀)) r:=by
    rw [←ball_prod_same,←ball_prod_same];exact ⟨hμψ,hμW,hφnear⟩
  exact (hUnique _ hTriple (hWP μ hμ) (hFix μ hμ)).symm
end GeneralMultibrot.UnboundedAreaActualTrap
