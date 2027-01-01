/-
Private GeneralMultibrot research development.
General-degree stationary displacement transport and finite-area
analytic data, adapted from Kurik MLC/PropositionA3.lean
§§transp,anadata,area, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. License retained in ported/LICENSE-Kurik-Apache-2.0.
Proof uses the actual general-degree stationary Levin differential
and global displacement extraction.
-/
module
public import GeneralMultibrot.UnboundedA3Displacement

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearNeutralExtraction (pfr diff_term exists_plim tlu_tendsto zero_of_integral bdd_or_atTop PLim)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
section transp

lemma ToFun.tlu {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ToFun l F g) : TendstoLocallyUniformlyOn F g l univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  refine ⟨ball x 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), ?_⟩
  filter_upwards [h (‖x‖ + 1) (ε / 2) (by positivity)] with n hn y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h1 := hn y (by have := norm_sub_norm_le y x; linarith)
  rw [dist_eq_norm, norm_sub_rev]; linarith

/-- difference quotients along `x ↦ K_n x` -/
lemma quot_lim {ι : Type*} {l : Filter ι} {F K : ι → ℂ → ℂ} {τ : ι → ℂ} {a w d : ℂ} {r : ℝ} (hr : 0 < r)
    (hτ0 : ∀ n, τ n ≠ 0) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) (ball a r))
    (hd : Tendsto (fun z : ι × ℂ => deriv (F z.1) z.2) (l ×ˢ 𝓝 a) (𝓝 d))
    (hK : Tendsto (fun z : ι × ℂ => K z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 a))
    (hw : Tendsto (fun z : ι × ℂ => (K z.1 z.2 - z.2) / τ z.1) (l ×ˢ 𝓝 a) (𝓝 w)) :
    Tendsto (fun z : ι × ℂ => (F z.1 (K z.1 z.2) - F z.1 z.2) / τ z.1) (l ×ˢ 𝓝 a) (𝓝 (d * w)) := by
  have key : Tendsto (fun z : ι × ℂ => (F z.1 (K z.1 z.2) - F z.1 z.2) / τ z.1 - d * ((K z.1 z.2 - z.2) / τ z.1)) (l ×ˢ 𝓝 a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set A := ‖w‖ + 1
    have hA : 0 < A := by positivity
    obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hd (ε / (2 * A)) (by positivity))
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a hr))
    have e1 : ∀ᶠ z : ι × ℂ in l ×ˢ 𝓝 a, z.2 ∈ ball a s := tendsto_snd.eventually (ball_mem_nhds a hs)
    have e2 : ∀ᶠ z : ι × ℂ in l ×ˢ 𝓝 a, ‖(K z.1 z.2 - z.2) / τ z.1‖ < A :=
      hw.norm.eventually (gt_mem_nhds (by simp only [A]; linarith))
    filter_upwards [tendsto_fst.eventually h1, tendsto_fst.eventually hF, e1, hK.eventually (ball_mem_nhds a hs), e2]
      with ⟨n, x⟩ a1 a2 a3 a4 a5
    simp only at a1 a2 a3 a4 a5
    have b1 : ∀ w ∈ ball a s, HasDerivAt (fun w => F n w - d * w) (deriv (F n) w - d) w := fun w hw => by
      have := (a2.differentiableAt (isOpen_ball.mem_nhds (hs' hw).2)).hasDerivAt
      simpa using this.fun_sub ((hasDerivAt_id' w).const_mul d)
    have b2 := (convex_ball a s).norm_image_sub_le_of_norm_deriv_le (C := ε / (2 * A)) (fun w hw => (b1 w hw).differentiableAt)
      (fun w hw => by
        rw [(b1 w hw).deriv, ← dist_eq_norm]
        exact (h12 a1 (hs' hw).1).le) a3 a4
    have e : (F n (K n x) - F n x) / τ n - d * ((K n x - x) / τ n) =
        (F n (K n x) - d * K n x - (F n x - d * x)) / τ n := by ring
    rw [dist_zero_right]
    show ‖(F n (K n x) - F n x) / τ n - d * ((K n x - x) / τ n)‖ < ε
    rw [e, norm_div]
    calc _ ≤ ε / (2 * A) * ‖K n x - x‖ / ‖τ n‖ := by gcongr
      _ = ε / (2 * A) * ‖(K n x - x) / τ n‖ := by rw [norm_div]; ring
      _ ≤ ε / (2 * A) * A := by gcongr
      _ < ε := by field_simp; linarith
  have := key.add (hw.const_mul d)
  rw [zero_add] at this
  exact this.congr fun z => by ring

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

lemma Disp.uu_lim (D : Disp 𝒰 B j S v Q) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (GG (B z.1) (j z.1) z.2 - z.2) / ((B z.1).mult - 1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (v a)) :=
  tlu_tendsto isOpen_univ D.conv D.dv.continuous.continuousOn (mem_univ a)

lemma Stat.GG_lim (H : Stat 𝒰 B j S η C₀) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => GG (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 a) :=
  tlu_tendsto isOpen_univ (ToFun.tlu (g := fun x => x) fun R ε hε => (H.good R ε hε).mono fun n g x hx => g.G_near x hx)
    continuous_id.continuousOn (mem_univ a)

/-- displacements of maps commuting with the return -/
lemma Disp.comp (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hF : ∀ n, Differentiable ℂ (F n))
    (hg : Differentiable ℂ g) (h : ToFun (𝒰 : Filter ℕ) F g) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (F z.1 (GG (B z.1) (j z.1) z.2) - F z.1 z.2) / ((B z.1).mult - 1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 (deriv g a * v a)) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  refine quot_lim (F := F) (K := fun n x => GG (B n) (j n) x) (τ := fun n => (B n).mult - 1) one_pos hδ0 (Eventually.of_forall fun n => (hF n).differentiableOn) ?_ (H.GG_lim a) (D.uu_lim a)
  exact tlu_tendsto isOpen_univ (h.tlu.deriv (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_univ)
    (hg.contDiff (n := 1)).continuous_deriv_one.continuousOn (mem_univ a)

lemma iter_comm (c : ℂ) (m k : ℕ) (z : ℂ) : (f c)^[m] ((f c)^[k] z) = (f c)^[k] ((f c)^[m] z) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- **(A.21)** -/
lemma Disp.equivariant (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∈ S) (x : ℂ) :
    v (a + η a * x) = η a * v x := by
  have hidx : ∃ m : ℕ → ℕ, ∀ᶠ n in 𝒰, m n < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < 1 / 2 := by
    have := H.partC.index a ha
    choose! m hm using fun n (h : ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2) => h.exists
    exact ⟨m, this.mono fun n hn => hm n hn⟩
  obtain ⟨m, hm⟩ := hidx
  have hlim : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hm, H.locConv (‖a‖ + 1) (min (ε / 2) (1 / 4)) (by positivity)] with n h1 h2
    have h3 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ ‖a‖ + 1 := by
      have := norm_sub_norm_le (PsiI (B n) (j n) 0 (pt (B n) (m n))) a; linarith [h1.2]
    obtain ⟨y, hy, hy'⟩ := h2.1 _ (pt_mem_marks _ _ _ _) h3
    have : y = a := by
      by_contra hne
      have h4 := H.partC.sep y hy a ha hne
      have h5 := norm_sub_le_norm_sub_add_norm_sub y (PsiI (B n) (j n) 0 (pt (B n) (m n))) a
      rw [norm_sub_rev y (PsiI (B n) (j n) 0 (pt (B n) (m n)))] at h5
      linarith [h1.2, hy'.trans (min_le_right _ _)]
    rw [this] at hy'
    rw [dist_eq_norm]; exact (hy'.trans (min_le_left _ _)).trans_lt (by linarith)
  have hG := H.partC.limit a ha m (hm.mono fun n hn => hn.1) hlim
  have hdg : Differentiable ℂ fun x => a + η a * x := by fun_prop
  have hdF : ∀ n, Differentiable ℂ fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)) := fun n => by
    have := ((differentiable_f (c n)).iterate (m n)).comp (differentiable_Psi (B n) (j := j n) 0)
    exact (this.sub_const _).div_const _
  have h1 := (D.comp H hdF hdg hG x).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have h2 := (D.uu_lim (a + η a * x)).comp (tendsto_id.prodMk ((hG.tlu.tendsto_at (mem_univ x))))
  have h3 : deriv (fun x => a + η a * x) x = η a := by
    simpa using (((hasDerivAt_id' x).const_mul (η a)).const_add a).deriv
  rw [h3] at h1
  refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
  simp only [Function.comp_apply, id]
  congr 2
  rw [Psi_GG _ (H.m0 n) (H.ell_ne n), iter_comm, GG, Psi_PsiI _ (H.m0 n) (H.ell_ne n)]

/-- the return in the coordinate `Ψ_k` -/
noncomputable def Gk {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j k : ℕ) (x : ℂ) : ℂ := PsiI B j k ((f c)^[p] (Psi B j k x))

/-- `Ψ_k^* Q` -/
noncomputable def Pk {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j k : ℕ) (x : ℂ) : ℂ := B.Q (Psi B j k x) * lm B j k ^ 2

lemma Stat.TT_tf (H : Stat 𝒰 B j S η C₀) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) :
    ToFun (𝒰 : Filter ℕ) (fun n => TT (B n) (j n) (k n)) fun x => x :=
  fun R ε hε => (H.good R ε hε).mono fun n g x hx => g.T_near _ (hk n) x hx

/-- transfer from the coordinate of `b_0` to the one of `b_k` -/
lemma Stat.transfer (H : Stat 𝒰 B j S η C₀) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) {F : ℕ → ℂ → ℂ} {a y : ℂ}
    (h : Tendsto (fun z : ℕ × ℂ => F z.1 (TT (B z.1) (j z.1) (k z.1) z.2)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 y)) :
    Tendsto (fun z : ℕ × ℂ => F z.1 z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 y) := by
  rw [tendsto_iff_forall_eventually_mem] at h ⊢
  intro U hU
  obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (h U hU)
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 h2
  refine eventually_prod_iff.2 ⟨_, h1.and (H.good (2 * (‖a‖ + s) + 3 * (s / 2)) (s / 2) (half_pos hs)), _, ball_mem_nhds a (half_pos hs), ?_⟩
  rintro n ⟨hn, g⟩ x hx
  have hx : dist x a < s / 2 := hx
  rw [dist_eq_norm] at hx
  obtain ⟨w, hw, hwx⟩ := g.surj (half_pos hs) (hk n) (y := x) (by have := norm_sub_norm_le x a; linarith)
  have h3 : w ∈ ball a s := by
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub w x a; linarith
  have := h12 hn (hs' h3)
  simp only at this ⊢
  rwa [hw] at this

/-- **(A.26)**, along a sequence of indices -/
lemma Disp.at_k (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (Gk (B z.1) (j z.1) (k z.1) z.2 - z.2) / ((B z.1).mult - 1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (v a)) := by
  refine H.transfer hk (F := fun n x => (Gk (B n) (j n) (k n) x - x) / ((B n).mult - 1)) ?_
  have h1 := D.comp H (fun n => differentiable_TT (B n) (k n)) differentiable_id (H.TT_tf hk) a
  rw [deriv_id, one_mul] at h1
  refine h1.congr fun z => ?_
  congr 2
  rw [Gk, Psi_TT _ (H.m0 _) (H.ell_ne _), TT, Psi_GG _ (H.m0 _) (H.ell_ne _), iter_comm]

lemma differentiableAt_Q {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {z : ℂ} (hz : z ∉ range B.b) : DifferentiableAt ℂ B.Q z := by
  unfold Cycle.Q
  exact DifferentiableAt.fun_sum fun i _ => diff_term _ _ _ (sub_ne_zero.2 fun h => hz ⟨i, h.symm⟩)

lemma differentiableAt_AA {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {k : ℕ} {y : ℂ}
    (hy : (f c)^[k] (Φ y) ∉ range B.b) : DifferentiableAt ℂ (AA B Φ k) y := by
  have hF : Differentiable ℂ ((f c)^[k] ∘ Φ) := ((differentiable_f c).iterate k).comp hΦ
  have b6 : DifferentiableAt ℂ B.Q (((f c)^[k] ∘ Φ) y) := differentiableAt_Q B hy
  have b7 : DifferentiableAt ℂ (deriv ((f c)^[k] ∘ Φ)) y := (hF.contDiff (n := 2)).differentiable_deriv_two y
  exact (DifferentiableAt.comp y b6 (hF y)).mul (b7.pow 2)

/-- a small mean gives a small value -/
lemma small_of_mass {g : ℂ → ℂ} {G : ℂ → ℝ} {a x : ℂ} {s ε t : ℝ} (hs : 0 < s) (hε : 0 < ε) (hdiff : DifferentiableOn ℂ g (ball a s))
    (hx : ‖x - a‖ < s / 4) (g1 : MeasureTheory.IntegrableOn G (ball a s)) (g0 : ∀ y ∈ ball a s, 0 ≤ G y)
    (g2 : ∫ y in ball a s, G y ≤ t) (ht : t < ε * s ^ 2 / 32) (hb : ∀ y ∈ ball a s, ‖g y‖ ≤ ε / 16 + 2 * G y) : ‖g x‖ < ε := by
  have hsub : closedBall x (s / 2) ⊆ ball a s := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy; rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub y x a; linarith
  have hsub' : ball x (s / 2) ⊆ ball a s := ball_subset_closedBall.trans hsub
  have c2 := area_mean (g := g) (x := x) (r := s / 2) (R := 3 / 4 * s) (by positivity) (by linarith)
    (hdiff.mono fun y hy => by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x a; linarith)
  have hint : MeasureTheory.IntegrableOn g (ball x (s / 2)) :=
    ((hdiff.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hci : MeasureTheory.IntegrableOn (fun _ : ℂ => ε / 16) (ball x (s / 2)) :=
    MeasureTheory.integrableOn_const MeasureTheory.measure_ball_lt_top.ne
  have c3 : ∫ y in ball x (s / 2), ‖g y‖ ≤ ∫ y in ball x (s / 2), (ε / 16 + 2 * G y) :=
    MeasureTheory.setIntegral_mono_on hint.norm (hci.add ((g1.mono_set hsub').const_mul 2)) measurableSet_ball fun y hy => hb y (hsub' hy)
  have c4 : ∫ y in ball x (s / 2), (ε / 16 + 2 * G y) ≤ ε / 16 * (π * (s / 2) ^ 2) + 2 * (ε * s ^ 2 / 32) := by
    rw [MeasureTheory.integral_add hci ((g1.mono_set hsub').const_mul 2), MeasureTheory.setIntegral_const,
      volume_real_ball _ (by positivity), smul_eq_mul, mul_comm]
    refine add_le_add le_rfl ?_
    rw [MeasureTheory.integral_const_mul]
    have : ∫ y in ball x (s / 2), G y ≤ ∫ y in ball a s, G y := by
      refine MeasureTheory.setIntegral_mono_set g1 ?_ (Eventually.of_forall hsub')
      exact (MeasureTheory.ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => g0 z hz)
    linarith
  have c5 : π * (s / 2) ^ 2 * ‖g x‖ ≤ ε / 16 * (π * (s / 2) ^ 2) + 2 * (ε * s ^ 2 / 32) := by
    refine le_trans ?_ (c3.trans c4)
    refine le_trans (le_of_eq ?_) (MeasureTheory.norm_integral_le_integral_norm _)
    rw [c2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpi := Real.pi_gt_three
  have hs2 : 0 < s ^ 2 := by positivity
  have c6 : ε / 16 * (π * (s / 2) ^ 2) + 2 * (ε * s ^ 2 / 32) < π * (s / 2) ^ 2 * ε := by
    have : 0 < ε * s ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_left (c5.trans_lt c6) (by positivity)

lemma Disp.PP_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => PP (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Q a)) := by
  have h := tlu_tendsto H.partC.closed.isOpen_compl D.nrm.conv D.nrm.diff.continuousOn ha
  exact h.congr fun z => by rw [Complex.ofReal_one, div_one]

lemma Disp.ret_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1) (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  have := (lim_diff H D.nrm H.delta (Eventually.of_forall hδ0) D.dv D.conv ha).mul (H.delta.comp (tendsto_fst (g := 𝓝 a)))
  rw [mul_zero] at this
  refine this.congr fun z => ?_
  have := hδ0 z.1
  simp only [Function.comp_apply, Complex.ofReal_one, mul_one]
  field_simp

lemma iter_not_mem {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j k : ℕ} (hk : k ≤ p) {y : ℂ} (h : GG B j y ∉ marks B j 0) :
    (f c)^[k] (Psi B j 0 y) ∉ range B.b := by
  rintro ⟨i, hi⟩
  refine h ⟨B.b (i + ((p - k : ℕ) : ZMod p)), mem_range_self _, ?_⟩
  have e : (f c)^[p] (Psi B j 0 y) = (f c)^[p - k] ((f c)^[k] (Psi B j 0 y)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  rw [GG, e, ← hi, B.iterate_b]

/-- one member of the sequence -/
lemma AA_small {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j k : ℕ} (hk : k ≤ p) (hm : B.mult ≠ 0) (hj : ell B j ≠ 0) {a : ℂ}
    {s ε t d : ℝ} (hs : 0 < s) (hε : 0 < ε) (hd : 0 < d) (hnot : ∀ y ∈ ball a s, ∀ z ∈ marks B j 0, d / 2 ≤ ‖y - z‖)
    (hG : ∀ y ∈ ball a s, ‖GG B j y - y‖ ≤ d / 4) {G : ℂ → ℝ} (g1 : MeasureTheory.IntegrableOn G (ball a s))
    (g2 : ∫ y in ball a s, G y ≤ t) (ht : t < ε * s ^ 2 / 32)
    (g3 : ∀ x ∈ ball a s, 0 ≤ G x ∧ ∀ i k, i ≤ k → k ≤ p →
      ‖AA B (Psi B j 0) k x - AA B (Psi B j 0) i x‖ + ‖AA B (Psi B j 0) i x‖ - ‖AA B (Psi B j 0) k x‖ ≤ G x)
    (h : ∀ y ∈ ball a s, ‖PP B j (GG B j y) * deriv (GG B j) y ^ 2 - PP B j y‖ ≤ ε / 16) {x : ℂ} (hx : ‖x - a‖ < s / 4) :
    ‖AA B (Psi B j 0) k x - PP B j x‖ < ε := by
  have hdiff : DifferentiableOn ℂ (fun y => AA B (Psi B j 0) k y - PP B j y) (ball a s) := fun y hy => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ (PP_differentiableAt hj fun h => ?_))
    · refine differentiableAt_AA B (differentiable_Psi B 0) (iter_not_mem hk fun b3 => ?_)
      have b4 := hnot y hy _ b3
      have b5 := hG y hy
      rw [norm_sub_rev] at b5; linarith
    · have := hnot y hy y h; rw [sub_self, norm_zero] at this; linarith
  refine small_of_mass (g := fun y => AA B (Psi B j 0) k y - PP B j y) hs hε hdiff hx g1 (fun y hy => (g3 y hy).1) g2 ht fun y hy => ?_
  obtain ⟨-, b1⟩ := g3 y hy
  have b2 := b1 0 k (Nat.zero_le _) hk
  have b3 := b1 k p hk le_rfl
  have b4 := h y hy
  have b5 := norm_sub_norm_le (PP B j (GG B j y) * deriv (GG B j) y ^ 2) (PP B j y)
  rw [AA_zero] at b2
  rw [AA_p hm hj] at b3
  have b6 := norm_nonneg (PP B j (GG B j y) * deriv (GG B j) y ^ 2 - AA B (Psi B j 0) k y)
  linarith

/-- the pullbacks along the orbit differ by `o(1)` -/
lemma Disp.AA_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => AA (B z.1) (Psi (B z.1) (j z.1) 0) (k z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Q a)) := by
  suffices h : Tendsto (fun z : ℕ × ℂ => AA (B z.1) (Psi (B z.1) (j z.1) 0) (k z.1) z.2 - PP (B z.1) (j z.1) z.2)
      ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) by
    have := h.add (D.PP_lim H ha); rw [zero_add] at this
    exact this.congr fun z => by ring
  obtain ⟨d, hd, hdS⟩ := H.nice_ball ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 (D.ret_lim H ha) (ε / 16) (by positivity))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a hd))
  have hVr : ball a s ⊆ closedBall 0 (‖a‖ + s) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x a; linarith
  have hVS : ∀ x ∈ ball a s, ∀ y ∈ S, d ≤ ‖x - y‖ := fun x hx => hdS x (hs' hx).2
  have hmu : ∀ᶠ n in 𝒰, cnt S (‖a‖ + s) * (2 * π * ‖(B n).mult - 1‖) < ε * s ^ 2 / 32 := by
    have := (H.delta.norm.const_mul (cnt S (‖a‖ + s) * (2 * π)))
    rw [norm_zero, mul_zero] at this
    exact (this.congr fun n => by ring).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε * s ^ 2 / 32))
  have key : ∀ᶠ n in 𝒰, ∀ x ∈ ball a (s / 4), ‖AA (B n) (Psi (B n) (j n) 0) (k n) x - PP (B n) (j n) x‖ < ε := by
    filter_upwards [h1, hmu, H.mass isOpen_ball (by positivity) hd hVr hVS, H.good (‖a‖ + s) (d / 4) (by positivity),
      H.far hd hVr hVS] with n a1 a2 ⟨G, g1, g2, g3⟩ g a3 x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine AA_small (hk n) (H.m0 n) (H.ell_ne n) hs hε hd a3 (fun y hy => g.G_near y (mem_closedBall_zero_iff.1 (hVr hy)))
      g1 g2 a2 g3 (fun y hy => ?_) hx
    have := h12 a1 (hs' hy).1
    rw [dist_zero_right] at this
    exact this.le
  filter_upwards [tendsto_fst.eventually key, tendsto_snd.eventually (ball_mem_nhds a (by positivity : 0 < s / 4))] with z h3 h4
  rw [dist_zero_right]; exact h3 _ h4

/-- **(A.27)**, along a sequence of indices -/
lemma Disp.Pk_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => Pk (B z.1) (j z.1) (k z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Q a)) := by
  refine H.transfer hk (F := fun n x => Pk (B n) (j n) (k n) x) ?_
  have h1 : Tendsto (fun z : ℕ × ℂ => deriv (TT (B z.1) (j z.1) (k z.1)) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 1) := by
    have := tlu_tendsto isOpen_univ ((H.TT_tf hk).tlu.deriv (Eventually.of_forall fun n => (differentiable_TT (B n) (k n)).differentiableOn)
      isOpen_univ) (by rw [show deriv (fun x : ℂ => x) = fun _ => 1 from funext fun x => (hasDerivAt_id' x).deriv]; exact continuousOn_const)
      (mem_univ a)
    rw [show deriv (fun x : ℂ => x) a = 1 from (hasDerivAt_id' a).deriv] at this
    exact this
  have h2 := (D.AA_lim H hk ha).div (h1.pow 2) (by norm_num)
  rw [one_pow, div_one] at h2
  refine h2.congr' ((h1.eventually_ne one_ne_zero).mono fun z hz => ?_)
  have e : (f (c z.1))^[k z.1] ∘ Psi (B z.1) (j z.1) 0 = fun x => Psi (B z.1) (j z.1) (k z.1) (TT (B z.1) (j z.1) (k z.1) x) :=
    funext fun x => (Psi_TT _ (H.m0 _) (H.ell_ne _) _ x).symm
  have e2 : deriv (fun x => Psi (B z.1) (j z.1) (k z.1) (TT (B z.1) (j z.1) (k z.1) x)) z.2 =
      lm (B z.1) (j z.1) (k z.1) * deriv (TT (B z.1) (j z.1) (k z.1)) z.2 := by
    unfold Psi
    exact (((differentiable_TT (B z.1) (k z.1) z.2).hasDerivAt.const_mul _).const_add _).deriv
  simp only [AA, e, e2, ← Psi_TT _ (H.m0 _) (H.ell_ne _), Pk, Pi.div_apply]
  field_simp

end transp

section anadata

/-- extension over a discrete set of removable singularities -/
lemma entire_ext {S : Set ℂ} (hSc : IsClosed S) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Sᶜ)
    (h : ∀ b ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ ∀ᶠ x in 𝓝[≠] b, x ∉ S ∧ F x = g x) :
    ∃ F' : ℂ → ℂ, Differentiable ℂ F' ∧ ∀ x ∉ S, F' x = F x := by
  classical
  refine ⟨fun x => if x ∈ S then limUnder (𝓝[≠] x) F else F x, fun x => ?_, fun x hx => if_neg hx⟩
  by_cases hx : x ∈ S
  · obtain ⟨g, hg, hgF⟩ := h x hx
    have h1 : limUnder (𝓝[≠] x) F = g x := by
      refine Tendsto.limUnder_eq ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [hgF] with y hy using hy.2.symm
    refine hg.differentiableAt.congr_of_eventuallyEq ?_
    rw [eventually_nhdsWithin_iff] at hgF
    filter_upwards [hgF] with y hy
    rcases eq_or_ne y x with rfl | hne
    · simp only [hx, if_true, h1]
    · obtain ⟨a1, a2⟩ := hy hne
      simp only [a1, if_false, a2]
  · refine (hF.differentiableAt (hSc.isOpen_compl.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hSc.isOpen_compl.mem_nhds hx] with y hy
    exact if_neg hy

/-- `2 v' Q + v Q'` has a removable singularity at `0` -/
lemma SS_removable {v Q h : ℂ → ℂ} (hv : Differentiable ℂ v) (hv0 : v 0 = 0) (hv1 : deriv v 0 = 1) (hh : AnalyticAt ℂ h 0)
    (hhQ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * Q x) (h0 : h 0 = 1) (h1 : deriv h 0 = -deriv (deriv v) 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝[≠] (0 : ℂ), SS v Q x = g x := by
  -- `v = x w`
  obtain ⟨w, hw, hvw⟩ : ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), v x = x * w x := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt v 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, (hv.analyticAt 0).analyticOrderAt_eq_zero, not_not]; exact hv0
    obtain ⟨w, hw, he⟩ := (natCast_le_analyticOrderAt (hv.analyticAt 0)).1 h2
    exact ⟨w, hw, he.mono fun x hx => by simpa using hx⟩
  have hdv : ∀ᶠ x in 𝓝 (0 : ℂ), deriv v x = w x + x * deriv w x := by
    filter_upwards [hvw.eventually_nhds, hw.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 : deriv (fun x => x * w x) x = _ := ((hasDerivAt_id' x).mul hx'.differentiableAt.hasDerivAt).deriv
    rw [h1, one_mul]
  have hw0 : w 0 = 1 := by have := hdv.self_of_nhds; rw [hv1] at this; simpa using this.symm
  have hddv : deriv (deriv v) 0 = 2 * deriv w 0 := by
    rw [EventuallyEq.deriv_eq hdv]
    have h1 := (hw.differentiableAt.hasDerivAt).add ((hasDerivAt_id' (0 : ℂ)).mul hw.deriv.differentiableAt.hasDerivAt)
    have h2 : deriv (fun x => w x + x * deriv w x) 0 = _ := h1.deriv
    rw [h2]; ring
  -- `x S = 2 h w' + w h'`
  set N : ℂ → ℂ := fun x => 2 * h x * deriv w x + w x * deriv h x
  have hN : AnalyticAt ℂ N 0 := ((analyticAt_const.mul hh).mul hw.deriv).add (hw.mul hh.deriv)
  have hN0 : N 0 = 0 := by simp only [N]; rw [h0, hw0, h1, hddv]; ring
  obtain ⟨g, hg, hNg⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), N x = x * g x := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt N 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hN.analyticOrderAt_eq_zero, not_not]; exact hN0
    obtain ⟨w, hw, he⟩ := (natCast_le_analyticOrderAt hN).1 h2
    exact ⟨w, hw, he.mono fun x hx => by simpa using hx⟩
  refine ⟨g, hg, ?_⟩
  have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 x, h y = y ^ 2 * Q y := by
    have := eventually_eventually_nhdsWithin.2 hhQ
    filter_upwards [this, self_mem_nhdsWithin] with x h1 h2
    rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds h2)] at h1
  filter_upwards [h2, hhQ, hNg.filter_mono nhdsWithin_le_nhds, hvw.filter_mono nhdsWithin_le_nhds, hdv.filter_mono nhdsWithin_le_nhds,
    hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x a1 a2 a3 a4 a5 a6 a7
  have a7 : x ≠ 0 := a7
  have e1 : Q =ᶠ[𝓝 x] fun y => h y / y ^ 2 := by
    filter_upwards [a1, isOpen_compl_singleton.mem_nhds a7] with y b1 b2
    have b2 : y ≠ 0 := b2
    rw [b1]; field_simp
  have e2 : HasDerivAt (fun y => h y / y ^ 2) _ x :=
    a6.differentiableAt.hasDerivAt.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 a7)
  have e3 : x * SS v Q x = x * g x := by
    rw [← a3, SS, a5, a4, e1.deriv_eq, e2.deriv, e1.self_of_nhds]
    simp only [N]
    field_simp
    push_cast; ring
  exact mul_left_cancel₀ a7 e3

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- the index of a point of `S` -/
lemma Stat.exists_index (H : Stat 𝒰 B j S η C₀) {a : ℂ} (ha : a ∈ S) : ∃ m : ℕ → ℕ, (∀ n, m n ≤ p n) ∧
    ToFun (𝒰 : Filter ℕ) (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))) (fun x => a + η a * x) := by
  have hidx : ∃ m : ℕ → ℕ, ∀ᶠ n in 𝒰, m n < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < 1 / 2 := by
    have := H.partC.index a ha
    choose! m hm using fun n (h : ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2) => h.exists
    exact ⟨m, this.mono fun n hn => hm n hn⟩
  obtain ⟨m, hm⟩ := hidx
  have hlim : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hm, H.locConv (‖a‖ + 1) (min (ε / 2) (1 / 4)) (by positivity)] with n h1 h2
    have h3 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ ‖a‖ + 1 := by
      have := norm_sub_norm_le (PsiI (B n) (j n) 0 (pt (B n) (m n))) a; linarith [h1.2]
    obtain ⟨y, hy, hy'⟩ := h2.1 _ (pt_mem_marks _ _ _ _) h3
    have : y = a := by
      by_contra hne
      have h4 := H.partC.sep y hy a ha hne
      have h5 := norm_sub_le_norm_sub_add_norm_sub y (PsiI (B n) (j n) 0 (pt (B n) (m n))) a
      rw [norm_sub_rev y (PsiI (B n) (j n) 0 (pt (B n) (m n)))] at h5
      linarith [h1.2, hy'.trans (min_le_right _ _)]
    rw [this] at hy'
    rw [dist_eq_norm]; exact (hy'.trans (min_le_left _ _)).trans_lt (by linarith)
  have hG := H.partC.limit a ha m (hm.mono fun n hn => hn.1) hlim
  refine ⟨fun n => min (m n) (p n), fun n => min_le_right _ _, fun R ε hε => ?_⟩
  filter_upwards [hG R ε hε, hm] with n h1 h2
  rwa [min_eq_left h2.1.le]

lemma PartC.eta_ne (h : PartC (𝒰 : Filter ℕ) B j S η) {a : ℂ} (ha : a ∈ S) : η a ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm a ha]; exact one_ne_zero)

lemma PartC.not_mem (h : PartC (𝒰 : Filter ℕ) B j S η) {a x : ℂ} (ha : a ∈ S) (hx : x ∉ S) : a + η a * x ∉ S := by
  intro h1
  rw [← h.onto a ha] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have : y = x := mul_left_cancel₀ (h.eta_ne ha) (add_left_cancel hyx)
  exact hx (this ▸ hy)

/-- **The differential is invariant under the limits of partial returns.** -/
lemma Disp.invariant (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∈ S) {x : ℂ} (hx : x ∉ S) :
    Q (a + η a * x) * η a ^ 2 = Q x := by
  obtain ⟨m, hm, hG⟩ := H.exists_index ha
  have hdF : ∀ n, Differentiable ℂ fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)) := fun n => by
    have := ((differentiable_f (c n)).iterate (m n)).comp (differentiable_Psi (B n) (j := j n) 0)
    exact (this.sub_const _).div_const _
  have h1 := (D.PP_lim H (H.partC.not_mem ha hx)).comp (tendsto_id.prodMk (hG.tlu.tendsto_at (mem_univ x)))
  have h2 := (hG.tlu.deriv (Eventually.of_forall fun n => (hdF n).differentiableOn) isOpen_univ).tendsto_at (mem_univ x)
  have h3 : deriv (fun x => a + η a * x) x = η a := by
    simpa using (((hasDerivAt_id' x).const_mul (η a)).const_add a).deriv
  rw [h3] at h2
  have h4 := (D.AA_lim H hm hx).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  refine tendsto_nhds_unique (h1.mul (h2.pow 2)) (h4.congr fun n => ?_)
  simp only [Function.comp_apply, id]
  have e : (f (c n))^[m n] ∘ Psi (B n) (j n) 0 =
      fun x => pt (B n) 0 + ell (B n) (j n) * PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)) := funext fun x => by
    have := Psi_PsiI (B n) (H.m0 n) (H.ell_ne n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))
    rw [Psi, lm_zero] at this; exact this.symm
  have e2 : deriv ((f (c n))^[m n] ∘ Psi (B n) (j n) 0) x =
      ell (B n) (j n) * deriv (fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))) x := by
    rw [e]; exact (((hdF n x).hasDerivAt.const_mul _).const_add _).deriv
  rw [AA, e2, PP, Psi_PsiI (B n) (H.m0 n) (H.ell_ne n)]; ring

lemma SS_equivariant (hS : IsClosed S) (hv : Differentiable ℂ v) (hQ : DifferentiableOn ℂ Q Sᶜ) {a e : ℂ} (he : e ≠ 0)
    (h1 : ∀ x, v (a + e * x) = e * v x) (h2 : ∀ x ∉ S, a + e * x ∉ S ∧ Q (a + e * x) * e ^ 2 = Q x) {x : ℂ} (hx : x ∉ S) :
    SS v Q (a + e * x) * e ^ 2 = SS v Q x := by
  have hg : HasDerivAt (fun x => a + e * x) e x := by simpa using ((hasDerivAt_id' x).const_mul e).const_add a
  have a1 : deriv v (a + e * x) * e = e * deriv v x := by
    have b1 : HasDerivAt (fun y => v (a + e * y)) (deriv v (a + e * x) * e) x :=
      HasDerivAt.comp (h₂ := v) (h := fun y => a + e * y) x (hv (a + e * x)).hasDerivAt hg
    rw [show (fun y => v (a + e * y)) = fun y => e * v y from funext h1] at b1
    exact b1.unique ((hv x).hasDerivAt.const_mul e)
  have ho := hS.isOpen_compl
  have a2 : deriv Q (a + e * x) * e * e ^ 2 = deriv Q x := by
    have b1 : HasDerivAt (fun y => Q (a + e * y)) (deriv Q (a + e * x) * e) x :=
      HasDerivAt.comp (h₂ := Q) (h := fun y => a + e * y) x (hQ.differentiableAt (ho.mem_nhds (h2 x hx).1)).hasDerivAt hg
    rw [← (b1.mul_const (e ^ 2)).deriv]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [ho.mem_nhds hx] with y hy using (h2 y hy).2
  have a1' : deriv v (a + e * x) = deriv v x := mul_right_cancel₀ he (by rw [a1, mul_comm])
  rw [SS, SS, a1', h1, ← a2, ← (h2 x hx).2]; ring

/-- `S_0`, the entire extension of `2 v' Q + v Q'` -/
lemma Disp.exists_S0 (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : ∃ s : ℂ → ℂ, Differentiable ℂ s ∧ ∀ x ∉ S, s x = SS v Q x := by
  have hSc := H.partC.closed
  have ho := hSc.isOpen_compl
  have hv' : Differentiable ℂ (deriv v) := (D.dv.contDiff (n := 2)).differentiable_deriv_two
  have hd : DifferentiableOn ℂ (SS v Q) Sᶜ :=
    ((hv'.differentiableOn.const_mul 2).mul D.nrm.diff).add (D.dv.differentiableOn.mul (D.nrm.diff.deriv ho))
  refine entire_ext hSc hd fun b hb => ?_
  obtain ⟨h, a1, a2, a3, a4⟩ := D.pole
  obtain ⟨g, hg, hgS⟩ := SS_removable D.dv (D.zero 0 H.partC.zero) (D.one 0 H.partC.zero) a1 a2 a3 a4
  have he := H.partC.eta_ne hb
  -- transport by `g_b`
  set k : ℂ → ℂ := fun y => (y - b) / η b
  have hk : Tendsto k (𝓝[≠] b) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt k b := by simp only [k]; fun_prop
      have h2 : k b = 0 := by simp [k]
      have := this.tendsto; rw [h2] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_ne_zero (sub_ne_zero.2 hy) he
  refine ⟨fun y => g (k y) / η b ^ 2, ?_, ?_⟩
  · have hk0 : k b = 0 := by simp [k]
    have hka : AnalyticAt ℂ k b := (analyticAt_id.sub analyticAt_const).div_const
    exact (AnalyticAt.comp (g := g) (by rwa [hk0]) hka).div_const
  · filter_upwards [hk.eventually hgS, hk.eventually H.zero_nhds] with y b1 b2
    have e : b + η b * k y = y := by simp only [k]; field_simp; ring
    have b3 := H.partC.not_mem hb b2
    have b4 := SS_equivariant hSc D.dv D.nrm.diff he (fun x => D.equivariant H hb x)
      (fun x hx => ⟨H.partC.not_mem hb hx, D.invariant H hb hx⟩) b2
    rw [e] at b3 b4
    refine ⟨b3, ?_⟩
    rw [← b1, ← b4]; field_simp

end anadata

section area
open MeasureTheory

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- passing to the limit in an integral over a compact set, with uniform bounds -/
lemma integral_le_of_lim {ι : Type*} {l : Filter ι} [l.NeBot] {K V : Set ℂ} (hK : IsCompact K) (hV : MeasurableSet V) (hKV : K ⊆ V)
    {E : ℂ → ℝ} {F G : ι → ℂ → ℝ} (hE : ContinuousOn E K)
    (hF : ∀ x ∈ K, Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (E x))) (hF0 : ∀ n x, 0 ≤ F n x) {t : ℝ}
    (hG : ∀ᶠ n in l, IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t ∧ ∀ x ∈ V, F n x ≤ G n x) : ∫ x in K, E x ≤ t := by
  have hEi : IntegrableOn E K := hE.integrableOn_compact hK
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m := volume.real K
  have hm : 0 ≤ m := measureReal_nonneg
  set e := ε / (m + 1)
  have he : 0 < e := by positivity
  -- uniform convergence
  have hu : ∀ᶠ n in l, ∀ x ∈ K, E x ≤ F n x + e := by
    have h1 : {z : ι × ℂ | z.2 ∈ K → E z.2 ≤ F z.1 z.2 + e} ∈ l ×ˢ 𝓝ˢ K := by
      refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
      have a1 := (hF x hx).eventually (lt_mem_nhds (show E x - e / 2 < E x by linarith))
      have a2 : ∀ᶠ y in 𝓝 x, y ∈ K → E y < E x + e / 2 :=
        eventually_nhdsWithin_iff.1 ((hE x hx).eventually (gt_mem_nhds (show E x < E x + e / 2 by linarith)))
      filter_upwards [a1, tendsto_snd.eventually a2] with z b1 b2 b3
      linarith [b2 b3]
    obtain ⟨pa, a1, pb, a2, a12⟩ := eventually_prod_iff.1 h1
    filter_upwards [a1] with n hn x hx
    exact a12 hn (a2.self_of_nhdsSet x hx) hx
  obtain ⟨n, h1, g1, g2, g3⟩ := (hu.and hG).exists
  have hc : IntegrableOn (fun _ : ℂ => e) K := integrableOn_const hK.measure_lt_top.ne
  calc ∫ x in K, E x ≤ ∫ x in K, (G n x + e) :=
        setIntegral_mono_on hEi ((g1.mono_set hKV).add hc) hK.measurableSet fun x hx => (h1 x hx).trans (by gcongr; exact g3 x (hKV hx))
    _ = (∫ x in K, G n x) + m * e := by
        rw [integral_add (g1.mono_set hKV) hc, setIntegral_const, smul_eq_mul]
    _ ≤ t + ε := by
        refine _root_.add_le_add ?_ ?_
        · refine le_trans (setIntegral_mono_set g1 ?_ (Eventually.of_forall hKV)) g2
          exact (ae_restrict_iff' hV).2 (Eventually.of_forall fun x hx => (hF0 n x).trans (g3 x hx))
        · simp only [e]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- (A.22) on a compact set without poles and zeros -/
lemma Disp.area_compact (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {θ : ℂ}
    (hθ : Tendsto (fun n => ((B n).mult - 1) / ‖(B n).mult - 1‖) 𝒰 (𝓝 θ)) {K : Set ℂ} {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r) (hKS : ∀ x ∈ K, d < infDist x S ∧ Q x ≠ 0) (hc : ContinuousOn (fun x => Ed θ (SS v Q x) (Q x)) K) :
    ∫ x in K, Ed θ (SS v Q x) (Q x) ≤ cnt S r * (2 * π) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  set V : Set ℂ := ball 0 r ∩ {x | d < infDist x S}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (continuous_infDist_pt S))
  have hm := H.mass_dfc hV hr hd (inter_subset_left.trans ball_subset_closedBall) fun x hx s hs => by
    rw [← dist_eq_norm]; exact hx.2.le.trans (infDist_le_dist_of_mem hs)
  choose! G hG using fun n (h : ∃ G : ℂ → ℝ, IntegrableOn G V ∧
    ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, dfc (B n) (j n) x ≤ G x) => h
  refine integral_le_of_lim (l := (𝒰 : Filter ℕ)) hK hV.measurableSet (fun x hx => ⟨hKr hx, (hKS x hx).1⟩)
    (F := fun n x => dfc (B n) (j n) x / (‖(B n).mult - 1‖ * 1)) (G := fun n x => G n x / (‖(B n).mult - 1‖ * 1)) hc (fun x hx => ?_)
    (fun n x => div_nonneg (dfc_nonneg _ _ _) (by positivity)) ?_
  · refine defect_tendsto H D.nrm H.delta hδ0 D.dv D.conv hθ (fun h => ?_) (hKS x hx).2
    have := (hKS x hx).1
    rw [infDist_zero_of_mem h] at this; linarith
  · filter_upwards [hm] with n hn
    obtain ⟨g1, g2, g3⟩ := hG n hn
    have hpos : 0 < ‖(B n).mult - 1‖ := norm_pos_iff.2 (hδ0 n)
    refine ⟨g1.div_const _, ?_, fun x hx => by gcongr; exact g3 x hx⟩
    rw [integral_div, mul_one, div_le_iff₀ hpos]
    refine g2.trans (le_of_eq (by ring))

/-- **(A.22)** -/
theorem Disp.area (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ s : ℂ → ℂ, Differentiable ℂ s →
    (∀ x ∉ S, s x = SS v Q x) → ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ cnt S r * (2 * π) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto (fun n => ((B n).mult - 1) / ‖(B n).mult - 1‖) 𝒰 (𝓝 θ) := by
    obtain ⟨θ, h1, h2⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map fun n => ((B n).mult - 1) / ‖(B n).mult - 1‖) (by
      rw [Filter.le_principal_iff]
      refine Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun n => ?_
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hδ0 n))])
    exact ⟨θ, by simpa using h1, h2⟩
  refine ⟨θ, hθ1, fun s hs hsS r hr => ?_⟩
  have ho := H.partC.closed.isOpen_compl
  set Z : Set ℂ := S ∪ {x | x ∉ S ∧ Q x = 0}
  have hZc : Z.Countable := D.nrm.countable H
  have hZo : IsOpen Zᶜ := by
    have : Zᶜ = Sᶜ ∩ Q ⁻¹' {0}ᶜ := by
      ext x; simp only [Z, mem_compl_iff, mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]; tauto
    rw [this]; exact D.nrm.diff.continuousOn.isOpen_inter_preimage ho isOpen_compl_singleton
  have hZcl : IsClosed Z := isOpen_compl_iff.1 hZo
  have hZne : Z.Nonempty := ⟨0, Or.inl H.partC.zero⟩
  set E : ℂ → ℝ := fun x => Ed θ (s x) (Q x)
  have hEc : ContinuousOn E Zᶜ := by
    have hQc : ContinuousOn Q Zᶜ := D.nrm.diff.continuousOn.mono fun x hx h => hx (Or.inl h)
    have hsc := hs.continuous.continuousOn (s := Zᶜ)
    refine hsc.norm.sub (ContinuousOn.div ?_ hQc.norm fun x hx h => hx (Or.inr ⟨fun h => hx (Or.inl h), norm_eq_zero.1 h⟩))
    exact Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul hsc).mul (Complex.continuous_conj.comp_continuousOn hQc))
  have hZ0 : volume Z = 0 := hZc.measure_zero _
  have hae : (ball 0 r ∩ Zᶜ : Set ℂ) =ᵐ[volume] ball 0 r := by
    rw [← sdiff_eq]; exact sdiff_null_ae_eq_self hZ0
  have hint : IntegrableOn E (ball 0 r ∩ Zᶜ) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hs.continuous.continuousOn
    refine Integrable.mono' (g := fun _ => 2 * M) (integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne)
      ((hEc.mono inter_subset_right).aestronglyMeasurable (isOpen_ball.inter hZo).measurableSet)
      ((ae_restrict_iff' (isOpen_ball.inter hZo).measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    have h1 := hM x (ball_subset_closedBall hx.1)
    have h2 := Ed_nonneg hθ1 (s x) (Q x)
    have h3 : |(θ * s x * conj (Q x)).re / ‖Q x‖| ≤ ‖s x‖ := by
      rw [abs_div, abs_norm]
      refine div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, hθ1, one_mul, RCLike.norm_conj]
    rw [Real.norm_of_nonneg h2, Ed]
    have := neg_abs_le ((θ * s x * conj (Q x)).re / ‖Q x‖); linarith
  refine ⟨hint.congr_set_ae hae.symm, ?_⟩
  rw [← setIntegral_congr_set hae]
  -- exhaustion
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hemono : Antitone e := fun a b h => by simp only [e]; gcongr
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set K : ℕ → Set ℂ := fun n => closedBall 0 (r - e n) ∩ {x | e n ≤ infDist x Z}
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt Z))
  have hKm : Monotone K := fun a b h x hx =>
    ⟨closedBall_subset_closedBall (by linarith [hemono h]) hx.1, (hemono h).trans hx.2⟩
  have hKZ : ∀ n, ∀ x ∈ K n, x ∈ ball 0 r ∩ Zᶜ := fun n x hx => by
    refine ⟨closedBall_subset_ball (by linarith [he n]) hx.1, fun h => ?_⟩
    have := hx.2
    simp only [mem_ofPred_eq] at this
    rw [infDist_zero_of_mem h] at this; linarith [he n]
  have hKu : ⋃ n, K n = ball 0 r ∩ Zᶜ := by
    refine Subset.antisymm (iUnion_subset fun n x hx => hKZ n x hx) fun x hx => mem_iUnion.2 ?_
    have h1 : 0 < infDist x Z := (hZcl.notMem_iff_infDist_pos hZne).1 hx.2
    have h2 : ‖x‖ < r := by simpa using hx.1
    obtain ⟨n, h3, h4⟩ := ((hel.eventually (gt_mem_nhds h1)).and (hel.eventually (gt_mem_nhds (sub_pos.2 h2)))).exists
    exact ⟨n, mem_closedBall_zero_iff.2 (by linarith), h3.le⟩
  have hlim := tendsto_setIntegral_of_monotone (f := E) (μ := volume) (fun n => (hKc n).measurableSet) hKm (by rw [hKu]; exact hint)
  rw [hKu] at hlim
  refine le_of_tendsto' hlim fun n => ?_
  have heq : ∀ x ∈ K n, E x = Ed θ (SS v Q x) (Q x) := fun x hx => by
    simp only [E]; rw [hsS x fun h => (hKZ n x hx).2 (Or.inl h)]
  rw [setIntegral_congr_fun (hKc n).measurableSet heq]
  refine D.area_compact H hθ hr (half_pos (he n)) (hKc n) (fun x hx => (hKZ n x hx).1) (fun x hx => ⟨?_, fun h => ?_⟩)
    (ContinuousOn.congr (hEc.mono fun x hx => (hKZ n x hx).2) fun x hx => (heq x hx).symm)
  · have h1 : infDist x Z ≤ infDist x S := infDist_le_infDist_of_subset subset_union_left ⟨0, H.partC.zero⟩
    have h2 : e n ≤ infDist x Z := hx.2
    linarith [he n]
  · exact (hKZ n x hx).2 (Or.inr ⟨fun h => (hKZ n x hx).2 (Or.inl h), h⟩)

end area

open Bornology


end GeneralMultibrot.UnboundedA2
