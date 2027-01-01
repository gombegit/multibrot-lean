/- Actual root vertex and critical orbit reduction adapted from Kaarel Kurik,
MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.SatelliteTwoCoordsHorn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg:CuspDegree]
/-- Lemma 2.4 as it is used in Lemma 18.5 (NEW): for `N ≥ N₀` the component attached to the component `i` at the
internal angle `1/N` has a center `c_N = ψ(e^v)`, with the coordinate `T = 2πi/v = N + τ` and `|τ| ≤ C₂₄`. At the
center the critical point has the period `N n`, so `u_N = F^N(0) = 0`. The constant `C₂₄` is absolute. -/
def Centers {ι : Type*} (S : ι → ℕ → Comp) (C₂₄ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ i, ∀ N : ℕ, N₀ ≤ N → ∃ v τ : ℂ, 2 * π * I / v = N + τ ∧ ‖τ‖ ≤ C₂₄ ∧ (S i 0).u N v = 0

lemma iter_tendsto {G : ℂ → ℂ → ℂ} {l : Filter ℕ} {v p : ℕ → ℂ}
    (hG : ∀ z, ContinuousAt (fun q : ℂ × ℂ => G q.1 q.2) (0, z)) (hv : Tendsto v l (𝓝 0)) (m : ℕ) :
    ∀ {z : ℂ}, Tendsto p l (𝓝 z) → Tendsto (fun N => (G (v N))^[m] (p N)) l (𝓝 ((G 0)^[m] z)) := by
  induction m with
  | zero => intro z hp; exact hp
  | succ m ih =>
    intro z hp
    simp only [Function.iterate_succ_apply']
    exact (hG _).tendsto.comp (hv.prodMk_nhds (ih hp))

/-- **Lemma 18.5**: for large `k` there is `τ_*` with `Ψ(τ_*) = 0` and `|τ_*| ≤ C₂₄`, the constant of Lemma 2.4. -/
theorem lemma_18_5 {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ} (H : RootHyp R S r) {C₂₄ : ℝ} {N₀ : ℕ}
    (hN : Centers S C₂₄ N₀) : ∃ k₀ : ℕ, ∀ i, k₀ ≤ (R i).k → ∃ τ : ℂ, ‖τ‖ ≤ C₂₄ ∧ (S i 0).psi τ = 0 := by
  obtain ⟨C, j₀, k₁, h1⟩ := H.loc
  obtain ⟨c₂, C', l₀, k₂, hc0, hc1, hC', h2⟩ := prop_16_9 H.passage
  obtain ⟨k₃, j₃, hj₃, h3⟩ := exists_est H.passage (δ := 1 / 400) (by norm_num)
  refine ⟨max k₁ (max k₂ k₃), fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  have L := h1 i hi.1
  set p : {p : ι × ℕ // p.2 < (R p.1).n} := ⟨(i, 0), H.n_pos i⟩
  have h2 := h2 p (by rw [H.k_eq]; exact hi.2.1)
  have h3 := h3 p (by rw [H.k_eq]; exact hi.2.2)
  set c := S i 0 with hc
  change ∀ q j l : ℕ, _ at h2
  have hN := hN i
  choose! v τ a1 a2 a3 using hN
  have hC0 : 0 ≤ C₂₄ := (norm_nonneg _).trans (a2 N₀ le_rfl)
  have hr := H.passage.r_pos
  have hcw := cw_pos
  -- `v_N → 0`
  have hvn : ∀ N : ℕ, N₀ ≤ N → C₂₄ < N → ‖v N‖ ≤ 2 * π / (N - C₂₄) := by
    intro N hN hN2
    have e1 : (N : ℝ) - C₂₄ ≤ ‖(N : ℂ) + τ N‖ := by
      have := norm_sub_le ((N : ℂ) + τ N) (τ N)
      rw [add_sub_cancel_right, Complex.norm_natCast] at this
      linarith [a2 N hN]
    have e2 : v N ≠ 0 := by
      intro h0
      have := a1 N hN
      rw [h0, div_zero] at this
      rw [← this, norm_zero] at e1; linarith
    have e3 : ‖(N : ℂ) + τ N‖ * ‖v N‖ = 2 * π := by
      rw [← norm_mul, ← a1 N hN, div_mul_cancel₀ _ e2, norm_tpi]
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right e1 (norm_nonneg (v N))
    linarith
  have hv0 : Tendsto v atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => 2 * π / ((N : ℝ) - C₂₄)) ?_ ?_
    · obtain ⟨M, hM⟩ := exists_nat_gt C₂₄
      filter_upwards [eventually_ge_atTop (max N₀ M)] with N hN
      simp only [max_le_iff] at hN
      exact hvn N hN.1 (hM.trans_le (by exact_mod_cast hN.2))
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- the turns
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max (C₂₄ / c₂) (max (2000 * C₂₄) (2000 * C')))
  obtain ⟨lt, hlt, hbig⟩ := exists_big C j₀ (max (max l₀ j₃) M₁)
  have hlts : ∀ l, lt ≤ l → l₀ ≤ l ∧ j₃ ≤ l ∧ C₂₄ ≤ c₂ * l ∧ 2000 * C₂₄ < l ∧ 2000 * C' < l := by
    intro l hl
    have b0 := hlt.trans hl
    simp only [max_le_iff] at b0
    have b1 : (M₁ : ℝ) ≤ l := by exact_mod_cast b0.2
    have b2 := hM₁.trans_le b1
    simp only [max_lt_iff] at b2
    refine ⟨b0.1.1, b0.1.2, ?_, b2.2.1, b2.2.2⟩
    have := b2.1; rw [div_lt_iff₀ hc0] at this; linarith
  -- the passages
  have pass : ∀ l, lt ≤ l → ∀ᶠ N in atTop, ∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l := by
    intro l hl
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    have hl0 : (0 : ℝ) < l := by linarith
    have e1 : ∀ᶠ N in atTop, ‖(l : ℂ) * v N‖ ≤ 2 * cw := by
      have : Tendsto (fun N => ‖(l : ℂ) * v N‖) atTop (𝓝 0) := by
        have := (hv0.const_mul (l : ℂ)).norm; simpa using this
      exact (this.eventually (gt_mem_nhds (by positivity : 0 < 2 * cw))).mono fun _ h => h.le
    obtain ⟨M, hM⟩ := exists_nat_gt ((l : ℝ) / c₂)
    filter_upwards [e1, eventually_ge_atTop (max N₀ (max M (2 * l)))] with N e2 e3
    simp only [max_le_iff] at e3
    have e4 : (l : ℝ) ≤ c₂ * N := by
      have : (l : ℝ) / c₂ < N := hM.trans_le (by exact_mod_cast e3.2.1)
      rw [div_lt_iff₀ hc0] at this; linarith
    obtain ⟨x, ⟨⟨x1, x2⟩, ⟨y, y1, y2⟩, y3⟩, -⟩ := (h2 N l l b1 le_rfl e4 (v N) (τ N) (a1 N e3.1)
      ((a2 N e3.1).trans b3)).1 0 (by simp; positivity) (by rw [sub_zero]; exact (a2 N e3.1).trans b3)
    have hE := (h3 l b2 (v N) e2).2
    have x3 : x = 0 := hE.Ax_inj hl0 e2 (ball_subset_ball (by norm_num) x1) (mem_ball_self (by norm_num))
      (by rw [Est.Ax_zero]; exact x2)
    rw [x3, Est.ch_zero] at y2 y3
    have e5 : (c.F (v N))^[N - l - l] (c.u l (v N)) = c.u (N - l) (v N) := by
      rw [Comp.u, Comp.u, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    refine ⟨y, ball_subset_closedBall y1, by rw [← e5]; exact y2, ?_⟩
    rw [sub_zero] at y3
    have e6 : c.bx l (v N) y = c.b l (v N) ((c.F (v N))^[N - l - l] (c.u l (v N))) := by
      rw [Comp.bx]; exact congrArg _ y2.symm
    rw [e6]; exact y3
  have pick : ∀ l N : ℕ, ∃ y : ℂ, (∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l) →
      y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧ c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l := by
    intro l N
    by_cases h : ∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l
    · obtain ⟨y, hy⟩ := h; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using pick
  -- all limits at once, along an ultrafilter
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hvU : Tendsto v 𝒰 (𝓝 0) := hv0.mono_left hU
  have cpt : ∀ (K : Set ℂ) (q : ℕ → ℂ), IsCompact K → (∀ᶠ N in (𝒰 : Filter ℕ), q N ∈ K) → ∃ x ∈ K, Tendsto q 𝒰 (𝓝 x) := by
    intro K q hK hq
    exact hK.ultrafilter_le_nhds' (𝒰.map q) hq
  obtain ⟨τs, hτs, hτlim⟩ := cpt (closedBall 0 C₂₄) τ (isCompact_closedBall _ _)
    (hU (by filter_upwards [eventually_ge_atTop N₀] with N hN; simpa using a2 N hN))
  have hevY : ∀ l, lt ≤ l → ∀ᶠ N in (𝒰 : Filter ℕ), Y l N ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) (Y l N) ∧ ‖c.bx l (v N) (Y l N) - τ N‖ ≤ C' / l := fun l hl =>
    hU ((pass l hl).mono fun N hN => hY l N hN)
  have limY : ∀ l, ∃ y : ℂ, lt ≤ l → y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧ Tendsto (Y l) 𝒰 (𝓝 y) := fun l => by
    by_cases hl : lt ≤ l
    · obtain ⟨y, h1, h2⟩ := cpt _ (Y l) (isCompact_closedBall _ _) ((hevY l hl).mono fun _ h => h.1)
      exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose y hy using limY
  have h0r : ‖(0 : ℂ)‖ < r := by simpa using hr
  -- the limit points
  have limu : ∀ l, lt ≤ l → Tendsto (fun N => c.u (N - l) (v N)) 𝒰 (𝓝 (c.ch l 0 (y l))) := fun l hl => by
    have h4 : ContinuousAt (fun q : ℂ × ℂ => c.ch l q.1 q.2) (0, y l) := (ch_joint H.passage p l h0r).continuousAt
    refine (h4.tendsto.comp (hvU.prodMk_nhds (hy l hl).2)).congr' ?_
    filter_upwards [hevY l hl] with N hN using hN.2.1.symm
  have hFc : ∀ z, ContinuousAt (fun q : ℂ × ℂ => c.F q.1 q.2) (0, z) := fun z =>
    (H.passage.analytic p (0, z) ⟨by simpa using hr, mem_univ _⟩).continuousAt
  have chain : ∀ l i, lt ≤ l → (c.F 0)^[i] (c.ch (l + i) 0 (y (l + i))) = c.ch l 0 (y l) := by
    intro l i hl
    have h4 := iter_tendsto hFc hvU i (limu (l + i) (by omega))
    refine tendsto_nhds_unique h4 ((limu l hl).congr' ?_)
    refine hU ?_
    filter_upwards [eventually_ge_atTop (l + i)] with N hN
    rw [Comp.u, Comp.u, ← Function.iterate_add_apply]; congr 2; omega
  have zero : ∀ l, lt ≤ l → (c.F 0)^[l] (c.ch l 0 (y l)) = 0 := by
    intro l hl
    have h4 := iter_tendsto hFc hvU l (limu l hl)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    refine hU ?_
    filter_upwards [eventually_ge_atTop (max N₀ l)] with N hN
    simp only [max_le_iff] at hN
    rw [← a3 N hN.1, Comp.u, Comp.u, ← Function.iterate_add_apply]; congr 2; omega
  have coord : ∀ l, lt ≤ l → ‖c.bx l 0 (y l) - τs‖ ≤ C' / l := by
    intro l hl
    obtain ⟨n1, -⟩ := L.big_num (hbig.mono hl)
    have h5 : y l ∈ Nn := mem_half (by
      have := (hy l hl).1; rw [mem_closedBall, dist_eq_norm] at this; linarith)
    have h4 : ContinuousAt (fun q : ℂ × ℂ => c.bx l q.1 q.2) (0, y l) :=
      ((Ax_joint H.passage p h0r (L.est n1) h5).continuousAt.neg).sub continuousAt_const
    have h6 := ((h4.tendsto.comp (hvU.prodMk_nhds (hy l hl).2)).sub hτlim).norm
    exact le_of_tendsto h6 ((hevY l hl).mono fun N hN => hN.2.2)
  have hτn : ‖τs‖ ≤ C₂₄ := by simpa using hτs
  refine ⟨τs, hτn, ?_⟩
  -- the limit points are `P_l(t_l)`
  set t : ℕ → ℂ := fun l => c.bx l 0 (y l) with ht
  have hsm : ∀ l, lt ≤ l → C' / l ≤ 1 / 2000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    rw [div_le_iff₀ (by linarith)]; linarith
  have tn : ∀ l, lt ≤ l → ‖t l‖ < l / 1000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    obtain ⟨-, n2, -⟩ := L.big_num (hbig.mono hl)
    have h5 := norm_le_norm_add_norm_sub' (t l) τs
    have h6 := coord l hl
    have h7 := hsm l hl
    change ‖t l - τs‖ ≤ _ at h6
    linarith
  have hPt : ∀ l, lt ≤ l → c.ch l 0 (y l) = c.P l (t l) := fun l hl => by
    obtain ⟨n1, n2, -⟩ := L.big_num (hbig.mono hl)
    have h5 := (hy l hl).1
    have := (L.est n1).eq_xout (L.base.pos0 n1) (Loc.v0 l) (x := y l)
      (closedBall_subset_ball (by norm_num) h5) (by have := tn l hl; simp only [ht] at this; linarith)
    rw [Comp.P, ← this]
  have hτl : ∀ l, lt ≤ l → ‖τs‖ < l / 1000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    linarith
  -- `P_l^* = Ψ(l + τ_*)`
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hbig
  have b1 := (L.Bi_spec hbig (hτl lt le_rfl)).1
  have hcast : ∀ i : ℕ, (lt : ℝ) ≤ (lt + i : ℕ) := fun i => by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  have tn2 : ∀ i : ℕ, ‖t (lt + i)‖ < lt / 800 := fun i => by
    have h5 := norm_le_norm_add_norm_sub' (t (lt + i)) τs
    have h6 := coord (lt + i) (by omega)
    change ‖t (lt + i) - τs‖ ≤ _ at h6
    have h7 := hsm (lt + i) (by omega)
    have h8 := hτl lt le_rfl
    linarith
  have b2 : Tendsto (fun i => c.B lt i (t (lt + i)) - c.B lt i τs) atTop (𝓝 0) := by
    have t3 : Tendsto (fun i : ℕ => 2 * (C' / ((lt + i : ℕ) : ℝ))) atTop (𝓝 0) := by
      have : Tendsto (fun i : ℕ => ((lt + i : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact (tendsto_add_atTop_nat lt).congr fun i => add_comm i lt
      simpa using ((tendsto_const_nhds (x := C')).div_atTop this).const_mul 2
    refine squeeze_zero_norm (fun i => ?_) t3
    have h8 := hτl lt le_rfl
    exact (L.B_lip hbig i (tn2 i) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (coord (lt + i) (by omega)) two_pos.le)
  have b3 : Tendsto (fun i => c.B lt i (t (lt + i))) atTop (𝓝 (c.Bi lt τs)) := by
    have := b2.add b1; rw [zero_add] at this; exact this.congr fun i => by ring
  have h3 : ‖c.Bi lt τs‖ < lt / 100 := by
    have h7 := (L.Bi_est hbig).2.1 _ (hτl lt le_rfl)
    have h4 := norm_le_norm_add_norm_sub' (c.Bi lt τs) τs
    have h5 := hτl lt le_rfl
    have : 4 * C / lt = 4 * (C / lt) := by ring
    linarith
  have b4 := (L.P_diffAt n1 h3).continuousAt.tendsto.comp b3
  have b5 : c.ch lt 0 (y lt) = c.P lt (c.Bi lt τs) := by
    refine tendsto_nhds_unique tendsto_const_nhds (b4.congr fun i => ?_)
    have hp : 0 ≤ 2 * C / (lt + i) := by positivity
    have e0 : 2 * C / lt = 2 * (C / lt) := by ring
    simp only [Function.comp]
    rw [← (L.B_spec hbig i (t (lt + i)) (by have := tn2 i; linarith)).1, ← hPt _ (by omega), chain lt i le_rfl]
  have b6 := L.psi_eq lt τs lt hbig le_rfl (hτl lt le_rfl)
  rw [Nat.sub_self, Function.iterate_zero, id, ← b5] at b6
  rw [← L.psi_iter lt τs, add_comm, b6, ← L.F_eq]
  exact zero lt le_rfl

lemma D_compl {R : Root} (hB : Basins R) (hn : 0 < R.n) {i : ℕ} (hi0 : 0 < i) (hin : i < R.n) {z : ℂ}
    (hz : (f R.c)^[i] z = 0) (m : ℕ) : R.F^[m + 1] z ∉ R.D 0 := by
  obtain ⟨hzi, hdis, hFD, -⟩ := lemma_18_1a hB hn
  have h1 : R.F z = R.z (R.n - i) := by
    rw [Root.F, Root.z, ← hz, ← Function.iterate_add_apply, Nat.sub_add_cancel hin.le]
  have h2 : MapsTo R.F (R.D (R.n - i)) (R.D (R.n - i)) := fun x hx => by
    have := mem_image_of_mem R.F hx; rwa [hFD _ (by omega)] at this
  have h3 : R.z (R.n - i) ∈ R.D (R.n - i) := mem_connectedComponentIn (hzi _)
  rw [Function.iterate_succ_apply, h1]
  exact fun h => disjoint_left.1 (hdis 0 hn (R.n - i) (by omega) (by omega)) h (h2.iterate m h3)


end GeneralMultibrot.SatelliteTwoCoords
