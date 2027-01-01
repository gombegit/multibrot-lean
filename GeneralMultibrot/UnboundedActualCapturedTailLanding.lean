/- Uniform true landing of the captured ray tails at a repelling
return. Degree-neutral source Kurik Transport123 §6, pinned 1927e00d,
Apache-2.0. Compact fundamental arcs enter the trapping disk uniformly. -/
module
public import GeneralMultibrot.UnboundedActualCapturedTailContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCapturedTailContinuity
namespace GeneralMultibrot.UnboundedActualCapturedTailLanding
set_option maxHeartbeats 2400000

theorem landing {F g : ℂ → ℂ} {U : Set ℂ} {α a : ℂ} {n : ℕ} {a₀ : ℝ} {T : ℝ → ℂ} (hn : 0 < n) (hαU : α ∈ U) (hg : ContinuousOn g U) (hm : MapsTo g U U) (hi : ∀ z ∈ U, F (g z) = z)
    (hgα : g α = α) (hc : ∀ z ∈ U, Tendsto (fun m => g^[m] z) atTop (𝓝 α)) (hF : HasDerivAt F a α) (hFα : F α = α) (ha : 1 < ‖a‖) (hT : ContinuousOn T (Icc a₀ (a₀ + n)))
    (hTU : ∀ d ≥ a₀, T d ∈ U) (hTs : ∀ d ≥ a₀, T (d + n) = g (T d)) : Tendsto T atTop (𝓝 α) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set lam : ℝ := (‖a‖ + 1) / 2 with hlam
  have hl1 : 1 < lam := by rw [hlam]; linarith
  -- expansion near `α`
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ z, ‖z - α‖ < r → lam * ‖z - α‖ ≤ ‖F z - α‖ := by
    have h2 := hF.isLittleO.def (show 0 < (‖a‖ - 1) / 2 by linarith)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r, hr, fun z hz => ?_⟩
    have h4 := h3 (by rwa [dist_eq_norm] : dist z α < r)
    rw [hFα] at h4
    have h5 : ‖(z - α) • a‖ ≤ ‖F z - α‖ + ‖F z - α - (z - α) • a‖ := by
      calc _ = ‖(F z - α) - (F z - α - (z - α) • a)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul] at h5
    rw [hlam]; nlinarith [norm_nonneg (z - α)]
  -- contraction of `g`
  obtain ⟨r', hr', h2⟩ : ∃ r' > 0, ∀ z ∈ U, ‖z - α‖ < r' → ‖g z - α‖ ≤ lam⁻¹ * ‖z - α‖ := by
    obtain ⟨r', hr', h3⟩ := Metric.continuousWithinAt_iff.1 (hg α hαU) r hr
    refine ⟨r', hr', fun z hz hzr => ?_⟩
    have h4 := h3 hz (by rwa [dist_eq_norm])
    rw [hgα, dist_eq_norm] at h4
    have h5 := h1 _ h4
    rw [hi z hz] at h5
    rwa [← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]
  have hq0 : 0 ≤ lam⁻¹ := by positivity
  have hq1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have h3 : ∀ z ∈ U, ‖z - α‖ < r' → ∀ m : ℕ, ‖g^[m] z - α‖ ≤ lam⁻¹ ^ m * r' := fun z hz hzr m => by
    have h4 : ‖g^[m] z - α‖ ≤ lam⁻¹ ^ m * ‖z - α‖ := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h5 : lam⁻¹ ^ m * ‖z - α‖ ≤ 1 * ‖z - α‖ := by gcongr; exact pow_le_one₀ hq0 hq1.le
        refine (h2 _ (hm.iterate m hz) (by linarith)).trans ?_
        rw [pow_succ', mul_assoc]; gcongr
    exact h4.trans (by gcongr)
  have hgm : ∀ m : ℕ, ContinuousOn g^[m] U := fun m => by
    induction m with
    | zero => exact continuousOn_id
    | succ m ih => rw [Function.iterate_succ']; exact hg.comp ih (hm.iterate m)
  -- uniformly on the fundamental arc
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ d ∈ Icc a₀ (a₀ + n), ∀ m : ℕ, ‖g^[M + m] (T d) - α‖ ≤ lam⁻¹ ^ m * r' := by
    have key : ∃ M : ℕ, ∀ d ∈ Icc a₀ (a₀ + n), ∀ m ≥ M, ‖g^[m] (T d) - α‖ < r' := by
      refine isCompact_Icc.induction_on (p := fun s => ∃ M : ℕ, ∀ d ∈ s, ∀ m ≥ M, d ∈ Icc a₀ (a₀ + n) → ‖g^[m] (T d) - α‖ < r') ⟨0, by simp⟩ ?_ ?_ ?_ |>.imp fun M h d hd m hm' => h d hd m hm' hd
      · rintro s t hst ⟨M, h⟩; exact ⟨M, fun d hd => h d (hst hd)⟩
      · rintro s t ⟨M, h⟩ ⟨M', h'⟩
        refine ⟨max M M', fun d hd m hm' => ?_⟩
        rcases hd with hd | hd
        · exact h d hd m (le_trans (le_max_left _ _) hm')
        · exact h' d hd m (le_trans (le_max_right _ _) hm')
      · intro d hd
        obtain ⟨m₀, h4⟩ := (Metric.tendsto_atTop.1 (hc _ (hTU d hd.1)) r' hr').imp fun m h => h m le_rfl
        have h5 : ContinuousWithinAt (fun d => g^[m₀] (T d)) (Icc a₀ (a₀ + n)) d := ((hgm m₀).comp hT fun d hd => hTU d hd.1) d hd
        refine ⟨_, inter_mem (h5 (Metric.ball_mem_nhds _ (show 0 < r' - dist (g^[m₀] (T d)) α by linarith))) self_mem_nhdsWithin, m₀, fun x hx m hm' hx' => ?_⟩
        have h6 : ‖g^[m₀] (T x) - α‖ < r' := by
          have h7 : dist (g^[m₀] (T x)) (g^[m₀] (T d)) < r' - dist (g^[m₀] (T d)) α := hx.1
          rw [← dist_eq_norm]; linarith [dist_triangle (g^[m₀] (T x)) (g^[m₀] (T d)) α]
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm'
        rw [Function.iterate_add_apply]
        have h8 := h3 _ (hm.iterate m₀ (hTU x hx'.1)) h6
        cases i with
        | zero => simpa using h6
        | succ i =>
          have h9 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero i)
          exact (h8 (i + 1)).trans_lt (by calc _ < 1 * r' := mul_lt_mul_of_pos_right h9 hr'
                                            _ = r' := one_mul _)
    obtain ⟨M, hM⟩ := key
    refine ⟨M, fun d hd m => ?_⟩
    rw [add_comm, Function.iterate_add_apply]
    exact h3 _ (hm.iterate M (hTU d hd.1)) (hM d hd M le_rfl) m
  have hTi : ∀ d ≥ a₀, ∀ i : ℕ, T (d + i * n) = g^[i] (T d) := fun d hd i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ← ih, ← hTs _ (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]; congr 1; push_cast; ring
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨m₁, hm₁⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r').eventually_lt_const (show 0 * r' < e by simpa using he) |>.exists_forall_of_atTop
  refine ⟨a₀ + (M + m₁ : ℕ) * n, fun d hd => ?_⟩
  set i := ⌊(d - a₀) / n⌋₊ with hi'
  have hd0 : (0 : ℝ) ≤ (M + m₁ : ℕ) * n := by positivity
  have hd1 : a₀ + (M + m₁ : ℕ) * n ≤ d := hd
  have hda : 0 ≤ (d - a₀) / n := div_nonneg (by linarith) hn'.le
  have h5 := Nat.floor_le hda
  have h6 := Nat.lt_floor_add_one ((d - a₀) / n)
  rw [le_div_iff₀ hn'] at h5
  rw [div_lt_iff₀ hn'] at h6
  have h7 : M + m₁ ≤ i := by rw [hi', Nat.le_floor_iff hda, le_div_iff₀ hn']; linarith
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h7
  have h8 := hM (d - i * n) ⟨by linarith, by linarith⟩ (m₁ + m)
  rw [show d = d - i * n + i * n by ring, hTi _ (by linarith), dist_eq_norm]
  rw [← add_assoc, ← hm'] at h8
  exact h8.trans_lt (hm₁ _ (Nat.le_add_right _ _))

theorem actual_captured_tails_land {D n N M j:ℕ} {S:Set ℂ} {c α:ℂ→ℂ}
    {y:Bool→ℝ→ℂ→ℂ} {U:ℂ→Set ℂ}{g:ℂ→ℂ→ℂ}
    (B:TailInput D n N M j S c α y U g) (hSo:IsOpen S)(hSc:Convex ℝ S)
    {μ:ℂ}(hμ:μ∈S)(σ:Bool)
    (hF:HasDerivAt ((criticalIter D (c μ))^[n]) (deriv ((criticalIter D (c μ))^[n]) (α μ)) (α μ))
    (hRep:1<‖deriv ((criticalIter D (c μ))^[n]) (α μ)‖):
    Tendsto (fun t=>tail n y g j σ t μ) atTop (𝓝 (α μ)):=by
  let a₀:ℝ:=((j+1)*n:ℕ)
  have hc:=B.capture μ hμ
  have hFα:(criticalIter D (c μ))^[n] (α μ)=α μ:=by
    have hh:=hc.inv _ hc.mem
    rwa [hc.fix] at hh
  have hnR:0<(n:ℝ):=by exact_mod_cast B.hn
  have ha0:0<a₀:=by dsimp[a₀];push_cast;positivity
  have hTcont:ContinuousOn (fun t=>tail n y g j σ t μ) (Icc a₀ (a₀+n)):=
    (tail_cont B hSo hSc σ).comp (f:=fun t:ℝ=>(μ,t)) (by fun_prop) (fun t ht=>⟨hμ,ha0.trans_le ht.1⟩)
  refine landing B.hn hc.mem hc.cont hc.maps hc.inv hc.fix hc.contr hF hFα hRep hTcont ?_ ?_
  · intro t ht
    apply tail_mem B σ hμ
    exact le_trans (by dsimp[a₀];push_cast;linarith [hnR]) ht
  · intro t ht
    apply tail_succ B σ hμ
    exact le_trans (by dsimp[a₀];push_cast;linarith [hnR]) ht
end GeneralMultibrot.UnboundedActualCapturedTailLanding
