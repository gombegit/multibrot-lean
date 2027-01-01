/- Actual degree-d normalized analytic Banach slice: polynomial
perturbations preserve the entire critical jet through degree d.
Degree-general adaptation of pinned Kurik MLC/HybridCharts.lean
(Tan) and MLC/LgA.lean (closedness/Schwarz bound). -/
module
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
namespace GeneralMultibrot.ActualPrimitiveBanachSlice
set_option maxHeartbeats 2400000

def Nrm (d:ℕ)(g:ℂ→ℂ):Prop:=(fun z=>g z-g 0-z^d) =O[𝓝 0] fun z:ℂ=>z^(d+1)

def Tan (d:ℕ) (U : Set ℂ) : Submodule ℂ (BoundedContinuousFunction (closure U) ℂ) where
  carrier := {h | ∃ F : ℂ → ℂ, DiffContOnCl ℂ F U ∧ (∀ z, h z = F z) ∧ (fun z => F z - F 0) =O[𝓝 0] fun z : ℂ => z ^ (d+1)}
  zero_mem' := ⟨0, diffContOnCl_const, fun _ => rfl, by simpa using isBigO_zero _ _⟩
  add_mem' := by
    rintro a b ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩
    refine ⟨F + F', h1.add h1', fun z => by simp [h2, h2'], (h3.add h3').congr_left fun z => ?_⟩
    simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c a ⟨F, h1, h2, h3⟩
    refine ⟨c • F, h1.const_smul c, fun z => by simp [h2], (h3.const_mul_left c).congr_left fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The map `f = z^d + h` on the closure of `U`. -/
noncomputable def fn {d:ℕ} {U : Set ℂ} (h : Tan d U) (z : ℂ) : ℂ :=
  open Classical in if hz : z ∈ closure U then h.1 ⟨z, hz⟩ + z ^ d else 0

lemma fn_of {d:ℕ} {U : Set ℂ} (h : Tan d U) {z : ℂ} (hz : z ∈ closure U) : fn h z = h.1 ⟨z, hz⟩ + z ^ d := by
  rw [fn, dite_eq_left hz]


section
variable {d:ℕ}{U:Set ℂ}
lemma exists_tan (hb : Bornology.IsBounded U) {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F U)
    (h3 : (fun z => F z - F 0) =O[𝓝 0] fun z : ℂ => z ^ (d+1)) : ∃ h : Tan d U, ∀ z : closure U, h.1 z = F z := by
  have hc : IsCompact (closure U) := hb.isCompact_closure
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  let h : BoundedContinuousFunction (closure U) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => F z, hF.continuousOn.domRestrict⟩
  exact ⟨⟨h, F, hF, fun z => rfl, h3⟩, fun z => rfl⟩

lemma fn_sub_le (h h' : Tan d U) {z : ℂ} (hz : z ∈ closure U) : ‖fn h z - fn h' z‖ ≤ ‖h - h'‖ := by
  have := (h - h').1.norm_coe_le_norm ⟨z, hz⟩
  rw [fn_of h hz, fn_of h' hz, add_sub_add_right_eq_sub]
  exact this

lemma tan_dist_le {h h' : Tan d U} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ z ∈ closure U, ‖fn h z - fn h' z‖ ≤ C) :
    ‖h - h'‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).2 fun z => ?_
  have := hh z z.2
  rwa [fn_of h z.2, fn_of h' z.2, add_sub_add_right_eq_sub] at this

lemma fn_diff (h : Tan d U) : DifferentiableOn ℂ (fn h) U ∧ ContinuousOn (fn h) (closure U) := by
  obtain ⟨F, h1, h2, h3⟩ := h.2
  have he : EqOn (fn h) (fun z => F z + z ^ d) (closure U) := fun z hz => by rw [fn_of h hz]; congr 1; exact h2 _
  exact ⟨(h1.differentiableOn.add (differentiable_pow d).differentiableOn).congr fun z hz => he (subset_closure hz),
    (h1.continuousOn.add (continuous_pow d).continuousOn).congr he⟩

lemma fn_nrm (hd:0<d) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (h : Tan d U) : Nrm d (fn h) := by
  obtain ⟨F, h1, h2, h3⟩ := h.2
  refine (EventuallyEq.trans_isBigO ?_ h3)
  filter_upwards [hU.mem_nhds h0] with z hz
  have e : ∀ w ∈ U, fn h w = F w + w ^ d := fun w hw => by rw [fn_of h (subset_closure hw)]; congr 1; exact h2 _
  rw [e z hz, e 0 h0, zero_pow hd.ne']; ring

lemma jet_remainder_bound (hd:0<d) {ρ : ℝ} (hU : IsOpen U) (hρ : 0 < ρ) (hρU : ball 0 ρ ⊆ U) (h : Tan d U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    ‖(fn h z - z ^ d) - fn h 0‖ ≤ 2 * ‖h‖ / ρ ^ (d+1) * ‖z‖ ^ (d+1) := by
  have h00 : (0 : ℂ) ∈ U := hρU (mem_ball_self hρ)
  have hv : ∀ w ∈ U, ‖fn h w - w ^ d‖ ≤ ‖h‖ := fun w hw => by
    rw [fn_of h (subset_closure hw), add_sub_cancel_right]; exact h.1.norm_coe_le_norm _
  have hdiff : DifferentiableOn ℂ (fun w => fn h w - w ^ d) (ball 0 ρ) := ((fn_diff h).1.mono hρU).sub (by fun_prop)
  have h7 : (fun w => (fn h w - w ^ d) - (fn h 0 - 0 ^ d)) =O[𝓝 0] fun w : ℂ => w ^ (d+1) := (fn_nrm hd hU h00 h).congr_left fun w => by rw [zero_pow hd.ne',sub_zero];ring
  have h8 : (fun w => (fn h w - w ^ d) - (fn h 0 - 0 ^ d)) =o[𝓝 0] fun w : ℂ => ‖w - 0‖ ^ d := by
    have := h7.trans_isLittleO (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self d) (𝕜 := ℂ))
    simpa using this.norm_right
  have h9 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := 2 * ‖h‖) hdiff (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    have := hv w (hρU hw); have := hv 0 h00
    exact (norm_sub_le _ _).trans (by linarith)) h8 hz
  rw [dist_eq_norm, dist_zero_right] at h9
  have e : fn h 0 - (0 : ℂ) ^ d = fn h 0 := by rw [zero_pow hd.ne',sub_zero]
  rw [e] at h9
  refine h9.trans_eq ?_
  rw [div_pow]; ring

/-- **the slice is a Banach space** -/
theorem complete (hd:0<d) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) : CompleteSpace (Tan d U) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hcl : IsClosed (Tan d U : Set (BoundedContinuousFunction (closure U) ℂ)) := by
    refine IsSeqClosed.isClosed fun h k hh hk => ?_
    let H : ℕ → Tan d U := fun n => ⟨h n, hh n⟩
    let F : ℂ → ℂ := fun z => open Classical in if hz : z ∈ closure U then k ⟨z, hz⟩ else 0
    have hF : ∀ z (hz : z ∈ closure U), F z = k ⟨z, hz⟩ := fun z hz => by simp only [F, dite_eq_left hz]
    have hval : ∀ n z (hz : z ∈ closure U), fn (H n) z - z ^ d = h n ⟨z, hz⟩ := fun n z hz => by rw [fn_of _ hz, add_sub_cancel_right]
    have huni : TendstoUniformlyOn (fun n z => fn (H n) z - z ^ d) F atTop (closure U) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hk ε hε] with n hn z hz
      have h5 := (BoundedContinuousFunction.dist_coe_le_dist (f := h n) (g := k) ⟨z, hz⟩).trans_lt hn
      rw [hF z hz, hval n z hz, dist_comm]; exact h5
    have hFd : DifferentiableOn ℂ F U := (huni.mono subset_closure).tendstoLocallyUniformlyOn.differentiableOn (.of_forall fun n => (fn_diff (H n)).1.sub (by fun_prop)) hU
    have hFc : ContinuousOn F (closure U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (map_continuous k).congr fun z => (hF z z.2).symm
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto h hk).exists_norm_le
    refine ⟨F, ⟨hFd, hFc⟩, fun z => (hF z z.2).symm, Asymptotics.IsBigO.of_bound (2 * B / ρ ^ (d+1)) ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    have h1 := (huni.tendsto_at (subset_closure (hρU hz))).sub (huni.tendsto_at (subset_closure h0))
    refine le_of_tendsto h1.norm (.of_forall fun n => ?_)
    have h2 := jet_remainder_bound hd hU hρ hρU (H n) hz
    have h3 : ‖H n‖ ≤ B := hB _ (mem_range_self n)
    rw [norm_pow]
    calc ‖(fn (H n) z - z ^ d) - (fn (H n) 0 - 0 ^ d)‖ = ‖(fn (H n) z - z ^ d) - fn (H n) 0‖ := by rw [zero_pow hd.ne',sub_zero]
      _ ≤ _ := h2.trans (by gcongr)
  exact hcl.completeSpace_coe

end
end GeneralMultibrot.ActualPrimitiveBanachSlice


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
