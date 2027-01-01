/-
SPDX-License-Identifier: Apache-2.0
Degree-independent invariant arc argument from Kaarel Kurik,
mandelbrot-mlc, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/PrimModel.lean, repelling fixed points section. The original
proof is reproduced with qualified imports/namespace.
-/
module
public import GeneralMultibrot.PrimitiveRegulatedCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrimitiveRegulatedCore
namespace GeneralMultibrot.PrimitiveRepellingArc
noncomputable section
set_option maxHeartbeats 5000000
lemma repel_near {ψ : ℂ → ℂ} (hd : Differentiable ℂ ψ) {q : ℂ} (hq : ψ q = q) (h : 1 < ‖deriv ψ q‖) :
    ∃ η > 0, ∀ w, dist w q < η → w ≠ q → dist w q < dist (ψ w) q := by
  have h1 := (hasDerivAt_iff_isLittleO.1 (hd q).hasDerivAt).def (c := (‖deriv ψ q‖ - 1) / 2) (by linarith)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun w hw hne => ?_⟩
  have h3 := h2 hw
  rw [hq, smul_eq_mul] at h3
  rw [dist_eq_norm, dist_eq_norm]
  have h4 : 0 < ‖w - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h5 := norm_sub_norm_le ((w - q) * deriv ψ q) ((w - q) * deriv ψ q - (ψ w - q))
  rw [sub_sub_cancel, norm_sub_rev ((w - q) * deriv ψ q), norm_mul] at h5
  nlinarith

/-- "The fixed points of `ψ` on `γ` … are repelling, so near each of them `ψ` moves the points of `γ` away from it on both sides": a homeomorphism of an arc that fixes the
ends has a fixed point that is not repelling. -/
lemma no_repelling {A : Set ℂ} {y e : ℂ} (hA : Arc y e A) (hne : y ≠ e) {ψ : ℂ → ℂ} (hd : Differentiable ℂ ψ) (hi : InjOn ψ A) (him : ψ '' A = A)
    (h1 : ψ y = y) (h2 : ψ e = e) (hrep : ∀ q ∈ A, ψ q = q → 1 < ‖deriv ψ q‖) : False := by
  obtain ⟨γ, s, t, hst, hc, hγ, e1, e2, rfl⟩ := hA
  have hst' : s < t := lt_of_le_of_ne hst fun h => hne (by rw [← e1, ← e2, h])
  obtain ⟨τ, p1, p2⟩ := exists_inv isCompact_Icc hc hγ
  have hmem : ∀ q ∈ Icc s t, ψ (γ q) ∈ γ '' Icc s t := fun q hq => him ▸ ⟨γ q, ⟨q, hq, rfl⟩, rfl⟩
  set h : ℝ → ℝ := fun q => τ (ψ (γ q)) with hh
  have hhI : MapsTo h (Icc s t) (Icc s t) := fun q hq => by
    obtain ⟨q', hq', he⟩ := hmem q hq
    simp only [hh, ← he, p2 q' hq']; exact hq'
  have hγh : ∀ q ∈ Icc s t, γ (h q) = ψ (γ q) := fun q hq => by
    obtain ⟨q', hq', he⟩ := hmem q hq
    simp only [hh, ← he, p2 q' hq']
  have hhc : ContinuousOn h (Icc s t) := p1.comp (hd.continuous.comp_continuousOn hc) hmem
  have hhi : InjOn h (Icc s t) := fun q hq q' hq' he => hγ hq hq' (hi ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩ (by rw [← hγh q hq, ← hγh q' hq', he]))
  have hs : h s = s := by simp only [hh]; rw [e1, h1, ← e1]; exact p2 s (left_mem_Icc.2 hst)
  have ht : h t = t := by simp only [hh]; rw [e2, h2, ← e2]; exact p2 t (right_mem_Icc.2 hst)
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc hst (by rw [hs, ht]; exact hst) hhc hhi
  -- every point is fixed
  have hfix : ∀ q ∈ Icc s t, h q = q := by
    intro q hq
    by_contra hqne
    have hIt : ∀ n, h^[n] q ∈ Icc s t := fun n => by
      induction n with
      | zero => exact hq
      | succ n ih => rw [Function.iterate_succ_apply']; exact hhI ih
    obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n => h^[n] q) atTop (𝓝 l) := by
      rcases lt_or_gt_of_ne hqne with h3 | h3
      · have : Antitone fun n => h^[n] q := antitone_nat_of_succ_le fun n => by
          induction n with
          | zero => exact h3.le
          | succ n ih =>
            exact (Function.iterate_succ_apply' h (n + 1) q).le.trans ((hmono.monotoneOn (hIt _) (hIt _) ih).trans (Function.iterate_succ_apply' h n q).ge)
        exact ⟨_, tendsto_atTop_ciInf this ⟨s, by rintro _ ⟨n, rfl⟩; exact (hIt n).1⟩⟩
      · have : Monotone fun n => h^[n] q := monotone_nat_of_le_succ fun n => by
          induction n with
          | zero => exact h3.le
          | succ n ih =>
            exact (Function.iterate_succ_apply' h n q).le.trans ((hmono.monotoneOn (hIt _) (hIt _) ih).trans (Function.iterate_succ_apply' h (n + 1) q).ge)
        exact ⟨_, tendsto_atTop_ciSup this ⟨t, by rintro _ ⟨n, rfl⟩; exact (hIt n).2⟩⟩
    have hlI : l ∈ Icc s t := isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall hIt)
    have hwithin : Tendsto (fun n => h^[n] q) atTop (𝓝[Icc s t] l) := tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hIt⟩
    have hlf : h l = l := by
      have h3 := (hhc l hlI).tendsto.comp hwithin
      have h4 : Tendsto (fun n => h^[n + 1] q) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique h3 (h4.congr fun n => Function.iterate_succ_apply' _ _ _)
    have hne' : ∀ n, h^[n] q ≠ l := fun n => by
      induction n with
      | zero => exact fun h3 => hqne (by rw [show q = l from h3]; exact hlf)
      | succ n ih => rw [Function.iterate_succ_apply']; exact fun h3 => ih (hhi (hIt n) hlI (h3.trans hlf.symm))
    have hψl : ψ (γ l) = γ l := by rw [← hγh l hlI, hlf]
    obtain ⟨η, hη, h5⟩ := repel_near hd hψl (hrep _ ⟨l, hlI, rfl⟩ hψl)
    have h6 : Tendsto (fun n => γ (h^[n] q)) atTop (𝓝 (γ l)) := (hc l hlI).tendsto.comp hwithin
    obtain ⟨n₀, h7⟩ := Metric.tendsto_atTop.1 h6 η hη
    have hpos : 0 < dist (γ (h^[n₀] q)) (γ l) := dist_pos.2 fun h8 => hne' n₀ (hγ (hIt _) hlI h8)
    have h8 : ∀ k, dist (γ (h^[n₀] q)) (γ l) ≤ dist (γ (h^[n₀ + k] q)) (γ l) := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine ih.trans ?_
        rw [← add_assoc, Function.iterate_succ_apply', hγh _ (hIt _)]
        exact (h5 _ (h7 _ (by omega)) fun h9 => hne' _ (hγ (hIt _) hlI h9)).le
    obtain ⟨n₁, h9⟩ := Metric.tendsto_atTop.1 h6 _ hpos
    exact absurd (h9 (n₀ + n₁) (by omega)) (not_lt.2 (h8 n₁))
  -- but the fixed points are isolated
  obtain ⟨η, hη, h5⟩ := repel_near hd h1 (hrep y ⟨s, left_mem_Icc.2 hst, e1⟩ h1)
  obtain ⟨δ, hδ, h6⟩ := Metric.continuousOn_iff.1 hc s (left_mem_Icc.2 hst) η hη
  have hq : min t (s + δ / 2) ∈ Icc s t := ⟨(lt_min hst' (by linarith)).le, min_le_left _ _⟩
  have hq' : s < min t (s + δ / 2) := lt_min hst' (by linarith)
  have h7 := h6 _ hq (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right t (s + δ / 2)])
  rw [e1] at h7
  have h8 := h5 _ h7 fun h8 => hq'.ne' (hγ hq (left_mem_Icc.2 hst) (h8.trans e1.symm))
  rw [← hγh _ hq, hfix _ hq] at h8
  exact lt_irrefl _ h8


end
end GeneralMultibrot.PrimitiveRepellingArc
