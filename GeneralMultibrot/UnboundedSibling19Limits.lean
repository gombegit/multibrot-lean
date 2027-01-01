/- Degree-d adaptation of Kurik Sibling19 Part C, Apache-2.0,
pinned source 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedSibling19Model
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Full dp Par Wk)
open GeneralMultibrot.UnboundedNearRoot
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks HasGreen sJ Entry)
open GeneralMultibrot.Visits (rad uu ee)
open GeneralMultibrot.ActualSiblingFam (k_le_n)
open GeneralMultibrot.ElementarySchottkyConsequences
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

/-- "Consider records `p → ∞`, real numbers `J → ∞`, integers `d` and real numbers `s` with `1 ≤ d ≤ q`, `s ≥ -4` and `d/J → σ`,
`U = o(d)`, `s = o(d)`": the family is indexed by `ι`, and `M` bounds `s`. -/
structure Lim {ι : Type*} (F : Filter ι) {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (X : ι → Full C Λ) (hX : ∀ ν, (X ν).sat ∈ 𝓒)
    (W : ∀ ν, Sb (X ν) (D _ (hX ν))) (J : ι → ℝ) (d : ι → ℕ) (M : ι → ℝ) (σ : ℝ) : Prop where
  σ_pos : 0 < σ
  k_top : Tendsto (fun ν => (X ν).k) F atTop
  J_top : Tendsto J F atTop
  dU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) F atTop
  dJ : Tendsto (fun ν => (d ν : ℝ) / J ν) F (𝓝 σ)
  Md : Tendsto (fun ν => M ν / d ν) F (𝓝 0)
  dq : ∀ ν, d ν ≤ (W ν).q

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒}
    {W : ∀ ν, Sb (X ν) (D _ (hX ν))} {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

lemma ev_real {P : Cyc C Λ → ℝ → Prop} (h : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ Z : Cyc C Λ, N ≤ Z.k → ∀ J, J₀ ≤ J → P Z J) :
    ∀ᶠ ν in F, P (X ν).Y.toCyc (J ν) := by
  obtain ⟨N, J₀, -, h⟩ := h
  filter_upwards [H.k_top.eventually_ge_atTop N, H.J_top.eventually_ge_atTop J₀] with ν h1 h2 using h _ h1 _ h2

lemma JU : Tendsto (fun ν => J ν / (X ν).U) F atTop := by
  have h1 := H.dU.atTop_mul_const (inv_pos.2 (show 0 < σ + 1 by linarith [H.σ_pos]))
  refine tendsto_atTop_mono' F ?_ h1
  filter_upwards [H.dJ.eventually_lt_const (show σ < σ + 1 by linarith), H.J_top.eventually_gt_atTop 0] with ν h2 h3
  have hU : 0 < (X ν).U := by linarith [(X ν).one_le]
  rw [div_lt_iff₀ h3] at h2
  have hσ : 0 < σ + 1 := by linarith [H.σ_pos]
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hU]
  nlinarith

lemma ev_sat {P : ∀ X ∈ 𝓒, ℝ → Prop} (h : ∃ (N : ℕ) (K : ℝ), ∀ X, ∀ hX : X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → P X hX J) :
    ∀ᶠ ν in F, P _ (hX ν) (J ν) := by
  obtain ⟨N, K, h⟩ := h
  filter_upwards [H.k_top.eventually_ge_atTop N, H.JU.eventually_ge_atTop K] with ν h1 h2
  exact h _ (hX ν) h1 _ ((le_div_iff₀ (show 0 < (X ν).U by linarith [(X ν).one_le])).1 h2)

lemma ev_small : ∀ᶠ ν in F, 1 / rad Λ < J ν ∧ (sJ (J ν)).re < Λ := by
  refine (H.J_top.eventually_gt_atTop _).and (H.ev_real (P := fun _ J => (sJ J).re < Λ) ?_)
  obtain ⟨N, J₀, h1, h⟩ := Cyc.real_cutoff (Cyc.lim_s (C := C) Λ)
  exact ⟨N, J₀, h1, fun Z hk J hJ => h Z hk J hJ 0⟩

lemma d_top : Tendsto (fun ν => (d ν : ℝ)) F atTop :=
  tendsto_atTop_mono (fun ν => div_le_self (Nat.cast_nonneg _) (X ν).one_le) H.dU

lemma n_top : Tendsto (fun ν => ((X ν).n : ℝ)) F atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun ν => k_le_n (X ν).Y.toCyc) H.k_top)

/-- **no point of level close to `λ`** -/
lemma no_level [F.NeBot] (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) {lam δ : ℝ}
    (hδ : 0 < δ) (h1 : 10 * δ < lam) (h2 : 10 * δ < σ - lam) : ∀ᶠ ν in F, ∀ s : ℝ, -4 ≤ s → ∀ ω : ℂ, ω.im ∈ Icc (lam - δ) (lam + δ) →
      (W ν).y (d ν) s (Real.exp (-1 / J ν)) ≠ (X ν).Y.par 1 (sJ (J ν)) ω := by
  obtain ⟨N₁, J₁, hJ₁, H1⟩ := Cyc.lemma_17_8 (C := C) (Λ := Λ) hC hS hδ h1
  obtain ⟨J₂, hJ₂, H2⟩ := lemma_19_1 hC hS hSeed hI (lam := lam + 2 * δ) (by linarith)
  obtain ⟨N₃, J₃, hJ₃, H3⟩ := Cyc.good_real (C := C) (Λ := Λ) hC hS (a := lam / 4) (c := lam / 2) (b := 2 * lam) (by linarith) (by linarith)
    (by linarith)
  set J₀ := max (max J₁ J₂) (max J₃ (2 / rad Λ)) with hJ₀
  have hr := Visits.rad_pos (Λ := Λ)
  have k1 : J₁ ≤ J₀ := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : J₂ ≤ J₀ := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : J₃ ≤ J₀ := (le_max_left _ _).trans (le_max_right _ _)
  have k4 : 1 / rad Λ < J₀ := lt_of_lt_of_le (div_lt_div_of_pos_right one_lt_two hr) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨K, N₂, H2⟩ := H2 J₀ k2
  filter_upwards [H.k_top.eventually_ge_atTop (max N₁ (max N₂ N₃)), H.J_top.eventually_ge_atTop J₀,
    H.dJ.eventually_const_lt (show σ - δ < σ by linarith), H.JU.eventually_ge_atTop (K / (4 * δ))] with ν a1 a2 a3 a4 s hs ω hω he
  simp only [max_le_iff] at a1
  have hJ0 : 0 < J ν := by linarith
  have hU0 : 0 < (X ν).U := by linarith [(X ν).one_le]
  rw [lt_div_iff₀ hJ0] at a3
  obtain ⟨L', hL', m, hm, ω', h5, h6⟩ := H1 (X ν).Y.toCyc a1.1 J₀ k1 (J ν) a2 _ ((W ν).movseq (d ν) s) 1 ω hω (by
    simp only [mul_zero, pow_zero, one_mul]; exact he)
  have h7 : 4 * δ * J ν ≤ (d ν : ℝ) - m := by nlinarith
  have hmd : m ≤ d ν := by
    have : (m : ℝ) ≤ d ν := by nlinarith
    exact_mod_cast this
  have h8 := H2 (X ν) (hX ν) (W ν) a1.2.1 L' ⟨hL'.1, hL'.2.le⟩ (d ν - m) (by
    rw [Nat.cast_sub hmd]
    rw [div_le_div_iff₀ (by positivity) hU0] at a4
    linarith) ((Nat.sub_le _ _).trans (H.dq ν)) s hs
  rw [(W ν).y_shift (k4.trans_le hL'.1) hmd (H.dq ν)] at h5
  rw [h5] at h8
  have G := H3 (X ν).Y.toCyc a1.2.2 L' (k3.trans hL'.1)
  exact Set.disjoint_left.1 (G.lower 1 (lam := lam + 2 * δ) (lam' := ω'.im) ⟨by linarith, by linarith⟩ (by linarith [h6.2])
    (by linarith [h6.1])) ⟨ω', rfl, rfl⟩ h8

/-- **upper bound** (the depth test) -/
lemma upper [F.NeBot] (hC : 0 < C) (hS : Schottky) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ν in F, ∀ s : ℝ, s ≤ M ν →
      (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + δ) := by
  have hσ := H.σ_pos
  have hMJ : Tendsto (fun ν => ((d ν : ℝ) + M ν) / J ν) F (𝓝 σ) := by
    have h1 := H.dJ.mul (H.Md.const_add 1)
    rw [add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [H.d_top.eventually_gt_atTop 0] with ν h2
    field_simp
  filter_upwards [H.ev_real (Cyc.lemma_17_2_d (C := C) (Λ := Λ) hC hS (lam := σ + δ) (ε := δ / 2) (by linarith) (by positivity)),
    H.ev_small, hMJ.eventually_lt_const (show σ < σ + δ / 2 by linarith)] with ν a1 a2 a3 s hs hin
  obtain ⟨hJ0, -, -, -⟩ := Sb.small a2.1
  have h1 := (X ν).R.c_le _ a2.2 (Cyc.one_add_exp_sJ hJ0).2
  have h2 := a1 h1 1 _ hin _ ((W ν).y_green a2.1 a2.2 (d ν) s)
  rw [Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega))] at h2
  rw [div_lt_iff₀ hJ0] at a3
  have hn : (1 : ℝ) ≤ (X ν).n := by exact_mod_cast (X ν).Y.n_pos
  have h3 : ((X ν).n : ℝ) * (d ν + s) < (X ν).n * ((σ + δ - δ / 2) * J ν) := by
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    calc (d ν : ℝ) + s ≤ d ν + M ν := by linarith
      _ < (σ + δ / 2) * J ν := a3
      _ = _ := by ring
  change -(((X ν).n : ℝ) * (d ν + s) - 1) ≤ -((X ν).n * ((σ + δ - δ / 2) * J ν)) at h2
  linarith

end Lim

end GeneralMultibrot.ActualSibling19
