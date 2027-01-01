/- General-degree adaptation of Kurik Sibling19 §§I–K, Apache-2.0; pinned source 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedSibling19Analytic
public import GeneralMultibrot.UnboundedSiblingNearPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Full dp Par Wk dp_re Pw rhs sg)
open GeneralMultibrot.UnboundedNearRoot
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks HasGreen sJ Entry)
open GeneralMultibrot.Visits (rad br uu ee nx)
open GeneralMultibrot.ActualSiblingFam (k_le_n)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open GeneralMultibrot.SibP (Rec Fam Lg Tq pos l1 ls)
open GeneralMultibrot.SatelliteChains (UU ll JJ)

namespace Sb
variable {X : Full C Λ} {D : Disks X.sat} (W : Sb X D)

lemma toRec_comp : W.toRec.comp = Visits.comp ⟨X.Y, 0, X.Y.n_pos⟩ := rfl

lemma toRec_u (j : ℕ) (v : ℂ) : W.toRec.comp.u j v = uu X.Y j 0 v := by rw [toRec_comp, Visits.comp_u]
lemma toRec_e (j : ℕ) (v : ℂ) : W.toRec.comp.e j v = ee X.Y j 0 v := by rw [toRec_comp, Visits.comp_e]; rfl
lemma toRec_y (v : ℂ) (d : ℕ) (s : ℝ) : W.toRec.y v d s = X.B v (W.yz d s) := rfl

end Sb
/-- a map close to the identity on a disk takes values close to the center (Rouché) -/
lemma solve {φ : ℂ → ℂ} (hd : Differentiable ℂ φ) {z₀ t : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 10 * δ ≤ r) (hδ1 : δ < 1)
    (h : ∀ x, ‖x - z₀‖ ≤ r → ‖φ x - x‖ ≤ δ) (h' : ‖deriv φ z₀ - 1‖ ≤ δ) (ht : ‖t - z₀‖ ≤ δ) : ∃ x, ‖x - z₀‖ ≤ r ∧ φ x = t := by
  have h0 := h z₀ (by simpa using hr.le)
  have hne : deriv φ z₀ ≠ 0 := by
    intro h1; rw [h1, zero_sub, norm_neg, norm_one] at h'; linarith
  have h1 := DiffContOnCl.ball_subset_image_closedBall (f := φ) (z₀ := z₀) (r := r) (ε := r - 2 * δ) hd.diffContOnCl hr (fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have a1 := h z hz.le
    have a2 : z - z₀ = (φ z - φ z₀) - (φ z - z) + (φ z₀ - z₀) := by ring
    have a3 := norm_add_le ((φ z - φ z₀) - (φ z - z)) (φ z₀ - z₀)
    have a4 := norm_sub_le (φ z - φ z₀) (φ z - z)
    rw [← a2, hz] at a3; linarith) (((hd z₀).hasDerivAt.eventually_ne hne).frequently.filter_mono nhdsWithin_le_nhds)
  obtain ⟨x, hx, hx'⟩ := h1 (show t ∈ ball (φ z₀) ((r - 2 * δ) / 2) by
    rw [mem_ball_iff_norm]
    have := norm_sub_le (t - z₀) (φ z₀ - z₀)
    rw [sub_sub_sub_cancel_right] at this
    have hδ0 := (norm_nonneg _).trans h0
    rcases hδ0.eq_or_lt with h2 | h2 <;> linarith)
  exact ⟨x, mem_closedBall_iff_norm.1 hx, hx'⟩

set_option maxHeartbeats 800000 in
/-- **The first half of the proof of [Jas26b, Lemma 19.4]**: `ζ_j(s)` is defined and lies at `-1/2 + o(1)` in the chart at `j`, for `U = o(j)`,
`s = o(j)`, `jv → 0`; from Lemma 19.3, Proposition 16.5(b) with Rouché's theorem, (19.6), (16.2) and Proposition 16.5(c). -/
theorem pos_ze {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky) 
    (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (K κ : ℝ), 1 ≤ K ∧ 0 < κ ∧ ∀ (X : Full C Λ) (hX : X.sat ∈ 𝓒) (W : Sb X (D _ hX)), N ≤ X.k → ∀ j : ℕ, K * X.U ≤ j → j < W.q →
      ∀ s : ℝ, -4 ≤ s → s ≤ κ * j → ∀ v : ℂ, ‖((j + 1 : ℕ) : ℂ) * v‖ ≤ κ → X.G v 0 < (Deg.d : ℝ) ^ (-(X.n * ((j : ℝ) + s))) ∧
        ‖pos W.toRec.comp j v (W.toRec.ze v j s) + 1 / 2‖ ≤ δ := by
  have hpi := Real.pi_gt_three
  have hd2:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0le:1≤(Deg.d:ℝ):=by linarith
  -- the errors
  set e := min 1 δ / 10 with he
  have hm : 0 < min 1 δ := lt_min one_pos hδ
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 10 := by simp only [he]; linarith [min_le_left 1 δ]
  have he2 : 10 * e ≤ δ := by simp only [he]; linarith [min_le_right 1 δ]
  obtain ⟨N₁, K₁, κ₁, hK₁, hκ₁, H1⟩ := lemma_19_3 hC hS hSeed hI hE (r := 1 / 2) (δ := e / 20) (by norm_num) (by positivity)
  obtain ⟨N₂, J₂, H2⟩ := Visits.prop_16_5_b (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS (ε := 1) one_pos (by linarith) 1 (δ := e / 10) (by positivity)
  obtain ⟨N₃, J₃, hJ₃, H3⟩ := Visits.prop_16_5_a (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS (ε := 1) one_pos (by linarith) 1 one_pos
  obtain ⟨N₄, J₄, C₄, H4⟩ := Visits.prop_16_5_c (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS (ε := 1) one_pos (by linarith)
  obtain ⟨Cg, hCg, hg⟩ := SibP.g_bdd (M := 1) (by linarith) 1
  set κ := min (1 / 2) (min κ₁ (e / 10)) with hκ
  have hκ0 : 0 < κ := by positivity
  have k1 : κ ≤ 1 / 2 := min_le_left _ _
  have k2 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ ≤ e / 10 := (min_le_right _ _).trans (min_le_right _ _)
  set K := K₁ + J₂ + J₃ + J₄ + (Cg + 1) / e + 4 * |C₄| / e + 1 with hK
  have p1 : 0 ≤ (Cg + 1) / e := by positivity
  have p2 : 0 ≤ 4 * |C₄| / e := by positivity
  have p3 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ J₃ := Nat.cast_nonneg _
  have p5 : (0 : ℝ) ≤ J₄ := Nat.cast_nonneg _
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), K, κ, by simp only [hK]; linarith, hκ0, fun X hX W hk j hj hjq s hs hs' v hv => ?_⟩
  simp only [max_le_iff] at hk
  have hU1 := X.one_le
  have hKj : K ≤ j := by
    have : K * 1 ≤ K * X.U := mul_le_mul_of_nonneg_left hU1 (by simp only [hK]; linarith)
    linarith
  have hj0 : (0 : ℝ) < j := by simp only [hK] at hKj; linarith
  have hjJ : ∀ J : ℕ, (J : ℝ) ≤ K → J ≤ j := fun J h => by exact_mod_cast h.trans hKj
  have j2 : J₂ ≤ j := hjJ _ (by simp only [hK]; linarith)
  have j3 : J₃ ≤ j := hjJ _ (by simp only [hK]; linarith)
  have j4 : J₄ ≤ j := hjJ _ (by simp only [hK]; linarith)
  have hd1 : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
  have hn2 : 2 ≤ X.n := X.Y.two_le.trans (k_le_n X.Y.toCyc)
  -- Lemma 19.3
  obtain ⟨hvr, hG, he1n, h193⟩ := H1 X hX W hk.1 (j + 1) (by
    rw [hd1]
    have : K₁ * X.U ≤ K * X.U := mul_le_mul_of_nonneg_right (by simp only [hK]; linarith) (by linarith)
    linarith) hjq s hs (by
      rw [hd1]
      have : κ * j ≤ κ₁ * j := mul_le_mul_of_nonneg_right k2 hj0.le
      nlinarith) v (hv.trans k1)
  have T := X.bot v hvr
  set t := (X.B v (W.yz (j + 1) s) - uu X.Y (j + 1) 1 v) / ee X.Y (j + 1) 1 v with ht
  have ht1 : ‖t - (-(1 / 2))‖ ≤ e / 10 := by
    have h1 : ‖((j + 1 : ℕ) : ℂ) * v / (2 * π * I)‖ ≤ e / 20 := by
      rw [norm_div, Passage.norm_tpi, div_le_iff₀ (by positivity)]
      nlinarith
    have e1 : t - (-(1 / 2)) = (t - (-(1 / 2) + ((j + 1 : ℕ) : ℂ) * v / (2 * π * I))) + ((j + 1 : ℕ) : ℂ) * v / (2 * π * I) := by ring
    rw [e1]; exact (norm_add_le _ _).trans (by linarith)
  have hv1 : ‖((j + 1 : ℕ) : ℂ) * v‖ ≤ 2 * π - 1 := by linarith
  -- the phases `0` and `1`
  obtain ⟨x, hx, hx'⟩ := solve (φ := Visits.pc X.Y (j + 1) 0 1 v) (Visits.pc_entire _ _ _ _ _) (z₀ := -(1 / 2)) (t := t) (r := e) (δ := e / 10) he0
    (by linarith) (by linarith) (fun x hx => (H2 X.Y hk.2.1 (j + 1) (by omega) v hv1 0 1 one_pos (by change 1 < X.n; omega) x (by
      have := norm_add_le (x - -(1 / 2)) (-(1 / 2))
      rw [sub_add_cancel] at this
      have h2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
      linarith)).1)
    ((H2 X.Y hk.2.1 (j + 1) (by omega) v hv1 0 1 one_pos (by change 1 < X.n; omega) _ (by norm_num)).2) ht1
  have hxn : ‖x‖ ≤ 1 := by
    have := norm_add_le (x - -(1 / 2)) (-(1 / 2))
    rw [sub_add_cancel] at this
    have h2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  set P := uu X.Y (j + 1) 0 v + ee X.Y (j + 1) 0 v * x with hP
  have hfP : f (X.Y.ψ (exp v)) P = X.B v (W.yz (j + 1) s) := by
    rw [ht, Visits.pc, div_left_inj₀ he1n, sub_left_inj] at hx'
    simpa using hx'
  -- (19.6)
  have hze : W.toRec.ze v j s = (f (X.Y.ψ (exp v)))^[X.n] P := by
    have h1 := Rec.ze_eq_y (R := W.toRec) T X.Y.n_pos hjq hG
    rw [h1, W.toRec_y, ← hfP]
    show (f (X.Y.ψ (exp v)))^[X.n - 1] (f (X.Y.ψ (exp v)) P) = _
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  -- (16.2)
  obtain ⟨-, he0n, h165⟩ := H3 X.Y hk.2.2.1 (j + 1) (by omega) v hv1 0 X.Y.n_pos
  have h1 : ‖Visits.rc X.Y (j + 1) 0 v x - x‖ ≤ e := by
    have a1 := (h165 x hxn).1
    have a2 := hg (((j + 1 : ℕ) : ℂ) * v) x (by linarith) hxn
    have a3 : ‖((j + 1 : ℕ) : ℂ) * (Visits.rc X.Y (j + 1) 0 v x - x)‖ ≤ Cg + 1 := by
      have := norm_add_le (((j + 1 : ℕ) : ℂ) * (Visits.rc X.Y (j + 1) 0 v x - x) - Passage.g (((j + 1 : ℕ) : ℂ) * v) x)
        (Passage.g (((j + 1 : ℕ) : ℂ) * v) x)
      rw [sub_add_cancel] at this; linarith
    rw [norm_mul, norm_natCast, hd1] at a3
    have a4 : (Cg + 1) / e ≤ j := by simp only [hK] at hKj; linarith
    rw [div_le_iff₀ he0] at a4
    by_contra! h
    have : (j + 1 : ℝ) * e < (j + 1) * ‖Visits.rc X.Y (j + 1) 0 v x - x‖ := mul_lt_mul_of_pos_left h (by linarith)
    nlinarith
  have hpos1 : (W.toRec.ze v j s - uu X.Y (j + 1) 0 v) / ee X.Y (j + 1) 0 v = Visits.rc X.Y (j + 1) 0 v x := by rw [hze]; rfl
  -- Proposition 16.5(c)
  have hvj : ‖(j : ℂ) * v‖ ≤ 2 * π - 1 := by
    refine le_trans ?_ hv1
    rw [norm_mul, norm_mul, norm_natCast, norm_natCast, hd1]; gcongr; linarith
  obtain ⟨c1, c2⟩ := H4 X.Y hk.2.2.2 j j4 v hvj 0 X.Y.n_pos
  obtain ⟨-, hejn, -⟩ := H3 X.Y hk.2.2.1 j j3 v hvj 0 X.Y.n_pos
  have hC4 : C₄ / j ≤ e / 4 := by
    have a4 : 4 * |C₄| / e ≤ j := by simp only [hK] at hKj; linarith
    rw [div_le_iff₀ he0] at a4
    rw [div_le_iff₀ hj0]; linarith [le_abs_self C₄]
  have hfin : pos W.toRec.comp j v (W.toRec.ze v j s) + 1 / 2 = (Visits.rc X.Y (j + 1) 0 v x - x) + (x - -(1 / 2))
      + Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1) + (uu X.Y (j + 1) 0 v - uu X.Y j 0 v) / ee X.Y j 0 v := by
    rw [pos, W.toRec_u, W.toRec_e, ← hpos1]; field_simp; ring
  refine ⟨hG.trans_le (Real.rpow_le_rpow_of_exponent_le hd0le ?_), ?_⟩
  · have : (2 : ℝ) ≤ X.n := by exact_mod_cast hn2
    rw [hd1]; nlinarith
  rw [hfin]
  have hrc : ‖Visits.rc X.Y (j + 1) 0 v x‖ ≤ 2 := by
    have := norm_add_le (Visits.rc X.Y (j + 1) 0 v x - x) x
    rw [sub_add_cancel] at this; linarith
  have h5 : ‖Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1)‖ ≤ 2 * (e / 4) := by
    rw [norm_mul]; exact mul_le_mul hrc (c2.trans hC4) (norm_nonneg _) (by norm_num)
  calc _ ≤ ‖Visits.rc X.Y (j + 1) 0 v x - x‖ + ‖x - -(1 / 2)‖ + ‖Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1)‖
        + ‖(uu X.Y (j + 1) 0 v - uu X.Y j 0 v) / ee X.Y j 0 v‖ := norm_add₄_le
    _ ≤ e + e + 2 * (e / 4) + e / 4 := by linarith [c1.trans hC4]
    _ ≤ δ := by linarith

theorem h193 {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky) 
    (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ι : Type*} {L : Filter ι} {X : ι → Full C Λ}
    (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i))) (hL : Lg (fun i => (W i).toRec) L) :
    ∀ δ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (W i).toRec.q v τ → ‖τ‖ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ j : ℕ, l1 (W i).toRec.q ≤ j → j ≤ ll (W i).toRec.q → ∀ s ∈ Icc (-4 : ℝ) (ls (W i).toRec.q),
        (W i).toRec.G v 0 < (Deg.d : ℝ) ^ (-((W i).toRec.n * ((j : ℝ) + s))) ∧
        ‖pos (W i).toRec.comp j v ((W i).toRec.ze v j s) + 1 / 2‖ ≤ δ := by
  intro δ hδ
  have hpi := Real.pi_gt_three
  have F := ActualSiblingFam.actual_fam hC hE hX (fun i => (W i).toData)
  obtain ⟨N, K, κ, hK, hκ, H⟩ := pos_ze hC hS hSeed hI hE hδ
  have hU3 := (hL.U_small (3 / 50) (by norm_num)).eventually_lt_const (show (0 : ℝ) < 1 / K by positivity)
  filter_upwards [(hL.k_top F).eventually_ge_atTop N, hU3, hL.rpow_small (show (1 / 25 : ℝ) < 3 / 50 by norm_num) hκ,
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show (0 : ℝ) < κ / (8 * π) by positivity), hL.rpow_small (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < κ / (8 * π) by positivity), hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0, (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 1,
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 v τ hT hτ j hj hj' s hs
  set q := (W i).toRec.q with hq
  rw [Real.rpow_one] at a4 a5 a6 a9
  rw [Real.rpow_zero] at a5
  have hq0 : (0 : ℝ) < q := by exact_mod_cast a7
  have hjl : (q : ℝ) ^ (3 / 50 : ℝ) ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hju : (j : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := (show (j : ℝ) ≤ ll q by exact_mod_cast hj').trans (SibP.ll_le q)
  have hj0 : 0 < (q : ℝ) ^ (3 / 50 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hvq := (hT.bound (by linarith) a7).2.2.1
  refine H (X i) (hX i) (W i) a1 j ?_ ?_ s hs.1 ?_ v ?_
  · rw [(W i).Ueq]
    change UU (W i).p / _ < _ at a2
    rw [div_lt_div_iff₀ hj0 (by positivity), one_mul] at a2
    linarith
  · have : (j : ℝ) < q := by linarith
    exact_mod_cast this
  · refine hs.2.trans ((SibP.ls_le q).trans (a3.trans ?_)); gcongr
  · rw [norm_mul, Complex.norm_natCast]
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ κ / (4 * π) * q := by
      push_cast
      have : κ / (4 * π) * q = κ / (8 * π) * q + κ / (8 * π) * q := by field_simp; ring
      linarith
    calc ((j + 1 : ℕ) : ℝ) * ‖v‖ ≤ κ / (4 * π) * q * ‖v‖ := by gcongr
      _ = κ / (4 * π) * (q * ‖v‖) := by ring
      _ ≤ κ / (4 * π) * (4 * π) := by gcongr
      _ = κ := by field_simp

/-- **[Jas26b, Lemma 19.4]** for the records of actual components, without the hypothesis `h193` -/
theorem lemma_19_4 {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky) 
    (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ι : Type*} {L : Filter ι} {X : ι → Full C Λ}
    (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i))) (hL : Lg (fun i => (W i).toRec) L) :
    ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (W i).toRec.q v τ → ‖τ‖ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (W i).toRec.q), (W i).toRec.G v 0 < (Deg.d : ℝ) ^ (-((W i).toRec.n * ((ll (W i).toRec.q : ℝ) + s))) ∧
        pos (W i).toRec.comp (ll (W i).toRec.q) v ((W i).toRec.ze v (ll (W i).toRec.q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(W i).toRec.comp.b (ll (W i).toRec.q) v ((W i).toRec.ze v (ll (W i).toRec.q) s)‖ ≤ κ * l1 (W i).toRec.q :=
  SibP.lemma_19_4 (ActualSiblingFam.actual_fam hC hE hX (fun i => (W i).toData)) hL (h193 hC hS hSeed hI hE hX W hL)


end GeneralMultibrot.ActualSibling19
