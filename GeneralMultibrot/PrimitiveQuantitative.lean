/-
Copyright 2026. SPDX-License-Identifier: Apache-2.0.
Generic finite combinatorics adapted from Kaarel Kurik,
mandelbrot-mlc, lean/MLC/Amplification.lean, Walks.lean, and CtA.lean (commit 1927e00ddc59).
The retained-width inequalities below are degree-parametrized.
No geometric interface assumption is asserted as a proved theorem.
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace GeneralMultibrot.PrimitiveQuantitative

noncomputable section

/-- Flag depth sufficient for the degree-dependent retained-mass loss. -/
def flagDepth (d : ℕ) : ℕ := Nat.clog 2 (100*d)

/-- Horizon, in periods, for the marked-primitive width argument. -/
def horizon (d : ℕ) : ℕ := 3 + flagDepth d

theorem flagDepth_enough (d : ℕ) : 100*d ≤ 2 ^ flagDepth d := by
  rw [flagDepth]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

theorem critical_visits_eq (p j L : ℕ) (hp : 0 < p) :
    #{t ∈ Finset.range (L * p) | p ∣ j + t} = L := by
  have key : ∀ m, #{t ∈ Finset.range (m * p) | p ∣ j + t} = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hper : Function.Periodic (fun t => p ∣ j + t) p := fun t => by
        simp [← add_assoc]
      have h1 : #{t ∈ Finset.Ico (m * p) (m * p + p) | p ∣ j + t} = 1 := by
        rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ hper]
        have h2 := Nat.filter_Ico_card_eq_of_periodic j p (fun t => p ∣ t) (fun t => by simp)
        have h3 := Nat.filter_Ico_card_eq_of_periodic 0 p (fun t => p ∣ j + t) hper
        have h4 : #{t ∈ Finset.Ico j (j + p) | p ∣ t} = #{t ∈ Finset.Ico 0 (0 + p) | p ∣ j + t} := by
          refine Finset.card_bij' (fun t _ => t - j) (fun t _ => j + t) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
            exact ⟨by omega, by rw [Nat.add_sub_cancel' ht.1.1]; exact ht.2⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
            exact ⟨by omega, ht.2⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht
            omega
          · intro t _; omega
        rw [← h3, ← h4, h2, Nat.count_eq_card_filter_range]
        rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1, fun h => by subst h; simp [hp]⟩
      rw [Finset.range_eq_Ico, add_mul, one_mul,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m * p)) (Nat.le_add_right _ p),
        Finset.filter_union, Finset.card_union_of_disjoint, h1, ← Finset.range_eq_Ico, ih]
      exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  exact key L

/-- Lemma 2.1 in abstract form: the components of `(f^n)⁻¹(K)` in `U_n`, the maps `f_n` between them, and the
primary components, the copies of `K_0, …, K_{p-1}`. `NEW` (Lemma 2.1, elementary). -/
structure Tower (p : ℕ) where
  /-- components of level `n` -/
  C : ℕ → Type
  /-- the map induced by `f_n` -/
  f : ∀ n, C (n + 1) → C n
  /-- the primary component `ι_n⁻¹(K_j)` -/
  prim : ∀ n, ZMod p → C n
  /-- distinct `K_j` have distinct copies (Lemma 2.1) -/
  prim_inj : ∀ n, Function.Injective (prim n)
  /-- `f_n` maps the copy of `K_j` to that of `K_{j+1}` (Lemma 2.1) -/
  f_prim : ∀ n j, f n (prim (n + 1) j) = prim n (j + 1)

namespace Tower
variable {p : ℕ} (T : Tower p)

/-- Degree of `f^n` on a component of level `n`: a factor d at each passage through the copy of `K_0`, which
contains the critical point, and 1 elsewhere. -/
def deg (d : ℕ) : ∀ n, T.C n → ℕ
  | 0, _ => 1
  | n + 1, Y => (if Y = T.prim (n + 1) 0 then d else 1) * deg d n (T.f n Y)

lemma deg_prim (d n : ℕ) (j : ZMod p) :
    T.deg d n (T.prim n j) = d ^ #{t ∈ Finset.range n | (j + (t : ℕ) : ZMod p) = 0} := by
  induction n generalizing j with
  | zero => simp [deg]
  | succ n ih =>
    rw [deg, T.f_prim, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [(T.prim_inj (n + 1)).eq_iff, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    have : ∀ t : ℕ, (j + 1 + (t : ZMod p) = 0) = (j + ((t : ZMod p) + 1) = 0) := fun t => by
      congr 1; ring
    simp only [this]
    by_cases hj : j = 0 <;> simp [hj, pow_succ, mul_comm]

lemma card_zero_le (hp : 0 < p) {n L : ℕ} (hn : n ≤ L * p) (j : ZMod p) :
    #{t ∈ Finset.range n | (j + (t : ℕ) : ZMod p) = 0} ≤ L := by
  have : NeZero p := ⟨hp.ne'⟩
  refine le_trans (Finset.card_le_card fun t ht => ?_) (critical_visits_eq p j.val L hp).le
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  refine ⟨by omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact ht.2

lemma card_zero_eq (hp : 0 < p) (L : ℕ) (j : ZMod p) :
    #{t ∈ Finset.range (L * p) | (j + (t : ℕ) : ZMod p) = 0} = L := by
  have : NeZero p := ⟨hp.ne'⟩
  refine Eq.trans (congrArg Finset.card ?_) (critical_visits_eq p j.val L hp)
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]

/-- **Lemma 3.3**, all components: the degree of `g = f^{Lp}` is a power of d at most `d ^ L`. -/
theorem exists_deg_eq (d L : ℕ) (hp : 0 < p) : ∀ n ≤ L * p, ∀ Y : T.C n, ∃ k ≤ L, T.deg d n Y = d ^ k := by
  intro n
  induction n with
  | zero => intro _ Y; exact ⟨0, Nat.zero_le L, rfl⟩
  | succ n ih =>
    intro hn Y
    by_cases hY : Y = T.prim (n + 1) 0
    · exact ⟨_, card_zero_le hp hn 0, hY ▸ T.deg_prim d (n + 1) 0⟩
    · obtain ⟨k, hk, h⟩ := ih (by omega) (T.f n Y)
      exact ⟨k, hk, by rw [deg, ite_eq_right hY, one_mul, h]⟩

/-- **Lemma 3.3**, primary components: degree exactly `d ^ L`. -/
theorem deg_primary (d L : ℕ) (hp : 0 < p) (j : ZMod p) : T.deg d (L * p) (T.prim (L * p) j) = d ^ L := by
  rw [deg_prim, card_zero_eq hp L]

/-- The critical values `f^{k+1}(c_k)`, `k < Lp`, of `g` lying in `K_i`: exactly L. -/
theorem card_critical_values (hp : 0 < p) (L : ℕ) (i : ZMod p) :
    #{k ∈ Finset.range (L * p) | ((k : ℕ) + 1 : ZMod p) = i} = L := by
  refine Eq.trans (congrArg Finset.card ?_) (card_zero_eq hp L (1 - i))
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← sub_eq_zero]; constructor <;> intro h <;> rw [← h] <;> ring

theorem deg_le {d L n : ℕ} (hd : 1 ≤ d) (hp : 0 < p) (hn : n ≤ L*p) (Y : T.C n) :
    T.deg d n Y ≤ d ^ L := by
  obtain ⟨k, hk, heq⟩ := T.exists_deg_eq d L hp n hn Y
  rw [heq]
  exact Nat.pow_le_pow_right hd hk

end Tower

/-- **Lemma 3.6**, group theory: a permutation group with at most `n` generators and all orbits of at most
`d` elements has order at most `(d!) ^ ((d!) ^ n)`, whatever the number of points. (The paper has `n = 8`.) -/
theorem card_closure_le {X : Type*} [Finite X] {d n : ℕ} (S : Set (Equiv.Perm X)) (hS : S.Finite)
    (hn : S.ncard ≤ n)
    (horb : ∀ x : X, (MulAction.orbit (Subgroup.closure S) x).ncard ≤ d) :
    Nat.card (Subgroup.closure S) ≤ (d.factorial) ^ ((d.factorial) ^ n) := by
  set H := Subgroup.closure S
  have hd1 : 1 ≤ d.factorial := Nat.succ_le_of_lt d.factorial_pos
  -- number the sheets of each orbit
  have hemb : ∀ x : X, Nonempty (MulAction.orbit H x ↪ Fin d) := by
    intro x
    have := Fintype.ofFinite (MulAction.orbit H x)
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact horb x
  let ψ := fun x => (hemb x).some
  let e : ∀ x, MulAction.orbit H x ≃ {k : Fin d // k ∈ Set.range (ψ x)} := fun x =>
    Equiv.ofInjective (ψ x) (ψ x).injective
  let φ : X → (H →* Equiv.Perm (Fin d)) := fun x =>
    (Equiv.Perm.extendDomainHom (e x)).comp (MulAction.toPermHom H (MulAction.orbit H x))
  have hφ : ∀ x (h : H), φ x h = 1 → h • x = x := by
    intro x h hh
    have h1 : MulAction.toPermHom H (MulAction.orbit H x) h = 1 :=
      Equiv.Perm.extendDomainHom_injective (e x) (by rw [map_one]; exact hh)
    have := congrArg (fun q : Equiv.Perm (MulAction.orbit H x) => (q ⟨x, MulAction.mem_orbit_self x⟩ : X)) h1
    simpa using this
  -- the homomorphisms are determined on generators
  have : Finite S := hS
  have := Fintype.ofFinite S
  let ev : Set.range φ → (S → Equiv.Perm (Fin d)) := fun F s => F.1 ⟨s.1, Subgroup.subset_closure s.2⟩
  have hev : Function.Injective ev := by
    rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨x, hx⟩ := x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | one => exact (map_one F).trans (map_one F').symm
    | mul x y hx hy h1 h2 =>
      have := congrArg₂ (· * ·) h1 h2
      simp only [← map_mul] at this
      exact this
    | inv x hx h1 =>
      have := congrArg (·⁻¹) h1
      simp only [← map_inv] at this
      exact this
  have : Finite (Set.range φ) := Finite.of_injective ev hev
  have := Fintype.ofFinite (Set.range φ)
  have hc1 : Nat.card (Set.range φ) ≤ d.factorial ^ n := by
    refine (Nat.card_le_card_of_injective ev hev).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right hd1 hn
  let Ψ : H → (Set.range φ → Equiv.Perm (Fin d)) := fun h F => F.1 h
  have hΨ : Function.Injective Ψ := by
    intro h h' hh
    have : ∀ x, (h⁻¹ * h') • x = x := fun x => hφ x _ (by
      have := congrFun hh ⟨φ x, x, rfl⟩
      simp only [Ψ] at this
      rw [map_mul, map_inv, this, inv_mul_cancel])
    have h1 : h⁻¹ * h' = 1 := by
      exact Subtype.ext (Equiv.ext fun x => this x)
    exact (inv_mul_eq_one.1 h1)
  refine (Nat.card_le_card_of_injective Ψ hΨ).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right hd1 hc1

/-- Cutoffs `a₀ = 1 ≥ a₁ ≥ … > 0` with `7 d Mₛ aₛ ≤ η/m`, where `Mₛ = ∑_{k<s} (2d/aₛ₋₁)^k`. -/
theorem exists_cutoffs {η d m : ℝ} (hη : 0 < η) (hd : 0 < d) (hm : 0 < m) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ s, 0 < a s) ∧ Antitone a ∧
      ∀ s, 7 * d * (∑ k ∈ Finset.range (s + 1), (2 * d / a s) ^ k) * a (s + 1) ≤ η / m := by
  let M : ℕ → ℝ → ℝ := fun s x => ∑ k ∈ Finset.range (s + 1), (2 * d / x) ^ k
  let a : ℕ → ℝ := fun n => Nat.rec 1 (fun s x => min x (η / m / (7 * d * M s x))) n
  have hM : ∀ s x, 0 < x → 0 < M s x := fun s x hx =>
    Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  have hsucc : ∀ s, a (s + 1) = min (a s) (η / m / (7 * d * M s (a s))) := fun _ => rfl
  have hpos : ∀ s, 0 < a s := by
    intro s
    induction s with
    | zero => exact one_pos
    | succ s ih =>
      rw [hsucc]; have := hM s _ ih; exact lt_min ih (by positivity)
  refine ⟨a, rfl, hpos, antitone_nat_of_succ_le fun s => by rw [hsucc]; exact min_le_left _ _,
    fun s => ?_⟩
  have h := hM s _ (hpos s)
  have h7 : 0 < 7 * d * M s (a s) := by positivity
  calc 7 * d * M s (a s) * a (s + 1) ≤ 7 * d * M s (a s) * (η / m / (7 * d * M s (a s))) := by
        gcongr; rw [hsucc]; exact min_le_right _ _
    _ = η / m := by field_simp


/-- Uniform bound on number of sheets of a local Galois island. -/
def islandDegreeBound (d : ℕ) : ℕ :=
  ((d ^ horizon d).factorial) ^ (((d ^ horizon d).factorial) ^ horizon d)

theorem island_group_bound {X : Type*} [Finite X] (d : ℕ)
    (S : Set (Equiv.Perm X)) (hS : S.Finite)
    (hn : S.ncard ≤ horizon d)
    (horb : ∀ x : X, (MulAction.orbit (Subgroup.closure S) x).ncard ≤ d ^ horizon d) :
    Nat.card (Subgroup.closure S) ≤ islandDegreeBound d :=
  card_closure_le S hS hn horb

/-- Fraction of mass permitted in each of the four discard stages. -/
def eta (d : ℕ) : ℝ := 1 / (100 * (d : ℝ))

/-- Positive surplus left after subtracting all four discard stages and flag bound. -/
def margin (d : ℕ) : ℝ := 7837 / (21000 * (d : ℝ))

lemma eta_pos {d : ℕ} (hd : 0 < d) : 0 < eta d := by
  unfold eta
  positivity

lemma margin_pos {d : ℕ} (hd : 0 < d) : 0 < margin d := by
  unfold margin
  positivity

theorem retention_margin {d ℓ : ℕ} {κ : ℝ}
    (hd : 0 < d) (hκ : 1 ≤ κ) (hκ' : κ ≤ 21 / 20)
    (hℓ : 100*d ≤ 2 ^ ℓ) :
    margin d ≤ 1 / (2*(d:ℝ)*κ) - 4*eta d - 6*κ/(2:ℝ)^ℓ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hk : 0 < κ := by linarith
  have hℓ' : 100*(d:ℝ) ≤ (2:ℝ)^ℓ := by exact_mod_cast hℓ
  have hpow : 0 < (2:ℝ)^ℓ := by positivity
  have hfirst : 1 / (2*(d:ℝ)*(21/20)) ≤ 1 / (2*(d:ℝ)*κ) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hlast : 6*κ/(2:ℝ)^ℓ ≤ (63:ℝ)/(1000*(d:ℝ)) := by
    calc
      6*κ/(2:ℝ)^ℓ ≤ 6*(21/20)/(2:ℝ)^ℓ := by gcongr
      _ ≤ 6*(21/20)/(100*(d:ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hℓ'
      _ = (63:ℝ)/(1000*(d:ℝ)) := by field_simp; ring
  calc
    margin d = 1 / (2*(d:ℝ)*(21/20)) - 4*eta d - 63/(1000*(d:ℝ)) := by
      unfold margin eta
      field_simp; ring
    _ ≤ _ := by linarith

/-- The abstract upper and lower retained-walk mass inequalities force a positive
aggregate error; the inequalities themselves are external geometric interfaces. -/
theorem error_ge_of_retained_mass {d ℓ : ℕ} {κ P w m E : ℝ}
    (hd : 0 < d) (hκ : 1 ≤ κ) (hκ' : κ ≤ 21 / 20)
    (hℓ : 100*d ≤ 2 ^ ℓ) (hPw : 0 ≤ P*w)
    (hlower : P*w*(1/(2*(d:ℝ)*κ)-4*eta d) - E ≤ m)
    (hupper : m ≤ P*w*(6*κ/(2:ℝ)^ℓ)) :
    margin d * (P*w) ≤ E := by
  have h := mul_le_mul_of_nonneg_right (retention_margin hd hκ hκ' hℓ) hPw
  nlinarith

/-- Coefficient for the uniform linear lower bound W_out ≥ c P w − P once
geometry supplies E ≤ K(P+W_out), with K>0. -/
def widthConstant (d : ℕ) (K : ℝ) : ℝ := margin d / K

theorem widthConstant_pos {d : ℕ} {K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    0 < widthConstant d K := by
  exact div_pos (margin_pos hd) hK

theorem width_lower_from_interfaces {d : ℕ} {κ P w m E W K : ℝ}
    (hd : 0 < d) (hκ : 1 ≤ κ) (hκ' : κ ≤ 21 / 20)
    (hPw : 0 ≤ P*w) (hK : 0 < K)
    (hlower : P*w*(1/(2*(d:ℝ)*κ)-4*eta d) - E ≤ m)
    (hupper : m ≤ P*w*(6*κ/(2:ℝ)^(flagDepth d)))
    (hE : E ≤ K*(P+W)) :
    widthConstant d K * (P*w) - P ≤ W := by
  have h := error_ge_of_retained_mass hd hκ hκ' (flagDepth_enough d) hPw hlower hupper
  have h' : margin d * (P*w) ≤ K*(P+W) := h.trans hE
  unfold widthConstant
  have h'' : margin d * (P*w) / K ≤ P+W :=
    (div_le_iff₀ hK).2 (by linarith)
  have heq : margin d * (P*w) / K = margin d / K * (P*w) := by ring
  rw [heq] at h''
  linarith

/-- The length-area coefficient for walks meeting at least m other disks. -/
theorem wanderer_coefficient {d : ℕ} {κ D m : ℝ} (hd : 0 < d)
    (hκ : κ ≤ 21/20) (hD : 0 ≤ D) (hm : 0 < m)
    (hm' : 5*D/eta d ≤ m) :
    4*κ*D/m ≤ eta d := by
  have hη := eta_pos hd
  have h := (div_le_iff₀ hη).1 hm'
  apply (div_le_iff₀ hm).2
  nlinarith

/-- The long-walk discard bound: choose a fixed cutoff whose square absorbs 2κ C. -/
theorem long_walk_coefficient {d : ℕ} {κ C R : ℝ} (hd : 0 < d)
    (hκ : κ ≤ 21/20) (hC : 0 ≤ C) (hR : 0 < R)
    (hR' : 3*C/eta d ≤ R^2) :
    2*κ*C/R^2 ≤ eta d := by
  have hη := eta_pos hd
  have h := (div_le_iff₀ hη).1 hR'
  apply (div_le_iff₀ (by positivity : 0 < R^2)).2
  nlinarith

/-- Small-mass walk discard, given a cardinality bound and per-walk threshold. -/
theorem small_walk_mass {d : ℕ} {α : Type*} (s : Finset α)
    (hd : 0 < d) {C P w : ℝ} (hC : 0 < C) (hw : 0 ≤ w)
    (hcard : (s.card:ℝ) ≤ C*P) (μ : α → ℝ)
    (hμ : ∀ x ∈ s, μ x ≤ eta d / C * w) :
    ∑ x ∈ s, μ x ≤ eta d * (P*w) := by
  calc
    ∑ x ∈ s, μ x ≤ ∑ _x ∈ s, eta d / C * w := Finset.sum_le_sum hμ
    _ = (s.card:ℝ) * (eta d / C * w) := by simp
    _ ≤ C*P*(eta d/C*w) := by
      exact mul_le_mul_of_nonneg_right hcard (by have := eta_pos hd; positivity)
    _ = eta d * (P*w) := by field_simp

/-- Squaring a pointwise diameter-radius estimate. -/
theorem square_diameter_le {C a r : ℝ} (_hC : 0 ≤ C) (ha : 0 ≤ a) (_hr : 0 ≤ r)
    (h : a ≤ 2*C*r) : a^2 ≤ 4*C^2*r^2 := by
  calc
    a^2 ≤ (2*C*r)^2 := by gcongr
    _ = _ := by ring

/-- Finite packing with a supplied squared-radius area bound. This is not yet
the geometric disk-packing inequality for actual parameter copies. -/
theorem finite_square_packing {α : Type*} (s : Finset α) (C : ℝ) (a r : α → ℝ)
    (hC : 0 ≤ C) (ha : ∀ n ∈ s, 0 ≤ a n) (hr : ∀ n ∈ s, 0 ≤ r n)
    (hdiam : ∀ n ∈ s, a n ≤ 2*C*r n) (hArea : ∑ n ∈ s, r n ^ 2 ≤ 64) :
    ∑ n ∈ s, a n^2 ≤ 256*C^2 := by
  calc
    ∑ n ∈ s, a n^2 ≤ ∑ n ∈ s, 4*C^2*r n^2 :=
      Finset.sum_le_sum fun n hn => square_diameter_le hC (ha n hn) (hr n hn) (hdiam n hn)
    _ = 4*C^2*∑ n ∈ s, r n^2 := by rw [Finset.mul_sum]
    _ ≤ 4*C^2*64 := by gcongr
    _ = _ := by ring

/-- Uniform finite packing implies squared-diameter summability. -/
theorem square_diameter_summable (C : ℝ) (a r : ℕ → ℝ)
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hr : ∀ n, 0 ≤ r n)
    (hdiam : ∀ n, a n ≤ 2*C*r n)
    (hArea : ∀ s : Finset ℕ, ∑ n ∈ s, r n ^ 2 ≤ 64) :
    Summable (fun n => a n^2) := by
  apply summable_of_sum_range_le (c := 256*C^2) (fun n => by positivity)
  intro n
  exact finite_square_packing _ C a r hC (fun j _ => ha j) (fun j _ => hr j)
    (fun j _ => hdiam j) (hArea _)


/-- Uniform version, accounting for a large-width threshold w0. The threshold w0
and error constant K must depend only on fixed degree in a geometrical use. -/
theorem uniform_width_lower {d : ℕ} {κ P w W K w0 : ℝ}
    (hd : 0 < d) (hκ : 1 ≤ κ) (hκ' : κ ≤ 21/20)
    (hP : 0 ≤ P) (hw : 0 ≤ w) (hW : 0 ≤ W) (hK : 0 < K) (hw0 : 0 < w0)
    (hGeom : w0 ≤ w → ∃ m E : ℝ,
       P*w*(1/(2*(d:ℝ)*κ)-4*eta d) - E ≤ m ∧
       m ≤ P*w*(6*κ/(2:ℝ)^(flagDepth d)) ∧ E ≤ K*(P+W)) :
    min (1/w0) (widthConstant d K) * (P*w) - P ≤ W := by
  by_cases h : w0 ≤ w
  · obtain ⟨m,E,hlo,hup,herr⟩ := hGeom h
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (mul_nonneg hP hw)) _).trans
      (width_lower_from_interfaces hd hκ hκ' (mul_nonneg hP hw) hK hlo hup herr)
  · have hle : (1/w0)*(P*w) ≤ P := by
      have ht : (1/w0)*w ≤ 1 := by
        have hdw : w / w0 ≤ (1:ℝ) := (div_le_iff₀ hw0).2 (by linarith [lt_of_not_ge h])
        simpa [mul_comm, div_eq_mul_inv] using hdw
      calc
        (1/w0)*(P*w) = P*((1/w0)*w) := by ring
        _ ≤ P*1 := mul_le_mul_of_nonneg_left ht hP
        _ = P := by ring
    have hm := mul_le_mul_of_nonneg_right (min_le_left (1/w0) (widthConstant d K))
      (mul_nonneg hP hw)
    linarith

/-- Bound the total squared diameters, not merely establish summability. -/
theorem square_diameter_tsum_le (C : ℝ) (a r : ℕ → ℝ)
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hr : ∀ n, 0 ≤ r n)
    (hdiam : ∀ n, a n ≤ 2*C*r n)
    (hArea : ∀ s : Finset ℕ, ∑ n ∈ s, r n ^ 2 ≤ 64) :
    ∑' n, a n^2 ≤ 256*C^2 := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro n
  exact finite_square_packing _ C a r hC (fun j _ => ha j) (fun j _ => hr j)
    (fun j _ => hdiam j) (hArea _)

/-- A tail recurrence and a uniform comparison imply geometric squared decay.
This theorem does not assert the hypotheses for the actual primitive parameter copies. -/
theorem square_tail_decay {a S : ℕ → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (_hS : ∀ n, 0 ≤ S n) (_ha : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, S (n+1) = S n - a n^2)
    (hcomp : ∀ n, S n ≤ K*a n^2) (hfirst : ∀ n, a n^2 ≤ S n) :
    ∀ j l, a (j+l)^2 ≤ K*(1-1/K)^l*a j^2 := by
  have hKpos : 0 < K := by linarith
  let q := 1-1/K
  have hq : 0 ≤ q := by
    dsimp [q]
    have : (1:ℝ)/K ≤ 1 := (div_le_iff₀ hKpos).2 (by simpa)
    linarith
  have hstep : ∀ n, S (n+1) ≤ q*S n := by
    intro n
    have h := (div_le_iff₀ hKpos).2 (by simpa [mul_comm] using hcomp n)
    rw [hrec]
    calc
      S n - a n ^ 2 ≤ S n - S n/K := by linarith
      _ = q*S n := by dsimp [q]; ring
  have hiter (j l : ℕ) : S (j+l) ≤ q^l*S j := by
    induction l with
    | zero => simp
    | succ l ih =>
      calc
        S (j+(l+1)) ≤ q*S (j+l) := hstep (j+l)
        _ ≤ q*(q^l*S j) := mul_le_mul_of_nonneg_left ih hq
        _ = q^(l+1)*S j := by rw [pow_succ]; ring
  intro j l
  calc
    a (j+l)^2 ≤ S (j+l) := hfirst _
    _ ≤ q^l*S j := hiter j l
    _ ≤ q^l*(K*a j^2) := mul_le_mul_of_nonneg_left (hcomp j) (pow_nonneg hq _)
    _ = K*(1-1/K)^l*a j^2 := by dsimp [q]; ring

/-- Specialization of squared decay to the primitive-copy packing constant. -/
theorem primitive_nested_square_decay {a S : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hS : ∀ n, 0 ≤ S n) (ha : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, S (n+1) = S n - a n^2)
    (hcomp : ∀ n, S n ≤ 64*C^2*a n^2) (hfirst : ∀ n, a n^2 ≤ S n) :
    ∀ j l, a (j+l)^2 ≤ 64*C^2*(1-1/(64*C^2))^l*a j^2 :=
  square_tail_decay (by nlinarith) hS ha hrec hcomp hfirst


section PlanarPacking
open MeasureTheory ENNReal

lemma disk_area (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (Metric.ball z r) = r^2 * Real.pi := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]

lemma closed_disk_area (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (Metric.closedBall z r) = r^2 * Real.pi := by
  simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]

/-- Actual finite planar packing: pairwise-disjoint radius-r/4 disks in
a disk of radius R supply the area inequality needed above. -/
theorem finite_planar_radius_packing {α : Type*} (s : Finset α)
    (c : α → ℂ) (r : α → ℝ) (z : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hdisj : (↑s : Set α).PairwiseDisjoint (fun i => Metric.ball (c i) (r i/4)))
    (hsub : ∀ i ∈ s, Metric.ball (c i) (r i/4) ⊆ Metric.closedBall z R) :
    ∑ i ∈ s, r i^2 ≤ 16*R^2 := by
  let B := fun i => Metric.ball (c i) (r i/4)
  have hUnion : (⋃ i ∈ s, B i) ⊆ Metric.closedBall z R := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact hsub i hi hxi
  have hm : (volume : Measure ℂ).real (⋃ i ∈ s, B i) ≤
      (volume : Measure ℂ).real (Metric.closedBall z R) :=
    measureReal_mono hUnion (by rw [Complex.volume_closedBall]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
  rw [measureReal_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)
      (fun _ _ => by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top), closed_disk_area _ hR] at hm
  have hsum : ∑ i ∈ s, (volume : Measure ℂ).real (B i) =
      (∑ i ∈ s, r i^2)*(Real.pi/16) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show B i = Metric.ball (c i) (r i/4) by rfl,
      disk_area _ (div_nonneg (hr i hi) (by norm_num))]
    ring
  rw [hsum] at hm
  have hpi := Real.pi_pos
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.pi/16))
  nlinarith

/-- Numerically explicit squared-diameter packing in a closed disk,
with no supplied area hypothesis. Inner and outer inclusions remain hypotheses. -/
theorem finite_planar_copy_packing {α : Type*} (s : Finset α)
    (N : α → Set ℂ) (c : α → ℂ) (r : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hdisj : (↑s : Set α).PairwiseDisjoint (fun i => Metric.ball (c i) (r i/4)))
    (hinner : ∀ i ∈ s, Metric.ball (c i) (r i/4) ⊆ N i)
    (houter : ∀ i ∈ s, N i ⊆ Metric.closedBall (c i) (C*r i))
    (hglobal : ∀ i ∈ s, N i ⊆ Metric.closedBall z R) :
    ∑ i ∈ s, (Metric.diam (N i))^2 ≤ 64*C^2*R^2 := by
  have hpack := finite_planar_radius_packing s c r z hR hr hdisj
    (fun i hi => (hinner i hi).trans (hglobal i hi))
  have hdiam : ∀ i ∈ s, Metric.diam (N i) ≤ 2*C*r i := by
    intro i hi
    apply Metric.diam_le_of_forall_dist_le (by have := hr i hi; positivity)
    intro x hx y hy
    have hx' := Metric.mem_closedBall.mp (houter i hi hx)
    have hy' := Metric.mem_closedBall.mp (houter i hi hy)
    calc
      dist x y ≤ dist x (c i) + dist (c i) y := dist_triangle _ _ _
      _ ≤ C*r i + C*r i := by rw [dist_comm (c i) y]; linarith
      _ = 2*C*r i := by ring
  calc
    ∑ i ∈ s, (Metric.diam (N i))^2 ≤ ∑ i ∈ s, 4*C^2*r i^2 :=
      Finset.sum_le_sum fun i hi => square_diameter_le hC Metric.diam_nonneg (hr i hi) (hdiam i hi)
    _ = 4*C^2*∑ i ∈ s, r i^2 := by rw [Finset.mul_sum]
    _ ≤ 4*C^2*(16*R^2) := by gcongr
    _ = _ := by ring

/-- The absolute bound for a family of sets in the degree-independent containing
disk of radius 2. No assertion is made here that M_d or a primitive copy
satisfies the two inclusions: that is the main dynamical theorem. -/
theorem planar_copy_square_sum (N : ℕ → Set ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i/4))
      (Metric.ball (c j) (r j/4))))
    (hinner : ∀ i, Metric.ball (c i) (r i/4) ⊆ N i)
    (houter : ∀ i, N i ⊆ Metric.closedBall (c i) (C*r i))
    (hglobal : ∀ i, N i ⊆ Metric.closedBall 0 2) :
    Summable (fun i => (Metric.diam (N i))^2) ∧
      ∑' i, (Metric.diam (N i))^2 ≤ 256*C^2 := by
  have hbound : ∀ s : Finset ℕ, ∑ i ∈ s, (Metric.diam (N i))^2 ≤ 256*C^2 := by
    intro s
    have h := finite_planar_copy_packing s N c r C hC 0 (R := 2) (by norm_num)
      (fun i _ => hr i)
      (fun i _ j _ hij => hdisj hij)
      (fun i _ => hinner i) (fun i _ => houter i) (fun i _ => hglobal i)
    nlinarith
  exact ⟨summable_of_sum_range_le (fun _ => by positivity) (fun n => hbound _),
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun n => hbound _)⟩


/-- Tail-area bound for nested copies. The proof uses actual disk packing in
a radius-diameter disk about the j-th center, not a scalar surrogate. -/
theorem planar_copy_tail_bound (N : ℕ → Set ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i/4))
      (Metric.ball (c j) (r j/4))))
    (hinner : ∀ i, Metric.ball (c i) (r i/4) ⊆ N i)
    (houter : ∀ i, N i ⊆ Metric.closedBall (c i) (C*r i))
    (hcenter : ∀ i, c i ∈ N i)
    (hnest : Antitone N) (j : ℕ) :
    ∑' i, (Metric.diam (N (i+j)))^2 ≤ 64*C^2*(Metric.diam (N j))^2 := by
  let a := fun i => Metric.diam (N i)
  have hbounded : Bornology.IsBounded (N j) := Metric.isBounded_closedBall.subset (houter j)
  have hsmall : ∀ i : ℕ, N (i+j) ⊆ Metric.closedBall (c j) (a j) := by
    intro i x hx
    have hx' : x ∈ N j := hnest (by omega : j ≤ i+j) hx
    exact Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbounded hx' (hcenter j))
  have hfin : ∀ s : Finset ℕ, ∑ i ∈ s, (a (i+j))^2 ≤ 64*C^2*(a j)^2 := by
    intro s
    exact finite_planar_copy_packing s (fun i => N (i+j)) (fun i => c (i+j))
      (fun i => r (i+j)) C hC (c j) (R := a j) Metric.diam_nonneg (fun i _ => hr (i+j))
      (fun i _ k _ hik => hdisj (by omega : i+j ≠ k+j))
      (fun i _ => hinner (i+j)) (fun i _ => houter (i+j)) (fun i _ => hsmall i)
  exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun _ => hfin _)

/-- Geometric decay for nested copies satisfying the actual set inclusions.
The only missing primitive-dynamics input is uniform inner and outer inclusion. -/
theorem planar_nested_copy_decay (N : ℕ → Set ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ)
    (C : ℝ) (hC : 1 ≤ C) (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i/4))
      (Metric.ball (c j) (r j/4))))
    (hinner : ∀ i, Metric.ball (c i) (r i/4) ⊆ N i)
    (houter : ∀ i, N i ⊆ Metric.closedBall (c i) (C*r i))
    (hglobal : ∀ i, N i ⊆ Metric.closedBall 0 2)
    (hcenter : ∀ i, c i ∈ N i) (hnest : Antitone N) :
    ∀ j l, Metric.diam (N (j+l)) ≤
      8*C*(Real.sqrt (1-1/(64*C^2)))^l*Metric.diam (N j) := by
  let a := fun i => Metric.diam (N i)
  let S := fun j => ∑' i, (a (i+j))^2
  have hsum : Summable (fun i => (a i)^2) :=
    (planar_copy_square_sum N c r C (by linarith) hr hdisj hinner houter hglobal).1
  have hsumAt (j : ℕ) : Summable (fun i => (a (i+j))^2) := (summable_nat_add_iff j).2 hsum
  have hrec (j : ℕ) : S (j+1) = S j - a j^2 := by
    have h := (hsumAt j).tsum_eq_zero_add
    have he : (∑' i, a (i+1+j)^2) = S (j+1) := by
      unfold S
      congr 1
      funext i
      exact congrArg (fun k => a k ^ 2) (by omega : i+1+j = i+(j+1))
    rw [he, zero_add] at h
    linarith
  have ht (j : ℕ) : S j ≤ 64*C^2*a j^2 :=
    planar_copy_tail_bound N c r C (by linarith) hr hdisj hinner houter hcenter hnest j
  have hfirst (j : ℕ) : a j^2 ≤ S j := by
    simpa [S] using (hsumAt j).le_tsum 0 (fun i _ => by positivity)
  have hS (j : ℕ) : 0 ≤ S j := tsum_nonneg (fun _ => by positivity)
  have ha (j : ℕ) : 0 ≤ a j := Metric.diam_nonneg
  have hsq := primitive_nested_square_decay hC hS ha hrec ht hfirst
  have hKpos : 0 < 64*C^2 := by positivity
  have hq : 0 ≤ 1-1/(64*C^2) := by
    have h : 1/(64*C^2) ≤ (1:ℝ) := (div_le_iff₀ hKpos).2 (by nlinarith)
    linarith
  intro j l
  have h := hsq j l
  have heq : (8*C*(Real.sqrt (1-1/(64*C^2)))^l*a j)^2 =
      64*C^2*(1-1/(64*C^2))^l*a j^2 := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm l 2, pow_mul, Real.sq_sqrt hq]
    ring
  have hnon : 0 ≤ 8*C*(Real.sqrt (1-1/(64*C^2)))^l*a j := by positivity
  rw [← heq] at h
  change a (j+l) ≤ 8*C*(Real.sqrt (1-1/(64*C^2)))^l*a j
  nlinarith [ha (j+l)]

end PlanarPacking

/-! ## Stabilization of the invariant horizontal support. -/
section Pruning
variable {α : Type*} (R : Set α → Set α) (S : Set α)

/-- `S₀ = S`, `Sₖ₊₁ = Sₖ ∩ R(Sₖ)`. -/
def prune : ℕ → Set α
  | 0 => S
  | k + 1 => prune k ∩ R (prune k)

lemma prune_anti : Antitone (prune R S) := antitone_nat_of_succ_le fun _ => inter_subset_left

theorem subset_prune (hR : Monotone R) {X : ℕ → Set α} {N : ℕ} (hS : ∀ t, X t ⊆ S)
    (hX : ∀ t < N, X t ⊆ R (X (t + 1))) : ∀ k t, t + k ≤ N → X t ⊆ prune R S k
  | 0, t, _ => hS t
  | k + 1, t, h => subset_inter (subset_prune hR hS hX k t (by omega))
      ((hX t (by omega)).trans (hR (subset_prune hR hS hX k (t + 1) (by omega))))

theorem prune_stable (hfin : S.Finite) :
    ∃ k ≤ S.ncard, prune R S (k + 1) = prune R S k ∧ prune R S k ⊆ R (prune R S k) := by
  by_contra hcon
  push Not at hcon
  have hne : ∀ k ≤ S.ncard, prune R S (k + 1) ≠ prune R S k := fun k hk he =>
    hcon k hk he (by
      have h : prune R S (k + 1) ⊆ R (prune R S k) := Set.inter_subset_right
      rwa [he] at h)
  have hf : ∀ k, (prune R S k).Finite := fun k => hfin.subset (prune_anti R S (Nat.zero_le k))
  have hc : ∀ k ≤ S.ncard + 1, (prune R S k).ncard + k ≤ S.ncard := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (prune R S (k + 1)).ncard < (prune R S k).ncard := Set.ncard_lt_ncard
        ((prune_anti R S (Nat.le_succ k)).ssubset_of_ne (hne k (by omega))) (hf k)
      omega
  have := hc _ le_rfl
  omega
end Pruning


/-! ## Finite arc accounting (geometry supplies the input fields). -/

def nb (a : ℝ) : ℕ := ⌊2/a⌋₊

/-- The base surface `U \ K`: the oriented horizontal arcs of the support `S` with their canonical weights
(before smoothing), and the local widths. -/
structure Arcs (p : ℕ) [NeZero p] (κ w Wout Cerr : ℝ) where
  /-- oriented horizontal arcs of positive weight -/
  Arc : Type
  /-- finitely many arcs -/
  [fin : Fintype Arc]
  /-- reversal of the orientation -/
  rev : Arc → Arc
  /-- initial end -/
  asrc : Arc → ZMod p
  /-- final end -/
  atgt : Arc → ZMod p
  /-- canonical weight in `U \ K` -/
  X : Arc → ℝ
  /-- canonical weight of the vertical arcs at `K_i` -/
  V : ZMod p → ℝ
  /-- local width `w_i` of `K_i` -/
  lw : ZMod p → ℝ
  /-- bookkeeping -/
  rev_rev : ∀ α, rev (rev α) = α
  /-- bookkeeping -/
  asrc_rev : ∀ α, asrc (rev α) = atgt α
  /-- weights do not depend on the orientation -/
  X_rev : ∀ α, X (rev α) = X α
  /-- weights are not negative -/
  X_nonneg : ∀ α, 0 ≤ X α
  /-- weights are not negative -/
  V_nonneg : ∀ i, 0 ≤ V i
  /-- an arc diagram has at most `3 |χ| ≤ 3p` arcs. `ACCEPTED` [Kah06, 2.2] -/
  card_arc : Fintype.card Arc ≤ 6 * p
  /-- `w` is the common scale of the local widths -/
  w_pos : 0 < w
  /-- the dilatation, assumed at most `1.05` in Theorem 3.1 -/
  κ_ge : 1 ≤ κ
  /-- assumption of Theorem 3.1 -/
  κ_le : κ ≤ 1.05
  /-- `X|K_i ≤ w_i`, an arc with both ends at `K_i` counted twice. PREPRINT of other authors, not refereed [KL26, Thm 3.9], 2.3(d) -/
  inc_le : ∀ i, ∑ α with asrc α = i, X α + V i ≤ lw i
  /-- Lemma 2.2. `NEW` (McMullen's comparison argument) -/
  lw_le : ∀ i, lw i ≤ κ * w
  /-- `∑ (w_i - X|K_i) = O(p)` with an absolute constant. PREPRINT of other authors, not refereed [KL26, Thm 3.9; KKL26, Thm A.3]; both are
  preprints -/
  err : ∑ i, (lw i - (∑ α with asrc α = i, X α + V i)) ≤ Cerr * p
  /-- `‖X^v‖ ≤ W_out = 1/mod(A)`, first claim of Lemma 2.4. `NEW` (length-area, textbook) -/
  vert : ∑ i, V i ≤ Wout

attribute [instance] Arcs.fin

namespace Arcs
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (S : Arcs p κ w Wout Cerr)

/-- `‖X^h‖`: every arc has two orientations. -/
def horiz : ℝ := (∑ α, S.X α) / 2

lemma sum_inc : ∑ i, ∑ α with S.asrc α = i, S.X α = ∑ α, S.X α :=
  Finset.sum_fiberwise _ _ _

/-- **Lemma 2.4**, upper bound. -/
theorem horiz_le : S.horiz ≤ p * κ * w / 2 := by
  have h1 : ∑ i, (∑ α with S.asrc α = i, S.X α + S.V i) ≤ ∑ _i : ZMod p, κ * w :=
    Finset.sum_le_sum fun i _ => (S.inc_le i).trans (S.lw_le i)
  rw [Finset.sum_add_distrib, S.sum_inc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ i, S.V i := Finset.sum_nonneg fun i _ => S.V_nonneg i
  rw [horiz]; linarith

/-- At most `2/a` oriented arcs of weight at least `a w` start at each end. -/
lemma card_big_src {a : ℝ} (ha : 0 < a) (i : ZMod p) :
    (Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card ≤ nb a := by
  refine Nat.le_floor ?_
  rw [le_div_iff₀ ha]
  have h1 : ((Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card : ℝ) * (a * w) ≤
      ∑ α with S.asrc α = i, S.X α := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ S.X _ fun α hα => (Finset.mem_filter.1 hα).2.2).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => ?_) fun α _ _ => S.X_nonneg α
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
  have h2 := S.inc_le i
  have h3 := S.lw_le i
  have h4 := S.V_nonneg i
  have h5 : ((Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card : ℝ) * a * w ≤ 2 * w := by
    nlinarith [S.κ_le, S.w_pos]
  exact le_of_mul_le_mul_right h5 S.w_pos

lemma card_big_tgt {a : ℝ} (ha : 0 < a) (i : ZMod p) :
    (Finset.univ.filter fun α => S.atgt α = i ∧ a * w ≤ S.X α).card ≤ nb a := by
  refine le_trans (Finset.card_le_card_of_injOn S.rev (fun α hα => ?_) fun α _ β _ h => ?_)
    (S.card_big_src ha i)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα ⊢
    rw [S.asrc_rev, S.X_rev]; exact hα
  · rw [← S.rev_rev α, h, S.rev_rev]

/-- The sum over the ends of the quantity (3.1) of Lemma 3.2 for the arcs of weight at least `t`. -/
lemma sum_omega_le {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (S.lw i - ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
      2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card + 2) ≤
      (Cerr + 14) * p + Wout + 6 * p * t := by
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hc : (Fintype.card S.Arc : ℝ) ≤ 6 * p := by exact_mod_cast S.card_arc
  have h1 := S.err
  have h2 := S.vert
  have e1 : ∀ i, ∑ α with S.asrc α = i, S.X α = ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
      ∑ α with S.asrc α = i ∧ ¬ t ≤ S.X α, S.X α := fun i => by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun α => S.asrc α = i)
      (fun α => t ≤ S.X α), Finset.filter_filter, Finset.filter_filter]
  have e2 : ∑ i, ∑ α with S.asrc α = i ∧ ¬ t ≤ S.X α, S.X α ≤ 6 * p * t := by
    have : ∀ i, ∑ α with S.asrc α = i ∧ ¬ t ≤ S.X α, S.X α ≤ ∑ α with S.asrc α = i, t := fun i => by
      rw [← Finset.filter_filter]
      refine (Finset.sum_le_sum fun α hα => (not_le.1 (Finset.mem_filter.1 hα).2).le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ht
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_fiberwise Finset.univ S.asrc fun _ => t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc ht
  have e3 : ∑ i, ((Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card : ℝ) ≤ 6 * p := by
    refine le_trans ?_ hc
    have : ∀ i, ((Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card : ℝ) ≤
        ∑ α with S.asrc α = i, (1:ℝ) := fun i => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α) ⊆
          Finset.univ.filter fun α => S.asrc α = i := fun α hα =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
      exact_mod_cast Finset.card_le_card this
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_fiberwise Finset.univ S.asrc fun _ => (1:ℝ)]; simp
  simp only [e1] at h1
  have e4 : ∑ _i : ZMod p, (2:ℝ) = 2 * p := by simp [ZMod.card, mul_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
  rw [e4]; linarith

lemma omega_nonneg (t : ℝ) (i : ZMod p) :
    0 ≤ S.lw i - ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
      2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card + 2 := by
  have h1 : ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α ≤ ∑ α with S.asrc α = i, S.X α :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩) fun α _ _ => S.X_nonneg α
  have h2 := S.inc_le i
  have h3 := S.V_nonneg i
  have : (0:ℝ) ≤ 2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card := by positivity
  linarith

/-- Degree-d lower bound for horizontal mass using the lower peripheral-width
comparison on each phase. The comparison itself is a geometric hypothesis. -/
theorem horiz_ge {d : ℕ} (_hd : 0 < d)
    (hlw : ∀ i, w / ((d:ℝ)*κ) ≤ S.lw i) :
    (p:ℝ)*w/(2*(d:ℝ)*κ) - Cerr*(p:ℝ)/2 - Wout/2 ≤ S.horiz := by
  have h1 := S.err
  have h2 := S.vert
  have h3 : (∑ _i : ZMod p, w/((d:ℝ)*κ)) ≤ ∑ i, S.lw i :=
    Finset.sum_le_sum fun i _ => hlw i
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h3
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, S.sum_inc] at h1
  unfold horiz
  have heq : (p:ℝ)*w/(2*(d:ℝ)*κ) = (p:ℝ)*(w/((d:ℝ)*κ))/2 := by ring
  rw [heq]
  linarith

end Arcs



/-- Once pruning is stationary at one level, it stays stationary at all later
levels, without further assumptions on the map R. -/
theorem prune_eq_after_stable {α : Type*} (R : Set α → Set α) (S : Set α)
    {k : ℕ} (hk : prune R S (k+1) = prune R S k) :
    ∀ l, prune R S (k+l) = prune R S k := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      prune R S (k+(l+1)) = prune R S (k+l) ∩ R (prune R S (k+l)) := rfl
      _ = prune R S k ∩ R (prune R S k) := by rw [ih]
      _ = prune R S k := hk

/-- A finite support has stabilized by its own cardinality. -/
theorem prune_stable_at_bound {α : Type*} (R : Set α → Set α) (S : Set α)
    (hfin : S.Finite) {b : ℕ} (hb : S.ncard ≤ b) :
    prune R S b ⊆ R (prune R S b) := by
  obtain ⟨k,hk,he,hsub⟩ := prune_stable R S hfin
  have hkb : k ≤ b := hk.trans hb
  have h := prune_eq_after_stable R S he (b-k)
  rw [Nat.add_sub_of_le hkb] at h
  rwa [h]

/-- A succession of cutoff rejection bounds contributes η P w plus an explicit
error constant times (C P + W). All input masses remain real and arbitrary. -/
theorem total_cutoff_rejection {d m : ℕ} {κ D P w W C : ℝ}
    (_hd : 0 < d) (hm : 0 < m) (_hκ0 : 0 ≤ κ) (hκ : κ ≤ 21/20)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hw : 0 ≤ w)
    (a M mass : ℕ → ℝ)
    (ha : ∀ s < m, 0 ≤ a s) (hM : ∀ s < m, 0 ≤ M s)
    (hcut : ∀ s < m, 7*D*M s*a s ≤ eta d/(m:ℝ))
    (hrej : ∀ s < m, mass s ≤ κ*D*M s*(C*P + W + 6*P*a s*w)) :
    ∑ s ∈ Finset.range m, mass s ≤
      eta d*(P*w) + κ*D*(∑ s ∈ Finset.range m, M s)*(C*P+W) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hterm : ∀ s < m, mass s ≤ (eta d/(m:ℝ))*(P*w) + κ*D*M s*(C*P+W) := by
    intro s hs
    have hc : 6*κ*D*M s*a s ≤ 7*D*M s*a s := by
      have hDM : 0 ≤ D*M s*a s := by have := hM s hs; have := ha s hs; positivity
      nlinarith [mul_le_mul_of_nonneg_right (show 6*κ ≤ 7 by linarith) hDM]
    have hc' := mul_le_mul_of_nonneg_right (hc.trans (hcut s hs)) (mul_nonneg hP hw)
    nlinarith [hrej s hs]
  calc
    ∑ s ∈ Finset.range m, mass s ≤
        ∑ s ∈ Finset.range m, ((eta d/(m:ℝ))*(P*w) + κ*D*M s*(C*P+W)) :=
      Finset.sum_le_sum fun s hs => hterm s (Finset.mem_range.mp hs)
    _ = eta d*(P*w) + κ*D*(∑ s ∈ Finset.range m, M s)*(C*P+W) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp

/-- Four discards individually bounded by η P w plus O(P+W) produce the
combined retained-mass lower bound. No loss is hidden in the constants. -/
theorem retained_mass_lower {d : ℕ} {P w κ W K0 : ℝ}
    (horiz retained : ℝ) (loss K : Fin 4 → ℝ)
    (hhoriz : P*w/(2*(d:ℝ)*κ) - K0*(P+W) ≤ horiz)
    (hloss : ∀ i, loss i ≤ eta d*(P*w) + K i*(P+W))
    (hm : horiz - ∑ i, loss i ≤ retained) :
    P*w*(1/(2*(d:ℝ)*κ)-4*eta d) -
      (K0+∑ i, K i)*(P+W) ≤ retained := by
  have hsum : (∑ i, loss i) ≤ ∑ i, (eta d*(P*w)+K i*(P+W)) :=
    Finset.sum_le_sum fun i _ => hloss i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at hsum
  push_cast at hsum
  have he : P*w/(2*(d:ℝ)*κ) = P*w*(1/(2*(d:ℝ)*κ)) := by ring
  rw [he] at hhoriz
  nlinarith


section LengthArea
open MeasureTheory ENNReal

/-! ## Length-area -/

lemma sq_lintegral_unit_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in Ioo (0:ℝ) 1, f y) ^ 2 ≤ ∫⁻ y in Ioo (0:ℝ) 1, f y ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0:ℝ) 1))
    Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h
  calc _ ≤ ((∫⁻ y in Ioo (0:ℝ) 1, f y ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Cauchy-Schwarz with squares. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
  calc _ ≤ ((∫⁻ y, f y ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫⁻ y, g y ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ 2 := by
        gcongr; exact h
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Flat coordinates of a family of pairwise disjoint lifted leaves: `pos (ℓ, y)` is the point at height
`y ∈ (0,1)` of the lift of `ℓ`, and `speed` the norm of its velocity, 0 where nothing is lifted. `area_le` is the
change of variables for the inverse branches `ψ` of the `κ`-quasiregular map, with `|∂_y ψ|² ≤ κ J_ψ`, in
integrated form (Appendix A.6). It is all that Lemma 2.3 uses. `ACCEPTED` (textbook). -/
structure Flow {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] (μ : Measure Λ)
    (A : Measure Y) (κ : ℝ≥0∞) where
  /-- position of a leaf at a height -/
  pos : Λ × ℝ → Y
  /-- norm of the velocity -/
  speed : Λ × ℝ → ℝ≥0∞
  /-- measurability -/
  pos_meas : Measurable pos
  /-- measurability -/
  speed_meas : Measurable speed
  /-- `∫ |∂_y ψ|² ≤ κ · area`. `ACCEPTED` (change of variables) -/
  area_le : ∀ S, MeasurableSet S →
    ∫⁻ z in pos ⁻¹' S, speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤ κ * A S

namespace Flow
variable {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] {μ : Measure Λ}
  {A : Measure Y} {κ : ℝ≥0∞} (F : Flow μ A κ)

/-- `ρ`-length of the part of the leaf `ℓ` over the heights `J`. -/
def len (ρ : Y → ℝ≥0∞) (ℓ : Λ) (J : Set ℝ) : ℝ≥0∞ := ∫⁻ y in J, ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)

lemma energy_le {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤
      κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  set P := μ.prod (volume.restrict (Ioo (0:ℝ) 1))
  have h1 : Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2) ≤ κ • A := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply F.pos_meas hS, withDensity_apply _ (F.pos_meas hS)]
    exact F.area_le S hS
  calc _ = ∫⁻ z, ρ (F.pos z) ^ 2 ∂(P.withDensity fun z => F.speed z ^ 2) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (F.speed_meas.pow_const 2)
          (g := fun z => ρ (F.pos z) ^ 2) ((hρ.comp F.pos_meas).pow_const 2)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ y, ρ y ^ 2 ∂(Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2)) := by
        rw [lintegral_map (hρ.pow_const 2) F.pos_meas]
    _ ≤ ∫⁻ y, ρ y ^ 2 ∂(κ • A) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- **Lemma 2.3**: `L² · mass ≤ κ · area`. The set of leaves need not be measurable (outer measure). -/
theorem length_area [SFinite μ] {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) {S : Set Λ} {L : ℝ≥0∞}
    (h : ∀ ℓ ∈ S, L ≤ F.len ρ ℓ (Ioo 0 1)) : L ^ 2 * μ S ≤ κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  have hm : Measurable fun z => ρ (F.pos z) * F.speed z := (hρ.comp F.pos_meas).mul F.speed_meas
  have hm2 : Measurable fun ℓ => ∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2 :=
    (hm.pow_const 2).lintegral_prod_right'
  calc L ^ 2 * μ S
      ≤ L ^ 2 * μ {ℓ | L ^ 2 ≤ ∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2} := by
        gcongr
        intro ℓ hℓ
        exact (pow_le_pow_left' (h ℓ hℓ) 2).trans
          (sq_lintegral_unit_le (hm.comp (measurable_const.prodMk measurable_id)))
    _ ≤ ∫⁻ ℓ, (∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2) ∂μ :=
        mul_meas_ge_le_lintegral hm2 _
    _ = ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) := by
        simp only [← mul_pow]
        exact (lintegral_prod _ (hm.pow_const 2).aemeasurable).symm
    _ ≤ _ := F.energy_le hρ

lemma len_mono_set {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J J' : Set ℝ} (h : J ⊆ J') : F.len ρ ℓ J ≤ F.len ρ ℓ J' :=
  lintegral_mono_set h

lemma len_mono {ρ ρ' : Y → ℝ≥0∞} {ℓ : Λ} {J : Set ℝ} (h : ∀ y, ρ y ≤ ρ' y) : F.len ρ ℓ J ≤ F.len ρ' ℓ J :=
  lintegral_mono fun _ => by dsimp only; gcongr; exact h _

/-- Lengths over disjoint pieces add. -/
lemma sum_len_le {ι : Type*} (s : Finset ι) {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J : ι → Set ℝ} {J' : Set ℝ}
    (hJ : ∀ i ∈ s, MeasurableSet (J i)) (hd : (s : Set ι).PairwiseDisjoint J)
    (hs : ∀ i ∈ s, J i ⊆ J') :
    ∑ i ∈ s, F.len ρ ℓ (J i) ≤ F.len ρ ℓ J' := by
  unfold len
  rw [← lintegral_biUnion_finset hd hJ]
  exact lintegral_mono_set (Set.iUnion₂_subset hs)

end Flow



/-! ## Lemma 3.2, the estimate on the annular cover -/

section EndEstimate
open Filter Topology

lemma ofReal_sub_le_lintegral {x x' v : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hx : ∀ u ∈ Icc s t, HasDerivAt x (x' u) u) (hc : ContinuousOn x' (Icc s t))
    (hv : ∀ u, |x' u| ≤ v u) :
    ENNReal.ofReal |x t - x s| ≤ ∫⁻ u in Ioc s t, ENNReal.ofReal (v u) := by
  have h1 : ∫ u in s..t, x' u = x t - x s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hst])
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst]))
  rw [← h1, intervalIntegral.integral_of_le hst]
  calc _ ≤ ∫⁻ u in Ioc s t, ‖x' u‖ₑ := by
        rw [← Real.norm_eq_abs, ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono fun u => by
        rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hv u)

/-- **Lemma 3.2, length.** In the strip, let `C` be a set of the real line and put the density 1 over the
closed 1-neighbourhood of `C` (`infDist ≤ 1`). A `C¹` path whose height goes from 0 to 1 and whose horizontal
distance to `C` tends to 0 at its end has length at least 1. The paper's paths are rectifiable; `C¹` is assumed
here for simplicity. With `C = J_j` this is also the bound for the width of `Q(I, J_j)`. -/
theorem end_length {C : Set ℝ} {x y x' y' : ℝ → ℝ}
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt x (x' t) t) (hy : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt y (y' t) t)
    (hx' : ContinuousOn x' (Ioo 0 1)) (hy' : ContinuousOn y' (Ioo 0 1))
    (h0 : Tendsto y (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto y (𝓝[<] 1) (𝓝 1))
    (h2 : Tendsto (fun t => Metric.infDist (x t) C) (𝓝[<] 1) (𝓝 0)) :
    1 ≤ ∫⁻ t in Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C ≤ 1},
      ENNReal.ofReal (Real.sqrt (x' t ^ 2 + y' t ^ 2)) := by
  set I := ∫⁻ t in Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C ≤ 1},
      ENNReal.ofReal (Real.sqrt (x' t ^ 2 + y' t ^ 2)) with hI
  have hvx : ∀ u, |x' u| ≤ Real.sqrt (x' u ^ 2 + y' u ^ 2) := fun u =>
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (y' u)])
  have hvy : ∀ u, |y' u| ≤ Real.sqrt (x' u ^ 2 + y' u ^ 2) := fun u =>
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (x' u)])
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ENNReal.ofReal (1 - 2 * ε) ≤ I := by
    intro ε he he2
    obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Ioo (0:ℝ) (1/2), |y s| < ε := by
      have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), |y t| < ε := by
        have := h0.abs; rw [abs_zero] at this; exact this.eventually_lt_const he
      have e0 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
      exact (e0.and e1).exists
    obtain ⟨t, ht, hty, htC⟩ : ∃ t ∈ Ioo (1/2:ℝ) 1, 1 - ε < y t ∧ Metric.infDist (x t) C < ε := by
      have e1 : ∀ᶠ t in 𝓝[<] (1:ℝ), 1 - ε < y t := h1.eventually_const_lt (by linarith)
      have e2 : ∀ᶠ t in 𝓝[<] (1:ℝ), Metric.infDist (x t) C < ε := h2.eventually_lt_const he
      have e0 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (1/2:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
      exact (e0.and (e1.and e2)).exists
    have hst : s ≤ t := by linarith [hs.2, ht.1]
    have hsub : Icc s t ⊆ Ioo 0 1 := fun u hu => ⟨by linarith [hs.1, hu.1], by linarith [ht.2, hu.2]⟩
    have hxc : ContinuousOn x (Icc s t) := fun u hu => (hx u (hsub hu)).continuousAt.continuousWithinAt
    have hdc : ContinuousOn (fun u => Metric.infDist (x u) C) (Icc s t) :=
      (Metric.continuous_infDist_pt C).comp_continuousOn hxc
    by_cases hall : ∀ u ∈ Icc s t, Metric.infDist (x u) C ≤ 1
    · calc ENNReal.ofReal (1 - 2 * ε) ≤ ENNReal.ofReal |y t - y s| := by
            refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
            linarith [le_abs_self (y s)]
        _ ≤ _ := ofReal_sub_le_lintegral hst (fun u hu => hy u (hsub hu)) (hy'.mono hsub) hvy
        _ ≤ I := lintegral_mono_set fun u hu =>
            ⟨hsub (Ioc_subset_Icc_self hu), hall u (Ioc_subset_Icc_self hu)⟩
    · push Not at hall
      obtain ⟨u₀, hu₀, hu₀1⟩ := hall
      -- last exit
      set E := {u ∈ Icc s t | 1 ≤ Metric.infDist (x u) C}
      have hEc : IsCompact E := by
        have : E = Icc s t ∩ (fun u => Metric.infDist (x u) C) ⁻¹' Ici 1 := rfl
        rw [this]
        exact isCompact_Icc.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
          inter_subset_left
      obtain ⟨u, huE, hmax⟩ := hEc.exists_isGreatest ⟨u₀, hu₀, hu₀1.le⟩
      have h3 : 1 - ε ≤ |x t - x u| := by
        have := Metric.infDist_le_infDist_add_dist (s := C) (x := x u) (y := x t)
        rw [dist_comm, Real.dist_eq] at this
        linarith [huE.2]
      calc ENNReal.ofReal (1 - 2 * ε) ≤ ENNReal.ofReal |x t - x u| :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := ofReal_sub_le_lintegral huE.1.2 (fun v hv => hx v (hsub ⟨huE.1.1.trans hv.1, hv.2⟩))
              (hx'.mono fun v hv => hsub ⟨huE.1.1.trans hv.1, hv.2⟩) hvx
        _ ≤ I := lintegral_mono_set fun v hv => by
            have hv' : v ∈ Icc s t := ⟨huE.1.1.trans hv.1.le, hv.2⟩
            refine ⟨hsub hv', ?_⟩
            by_contra hcon
            exact absurd (hmax ⟨hv', (not_le.1 hcon).le⟩) (not_le.2 hv.1)
  refine le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (1 - 2 * ε)) (x := 𝓝[>] 0) ?_ ?_
  · have h3 : Continuous fun ε : ℝ => ENNReal.ofReal (1 - 2 * ε) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h4
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ε he using key ε he.1 he.2

/-- **Lemma 3.2, area.** `C` misses the disjoint intervals `J_j = (lo j, hi j)` in one period `[b, b + a)`.
Then the density of `end_length` has area at most `a - ∑ |J_j| + 2 r` (the strip has height 1); this is (3.1)
since `|J_j| ≥ u_j`. -/
theorem end_area {a b : ℝ} {r : ℕ} (lo hi : Fin r → ℝ) (hl : ∀ j, lo j ≤ hi j) (hb : ∀ j, b ≤ lo j)
    (ha : ∀ j, hi j ≤ b + a) (hd : Pairwise fun i j => Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)))
    (C : Set ℝ) (hC : C.Nonempty) (hCJ : ∀ j, Disjoint C (Ioo (lo j) (hi j))) (hab : 0 ≤ a) :
    volume (Ico b (b + a) ∩ {x | Metric.infDist x C ≤ 1}) ≤
      ENNReal.ofReal (a - ∑ j, (hi j - lo j) + 2 * r) := by
  have hU : volume (⋃ j, Ioo (lo j) (hi j)) = ENNReal.ofReal (∑ j, (hi j - lo j)) := by
    rw [measure_iUnion hd fun j => measurableSet_Ioo, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hl j)]
    simp
  have hsub : (⋃ j, Ioo (lo j) (hi j)) ⊆ Ico b (b + a) :=
    iUnion_subset fun j x hx => ⟨(hb j).trans hx.1.le, hx.2.trans_le (ha j)⟩
  have hs0 : 0 ≤ ∑ j, (hi j - lo j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hl j)
  have hle : ∑ j, (hi j - lo j) ≤ a := by
    have := measure_mono (μ := volume) hsub
    rw [hU, Real.volume_Ico, add_sub_cancel_left] at this
    exact (ENNReal.ofReal_le_ofReal_iff hab).1 this
  have hcov : Ico b (b + a) ∩ {x | Metric.infDist x C ≤ 1} ⊆
      (Ico b (b + a) \ ⋃ j, Ioo (lo j) (hi j)) ∪ ⋃ j, (Icc (lo j) (lo j + 1) ∪ Icc (hi j - 1) (hi j)) := by
    rintro x ⟨hx, hx1⟩
    by_cases hj : x ∈ ⋃ j, Ioo (lo j) (hi j)
    · right
      obtain ⟨j, hj⟩ := mem_iUnion.1 hj
      refine mem_iUnion.2 ⟨j, ?_⟩
      by_contra hcon
      simp only [mem_union, Set.mem_Icc, not_or, not_and, not_le] at hcon
      have h1 := hcon.1 hj.1.le
      have h2 : x < hi j - 1 := by
        by_contra h; exact absurd (hcon.2 (not_lt.1 h)) (not_lt.2 hj.2.le)
      have hδ : 1 < min (x - lo j) (hi j - x) := lt_min (by linarith) (by linarith)
      obtain ⟨c, hc, hcd⟩ := (Metric.infDist_lt_iff hC).1 (lt_of_le_of_lt hx1 hδ)
      rw [Real.dist_eq, abs_lt] at hcd
      refine (hCJ j).le_bot ⟨hc, ?_, ?_⟩
      · linarith [hcd.2, min_le_left (x - lo j) (hi j - x)]
      · linarith [hcd.1, min_le_right (x - lo j) (hi j - x)]
    · exact Or.inl ⟨hx, hj⟩
  calc _ ≤ _ := measure_mono hcov
    _ ≤ volume (Ico b (b + a) \ ⋃ j, Ioo (lo j) (hi j)) +
        ∑ j, volume (Icc (lo j) (lo j + 1) ∪ Icc (hi j - 1) (hi j)) :=
      (measure_union_le _ _).trans (by gcongr; exact measure_iUnion_fintype_le _ _)
    _ ≤ ENNReal.ofReal (a - ∑ j, (hi j - lo j)) + ∑ _j : Fin r, 2 := by
      gcongr with j
      · rw [measure_sdiff hsub (MeasurableSet.iUnion fun j => measurableSet_Ioo).nullMeasurableSet
          (by rw [hU]; exact ENNReal.ofReal_ne_top), hU, Real.volume_Ico, add_sub_cancel_left,
          ENNReal.ofReal_sub _ hs0]
      · refine (measure_union_le _ _).trans ?_
        rw [Real.volume_Icc, Real.volume_Icc]
        ring_nf; norm_num
    _ = _ := by
      rw [ENNReal.ofReal_add (by linarith) (by positivity)]
      simp [mul_comm, ENNReal.ofReal_mul]

end EndEstimate

/-! ## Lemma 3.8: four pairwise disjoint buffer paths -/

lemma exists_mem_lt {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {B : Set Λ} (hB : μ B = 10)
    {F : Λ → ℝ≥0∞} (hF : Measurable F) (h : ∫⁻ a, F a ∂μ ≤ 40) : ∃ a ∈ B, F a < ENNReal.ofReal 4.5 := by
  by_contra hcon
  push Not at hcon
  have h1 : ENNReal.ofReal 4.5 * μ B ≤ 40 := (mul_le_mul_right (measure_mono fun a ha => hcon a ha) _).trans
    ((mul_meas_ge_le_lintegral hF _).trans h)
  rw [hB] at h1
  have : (ENNReal.ofReal 4.5 * 10 : ℝ≥0∞) = ENNReal.ofReal 45 := by
    rw [show (10:ℝ≥0∞) = ENNReal.ofReal 10 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [this, show (40:ℝ≥0∞) = ENNReal.ofReal 40 by simp, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-- **Lemma 3.8**, choice. If each of four pairs meets with product measure at most `20` out of `100`, four
pairwise non-meeting elements exist. (The paper has `10 κ ≤ 10.5` in place of `20`.) -/
theorem exists_disjoint_four {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [SFinite μ]
    (N : Λ → Λ → Prop) (B₁ B₂ B₃ B₄ : Set Λ) (h₁ : μ B₁ = 10) (h₂ : μ B₂ = 10) (h₃ : μ B₃ = 10)
    (h₄ : μ B₄ = 10)
    (h : ∀ B ∈ ({B₁, B₂} : Set (Set Λ)), ∀ B' ∈ ({B₃, B₄} : Set (Set Λ)),
      μ.prod μ {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2} ≤ 20) :
    ∃ a ∈ B₁, ∃ b ∈ B₂, ∃ c ∈ B₃, ∃ d ∈ B₄, ¬ N a c ∧ ¬ N a d ∧ ¬ N b c ∧ ¬ N b d := by
  let H : Set Λ → Set Λ → Set (Λ × Λ) := fun B B' =>
    toMeasurable (μ.prod μ) {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2}
  let g : Set Λ → Set Λ → Λ → ℝ≥0∞ := fun B B' a => μ (Prod.mk a ⁻¹' H B B')
  have hg : ∀ B B', Measurable (g B B') := fun B B' =>
    measurable_measure_prodMk_left (measurableSet_toMeasurable _ _)
  have hgi : ∀ B B', ∫⁻ a, g B B' a ∂μ = μ.prod μ {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2} := fun B B' => by
    rw [← measure_toMeasurable, Measure.prod_apply (measurableSet_toMeasurable _ _)]
  have hbad : ∀ B B' a, a ∈ B → μ {c ∈ B' | N a c} ≤ g B B' a := fun B B' a ha =>
    measure_mono fun c hc => subset_toMeasurable _ _ ⟨ha, hc.1, hc.2⟩
  have hsum : ∀ B ∈ ({B₁, B₂} : Set (Set Λ)), ∫⁻ a, (g B B₃ a + g B B₄ a) ∂μ ≤ 40 := fun B hB => by
    rw [lintegral_add_left (hg _ _), hgi, hgi]
    calc _ ≤ (20 + 20 : ℝ≥0∞) := add_le_add (h B hB _ (by simp)) (h B hB _ (by simp))
      _ = 40 := by norm_num
  obtain ⟨a, ha, ha'⟩ := exists_mem_lt μ h₁ ((hg _ _).add (hg _ _)) (hsum B₁ (by simp))
  obtain ⟨b, hb, hb'⟩ := exists_mem_lt μ h₂ ((hg _ _).add (hg _ _)) (hsum B₂ (by simp))
  have pick : ∀ B', μ B' = 10 → g B₁ B' a < ENNReal.ofReal 4.5 → g B₂ B' b < ENNReal.ofReal 4.5 → ∃ c ∈ B', ¬ N a c ∧ ¬ N b c := by
    intro B' hB' h1 h2
    by_contra hcon
    push Not at hcon
    have hle : μ B' ≤ g B₁ B' a + g B₂ B' b := by
      refine (measure_mono fun c hc => ?_).trans ((measure_union_le {c ∈ B' | N a c} {c ∈ B' | N b c}).trans
        (add_le_add (hbad _ _ a ha) (hbad _ _ b hb)))
      by_cases hN : N a c
      · exact Or.inl ⟨hc, hN⟩
      · exact Or.inr ⟨hc, hcon c hc hN⟩
    rw [hB'] at hle
    have := hle.trans_lt (ENNReal.add_lt_add h1 h2)
    refine absurd this (not_lt.2 ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (10:ℝ≥0∞) = ENNReal.ofReal 10 by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨c, hc, hc1, hc2⟩ := pick B₃ h₃ (lt_of_le_of_lt le_self_add ha') (lt_of_le_of_lt le_self_add hb')
  obtain ⟨d, hd, hd1, hd2⟩ := pick B₄ h₄ (lt_of_le_of_lt le_add_self ha') (lt_of_le_of_lt le_add_self hb')
  exact ⟨a, ha, b, hb, c, hc, d, hd, hc1, hd1, hc2, hd2⟩

/-! ## Combinatorics of walks -/

section Comb
variable {σ V : Type*}

/-- The successive vertices of a walk with segments `f 0, f 1, …`. -/
def vis (src : σ → V) (tgt : σ → Option V) (f : ℕ → σ) : ℕ → Option V
  | 0 => some (src (f 0))
  | n + 1 => tgt (f n)

/-- The distinct vertices met up to time `n`. -/
def met (v : ℕ → Option V) (n : ℕ) : Finset V := ((Finset.range (n + 1)).image v).eraseNone

/-- The time of arrival at the `k`-th distinct vertex other than the start. -/
def hit (v : ℕ → Option V) (k : ℕ) : ℕ := sInf {n | k + 1 ≤ #(met v n)}

lemma mem_met {v : ℕ → Option V} {n : ℕ} {x : V} : x ∈ met v n ↔ ∃ k ≤ n, v k = some x := by
  simp [met]

lemma met_mono (v : ℕ → Option V) {n n' : ℕ} (h : n ≤ n') : met v n ⊆ met v n' := fun x hx => by
  rw [mem_met] at hx ⊢; obtain ⟨k, hk, h1⟩ := hx; exact ⟨k, hk.trans h, h1⟩

lemma card_met_zero (v : ℕ → Option V) : #(met v 0) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [mem_met] at ha hb
  obtain ⟨k, hk, h1⟩ := ha; obtain ⟨k', hk', h2⟩ := hb
  obtain rfl : k = 0 := by omega
  obtain rfl : k' = 0 := by omega
  exact Option.some.inj (h1.symm.trans h2)

lemma one_le_card_met {v : ℕ → Option V} {x : V} (h : v 0 = some x) (n : ℕ) : 1 ≤ #(met v n) :=
  Finset.card_pos.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, h⟩⟩

lemma met_succ (v : ℕ → Option V) (n : ℕ) : (v (n + 1) = none ∧ met v (n + 1) = met v n) ∨
    ∃ x, v (n + 1) = some x ∧ met v (n + 1) = insert x (met v n) := by
  rcases h : v (n + 1) with _ | x
  · refine Or.inl ⟨rfl, ?_⟩
    ext y; rw [mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; cases h1
    · rintro ⟨k, hk, h1⟩; exact ⟨k, by omega, h1⟩
  · refine Or.inr ⟨x, rfl, ?_⟩
    ext y; rw [Finset.mem_insert, mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact Or.inr ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; exact Or.inl (Option.some.inj h1).symm
    · rintro (rfl | ⟨k, hk, h1⟩)
      · exact ⟨n + 1, le_rfl, h⟩
      · exact ⟨k, by omega, h1⟩

lemma card_met_succ_le (v : ℕ → Option V) (n : ℕ) : #(met v (n + 1)) ≤ #(met v n) + 1 := by
  rcases met_succ v n with ⟨-, h⟩ | ⟨x, -, h⟩ <;> rw [h]
  · omega
  · exact Finset.card_insert_le _ _

variable {v : ℕ → Option V} {k n : ℕ}

lemma le_card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : k + 1 ≤ #(met v (hit v k)) :=
  Nat.sInf_mem (show {n | k + 1 ≤ #(met v n)}.Nonempty from h)

lemma hit_le (h : k + 1 ≤ #(met v n)) : hit v k ≤ n := Nat.sInf_le h

lemma lt_of_lt_hit (h : n < hit v k) : #(met v n) ≤ k := by
  by_contra hc; exact absurd (hit_le (v := v) (k := k) (n := n) (by omega)) (by omega)

lemma hit_pos (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) : 0 < hit v k := by
  by_contra h0
  have h1 := le_card_hit h
  rw [show hit v k = 0 by omega] at h1
  have := card_met_zero v; omega

lemma card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : #(met v (hit v k)) = k + 1 := by
  refine le_antisymm ?_ (le_card_hit h)
  rcases Nat.eq_zero_or_pos (hit v k) with h0 | h0
  · rw [h0]; have := card_met_zero v; omega
  · obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
    have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
    rw [hn]; have := card_met_succ_le v n; omega

lemma hit_new (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) :
    ∃ x, v (hit v k) = some x ∧ x ∉ met v (hit v k - 1) := by
  have h0 := hit_pos hk h
  obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
  have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
  have h2 := card_hit h
  rw [hn] at h2 ⊢
  rcases met_succ v n with ⟨-, h3⟩ | ⟨x, h3, h4⟩
  · rw [h3] at h2; omega
  · refine ⟨x, h3, fun hx => ?_⟩
    rw [h4, Finset.insert_eq_of_mem (by simpa using hx)] at h2; omega

lemma hit_lt_hit {k' : ℕ} (hkk : k < k') (h : ∃ n, k' + 1 ≤ #(met v n)) : hit v k < hit v k' := by
  have h' : ∃ n, k + 1 ≤ #(met v n) := h.imp fun n hn => by omega
  have h1 := card_hit h'
  have h2 := card_hit h
  have : hit v k ≤ hit v k' := hit_le (by omega)
  refine lt_of_le_of_ne this fun he => ?_
  rw [he] at h1; omega

/-- What the topology says about a path `v` whose `k`-th terminal segment is a vertical side inside
the little rectangle of a bundle with start `R` and first hits `I 1, …, I k`: traced backwards from its `k`-th hit,
it stays in the big rectangle, which meets no islands but `I 1, …, I k`; or it leaves through the base on `R`,
and from there it crosses `I 1, …, I k` (p. 23, using [KL09b, Lemma 2.9]). -/
def Trace (v : ℕ → Option V) (R : Option V) (I : ℕ → Option V) (k : ℕ) : Prop :=
  (∀ n ≤ hit v k, ∃ j, 1 ≤ j ∧ j ≤ k ∧ v n = I j) ∨
    ∃ n₀ ≤ hit v k, v n₀ = R ∧ ∀ j, 1 ≤ j → j ≤ k → ∃ n, n₀ < n ∧ n ≤ hit v k ∧ v n = I j

/-- The counting step in the proof of Lemma 3.9: a path as in `Trace` that does not return to its start
starts at `R`. -/
theorem start_eq_of_trace {R : V} {I : ℕ → Option V} (h : ∃ n, k + 1 ≤ #(met v n))
    (hv0 : (v 0).isSome) (hret : ∀ n, 1 ≤ n → n ≤ hit v k → v n ≠ v 0)
    (hI : ∀ j, 1 ≤ j → j ≤ k → (I j).isSome ∧ I j ≠ some R)
    (hinj : ∀ i j, 1 ≤ i → i < j → j ≤ k → I i ≠ I j)
    (ht : Trace v (some R) I k) : v 0 = some R := by
  have hc := card_hit h
  have himg : #((Finset.Icc 1 k).image I) = k := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]; · omega
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · exact absurd hij (hinj i j hi.1 h1 hj.2)
    · exact h1
    · exact absurd hij.symm (hinj j i hj.1 h1 hi.2)
  have hmap : #((met v (hit v k)).image some) = k + 1 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective V), hc]
  rcases ht with h1 | ⟨n₀, hn₀, hR, h2⟩
  · exfalso
    have : (met v (hit v k)).image some ⊆ (Finset.Icc 1 k).image I := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n, hn, hnx⟩ := mem_met.1 hx
      obtain ⟨j, hj1, hj2, hj⟩ := h1 n hn
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, by rw [← hj, hnx]⟩
    have := Finset.card_le_card this
    omega
  · have hsub : insert (some R) ((Finset.Icc 1 k).image I) ⊆ (met v (hit v k)).image some := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Finset.mem_image.2 ⟨R, mem_met.2 ⟨n₀, hn₀, hR⟩, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_Icc] at hj
        obtain ⟨n, -, hn, hnj⟩ := h2 j hj.1 hj.2
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hI j hj.1 hj.2).1
        exact Finset.mem_image.2 ⟨x, mem_met.2 ⟨n, hn, hnj.trans hx⟩, hx.symm⟩
    have hnot : some R ∉ (Finset.Icc 1 k).image I := fun hm => by
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_Icc] at hj
      exact (hI j hj.1 hj.2).2 he
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem hnot, himg, hmap])
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv0
    have hm : some x ∈ (met v (hit v k)).image some :=
      Finset.mem_image.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, hx⟩, rfl⟩
    rw [← heq] at hm
    rcases Finset.mem_insert.1 hm with h3 | h3
    · rw [hx, h3]
    · exfalso
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h3
      rw [Finset.mem_Icc] at hj
      obtain ⟨n, hn0, hn, hnj⟩ := h2 j hj.1 hj.2
      exact hret n (by omega) hn (by rw [hnj, he, hx])

/-! ### Counting -/

/-- Vertices at the end of a walk of exactly `k` admissible segments from `S`. -/
def Reach (src : σ → V) (tgt : σ → Option V) (ok : σ → Prop) (S : Set V) : ℕ → Set V
  | 0 => S
  | k + 1 => {y | ∃ s, src s ∈ Reach src tgt ok S k ∧ ok s ∧ tgt s = some y}

lemma Reach.mono {src : σ → V} {tgt : σ → Option V} {ok ok' : σ → Prop} {S : Set V}
    (h : ∀ s, ok s → ok' s) : ∀ k, Reach src tgt ok S k ⊆ Reach src tgt ok' S k
  | 0 => subset_rfl
  | k + 1 => fun _ ⟨s, h1, h2, h3⟩ => ⟨s, Reach.mono h k h1, h s h2, h3⟩

/-- In a walk whose segments are admissible for the cutoffs of the times they are used at, all vertices
met so far lie within `#met - 1` steps of the start, by segments admissible for the last cutoff. -/
lemma met_subset_reach {src : σ → V} {tgt : σ → Option V} {ok : ℕ → σ → Prop}
    (hok : ∀ s s' x, s ≤ s' → ok s x → ok s' x) {f : ℕ → σ} {n : ℕ}
    (hchain : ∀ i < n, vis src tgt f i = some (src (f i)))
    (ha : ∀ i < n, ok #(met (vis src tgt f) i) (f i)) :
    ∀ x ∈ met (vis src tgt f) n, ∃ k ≤ #(met (vis src tgt f) n) - 1,
      x ∈ Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨k, hk, h⟩ := mem_met.1 hx
    obtain rfl : k = 0 := by omega
    exact ⟨0, Nat.zero_le _, (Option.some.inj h).symm⟩
  | succ n ih =>
    have ih := ih (fun i hi => hchain i (by omega)) (fun i hi => ha i (by omega))
    rcases met_succ (vis src tgt f) n with ⟨-, h⟩ | ⟨y, hy, h⟩
    · rw [h]; exact ih
    · by_cases hmem : y ∈ met (vis src tgt f) n
      · rw [h, Finset.insert_eq_of_mem hmem]; exact ih
      · have h1 : 1 ≤ #(met (vis src tgt f) n) :=
          one_le_card_met (v := vis src tgt f) (x := src (f 0)) rfl n
        have hc : #(met (vis src tgt f) (n + 1)) = #(met (vis src tgt f) n) + 1 := by
          rw [h, Finset.card_insert_of_notMem hmem]
        have hup : ∀ k, Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k ⊆
            Reach src tgt (ok (#(met (vis src tgt f) (n + 1)) - 1)) {src (f 0)} k :=
          Reach.mono fun s => hok _ _ _ (by omega)
        intro x hx
        rw [h, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · obtain ⟨k, hk, hk'⟩ := ih (src (f n)) (mem_met.2 ⟨n, le_rfl, hchain n (by omega)⟩)
          refine ⟨k + 1, by omega, f n, hup k hk', ?_, hy⟩
          rw [hc, Nat.add_sub_cancel]; exact ha n (by omega)
        · obtain ⟨k, hk, hk'⟩ := ih x hx
          exact ⟨k, by omega, hup k hk'⟩

lemma encard_biUnion_le {α β : Type*} {S : Set α} {f : α → Set β} {a b : ℕ} (hS : S.encard ≤ a)
    (hf : ∀ x ∈ S, (f x).encard ≤ b) : (⋃ x ∈ S, f x).encard ≤ (a * b : ℕ) := by
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hS
  have h1 : ∀ x ∈ S, (f x).Finite := fun x hx => (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx)).1
  refine Set.encard_le_coe_iff_finite_ncard_le.2 ⟨hfin.biUnion h1, ?_⟩
  let g : α → Finset β := fun x => if h : x ∈ S then (h1 x h).toFinset else ∅
  have h2 : (⋃ x ∈ S, f x) = ↑(hfin.toFinset.biUnion g) := by
    ext y
    simp only [mem_iUnion, Finset.coe_biUnion, Finite.coe_toFinset, exists_prop, g]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    simp [hx]
  rw [h2, Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ b fun x hx => ?_).trans ?_
  · have hx' : x ∈ S := hfin.mem_toFinset.1 hx
    simp only [g, hx', dite_true]
    rw [← Set.ncard_eq_toFinset_card (f x) (h1 x hx')]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx')).2
  · rw [← Set.ncard_eq_toFinset_card S hfin]
    exact Nat.mul_le_mul_right _ hcard

/-- Out-degree at most `q`: at most `a q^k` vertices after `k` steps. -/
lemma encard_reach_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V} {a q : ℕ}
    (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) :
    ∀ k, (Reach src tgt ok S k).encard ≤ (a * q ^ k : ℕ)
  | 0 => by simpa [Reach] using hS
  | k + 1 => by
    have h1 := encard_biUnion_le (encard_reach_le (tgt := tgt) hS hq k) (fun x _ => hq x)
    have h2 : some '' Reach src tgt ok S (k + 1) ⊆
        tgt '' ⋃ x ∈ Reach src tgt ok S k, {s | src s = x ∧ ok s} := by
      rintro _ ⟨y, ⟨s, h1, h2, h3⟩, rfl⟩
      exact ⟨s, mem_iUnion₂.2 ⟨_, h1, rfl, h2⟩, h3⟩
    rw [← (Option.some_injective V).encard_image]
    refine (encard_le_encard h2).trans ((encard_image_le _ _).trans (h1.trans (le_of_eq ?_)))
    rw [pow_succ, mul_assoc]

/-- At most `∑_{k<n} a q^k` vertices in fewer than `n` steps. -/
lemma encard_reach_lt_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V} {a q : ℕ}
    (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) (n : ℕ) :
    (⋃ k ∈ Finset.range n, Reach src tgt ok S k).encard ≤ (∑ k ∈ Finset.range n, a * q ^ k : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp), Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (encard_reach_le hS hq n) ih)

end Comb



/-- If every retained leaf crosses q disjoint flagged portions of unit test
length, with test area ≤ 2q w, the mass is ≤ 2κw/q. This proves the
analytic flag-count estimate once the marked geometry supplies the portions
and test metric. The portions may depend on the leaf. -/
theorem Flow.flagged_mass_le {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {μ : Measure Λ} [SFinite μ] {A : Measure Y} {κ w : ℝ≥0∞} (F : Flow μ A κ)
    {q : ℕ} (hq : 0 < q) {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ)
    {S : Set Λ}
    (hArea : ∫⁻ y, ρ y^2 ∂A ≤ 2*(q:ℝ≥0∞)*w)
    (hFlags : ∀ ℓ ∈ S, ∃ J : Fin q → Set ℝ,
      (∀ i, MeasurableSet (J i)) ∧ Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      (∀ i, J i ⊆ Ioo 0 1) ∧ (∀ i, 1 ≤ F.len ρ ℓ (J i))) :
    μ S ≤ 2*κ*w/(q:ℝ≥0∞) := by
  have hlen : ∀ ℓ ∈ S, (q:ℝ≥0∞) ≤ F.len ρ ℓ (Ioo 0 1) := by
    intro ℓ hℓ
    obtain ⟨J, hJ, hd, hs, hL⟩ := hFlags ℓ hℓ
    calc
      (q:ℝ≥0∞) = ∑ _i : Fin q, (1:ℝ≥0∞) := by simp
      _ ≤ ∑ i : Fin q, F.len ρ ℓ (J i) := Finset.sum_le_sum fun i _ => hL i
      _ ≤ F.len ρ ℓ (Ioo 0 1) := F.sum_len_le Finset.univ
        (fun i _ => hJ i) (fun i _ j _ hij => hd hij) (fun i _ => hs i)
  have hmass := (F.length_area hρ hlen).trans (mul_le_mul_right hArea κ)
  have hq0 : (q:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqtop : (q:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmass' : (μ S*(q:ℝ≥0∞))*(q:ℝ≥0∞) ≤ (2*κ*w)*(q:ℝ≥0∞) := by
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hmass
  have h := (ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqtop)).mpr hmass'
  rw [ENNReal.mul_div_cancel_right hq0 hqtop] at h
  exact (ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqtop)).mpr h

end LengthArea

/-- Sum over at most 3p underlying horizontal arc classes, each with mass at most
2κw/2^ℓ. This is the final upper retained-mass bound. -/
theorem retained_mass_upper {α : Type*} (s : Finset α) (mass : α → ℝ)
    {p ℓ : ℕ} {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w)
    (hcard : s.card ≤ 3*p)
    (hMass : ∀ i ∈ s, mass i ≤ 2*κ*w/(2:ℝ)^ℓ) :
    ∑ i ∈ s, mass i ≤ (p:ℝ)*w*(6*κ/(2:ℝ)^ℓ) := by
  have hc : (s.card:ℝ) ≤ 3*(p:ℝ) := by exact_mod_cast hcard
  calc
    ∑ i ∈ s, mass i ≤ ∑ _i ∈ s, 2*κ*w/(2:ℝ)^ℓ := Finset.sum_le_sum hMass
    _ = (s.card:ℝ)*(2*κ*w/(2:ℝ)^ℓ) := by simp
    _ ≤ 3*(p:ℝ)*(2*κ*w/(2:ℝ)^ℓ) := by gcongr
    _ = (p:ℝ)*w*(6*κ/(2:ℝ)^ℓ) := by ring

end
end GeneralMultibrot.PrimitiveQuantitative
