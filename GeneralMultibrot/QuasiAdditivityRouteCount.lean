/-
Private general-degree Multibrot quasi-additivity route count.
Reference Kahn–Lyubich, Annals 169 (2009), Lemma 2.8, route bound
N! (108 Top^3)^(N+1). The route code retains its ordered distinct
archipelago indices and every separate prefix parallel-class label.
Only the actual finite bound on available physical parallel classes
and injectivity of this route encoding are inputs; they are not
replaced here by a mere count of binary itineraries.
-/
module
public import GeneralMultibrot.QuasiAdditivityArithmetic
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

open Finset
open scoped BigOperators

namespace GeneralMultibrot.QuasiAdditivityRouteCount

/-- KL route at height k: distinct first-visited islands and the parallel
class of each initial segment. -/
abbrev RouteAt (N M k : ℕ) := (Fin k ↪ Fin N) × (Fin k → Fin M)

/-- All possible route lengths, including the harmless empty route. -/
abbrev RouteCode (N M : ℕ) := Σ k : Fin (N+1), RouteAt N M k

theorem routeAt_card (N M k : ℕ) :
    Fintype.card (RouteAt N M k) = N.descFactorial k * M^k := by
  classical
  simp [RouteAt,Fintype.card_embedding_eq]

lemma geom_sum_bound (M n : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ range n, M^k ≤ M^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ ≤ M^n + M^n := Nat.add_le_add_right ih _
      _ = M^n * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hM

/-- Exact uniform finite-code count of KL Lemma 2.8. -/
theorem route_code_bound (N M : ℕ) (hM : 2 ≤ M) :
    Fintype.card (RouteCode N M) ≤ N.factorial * M^(N+1) := by
  classical
  rw [Fintype.card_sigma]
  simp only [routeAt_card]
  calc
    _ ≤ ∑ k : Fin (N+1), N.factorial * M^(k : ℕ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (k : ℕ) ≤ N := by omega
      have hd := Nat.factorial_mul_descFactorial hk
      have hfac : 1 ≤ (N-(k : ℕ)).factorial := Nat.factorial_pos _
      have he := Nat.mul_le_mul_right (N.descFactorial k) hfac
      rw [one_mul,hd] at he
      exact Nat.mul_le_mul_right _ he
    _ = N.factorial * ∑ k : Fin (N+1), M^(k : ℕ) := Finset.mul_sum _ _ _ |>.symm
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range]
      exact Nat.mul_le_mul_left _ (geom_sum_bound M (N+1) hM)

/-- Actual physical route class R, once encoded injectively by its ordered
islands and bounded labels, satisfies the quantitative topological count. -/
theorem kl_route_bound {R : Type*} [Fintype R] (N Top : ℕ) (hTop : 0 < Top)
    (encode : R → RouteCode N (108*Top^3)) (hencode : Function.Injective encode) :
    Fintype.card R ≤ N.factorial * (108*Top^3)^(N+1) := by
  have hM : 2 ≤ 108*Top^3 := by
    have hp : 1 ≤ Top^3 := Nat.pow_pos hTop
    have h := Nat.mul_le_mul_left 108 hp
    omega
  exact (Fintype.card_le_of_injective encode hencode).trans (route_code_bound N _ hM)

/-- The retained mass threshold used in actual QA: each trimmed rectangle
loses at most C, and the total topology-controlled route count bounds the
loss. -/
theorem retained_from_topological_count {R : Type*} [Fintype R]
    (N Top : ℕ) (hTop : 0 < Top) (encode : R → RouteCode N (108*Top^3))
    (hencode : Function.Injective encode) (width retained : R → ℝ)
    {C Y : ℝ} (hC : 0 ≤ C)
    (hY : ∑ i : R, width i = Y) (htrim : ∀ i, width i-C ≤ retained i)
    (hlarge : 6 * ((N.factorial * (108*Top^3)^(N+1) : ℕ) : ℝ) * C ≤ Y) :
    (5/6 : ℝ)*Y ≤ ∑ i : R, retained i := by
  have hcard : (Fintype.card R : ℝ) ≤ (N.factorial * (108*Top^3)^(N+1) : ℕ) :=
    by exact_mod_cast kl_route_bound N Top hTop encode hencode
  apply GeneralMultibrot.QuasiAdditivityArithmetic.retained_route_mass Finset.univ width retained hY
    (fun i _ => htrim i)
  rw [Finset.card_univ]
  nlinarith [mul_le_mul_of_nonneg_right hcard hC]

end GeneralMultibrot.QuasiAdditivityRouteCount
