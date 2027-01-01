/-
Private general-degree Multibrot.
Canonical measured diagram for an actual finite-holed physical exterior,
with all area estimates proved by integrating the intrinsic curvature.
The only geometric inputs beyond physical open connected holes are the
actual marked universal end covers, their neighborhood exhaustion and
winding of their derivatives (-1 at each hole, +1 at the outer boundary).
-/
module
public import GeneralMultibrot.CanonicalFiniteDiagram
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.CanonicalCoreAreaBound

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore

variable {p : ℕ} {U : Set ℂ} {K : Fin p → Set ℂ}
variable (L : PhysicalHoles U K)
include L
variable {P : Option (Fin p) → ℂ → ℂ} {h : Option (Fin p) → ℝ}

/-- The actual convex core of a plane domain with p compact holes has
hyperbolic area at most 2π(p−1). The derivation uses analytic intrinsic
curvature, rather than an assumed topological area inequality. -/
theorem PhysicalHoles.core_area (A : Sys (physicalDomain U K) (physicalF U K) P h)
    (hc : IsPreconnected (physicalDomain U K)) (E : EndExhaustion (U:=U) (K:=K) P h)
    (houter : Turn (P none) (h none) 1)
    (hinner : ∀ i, Turn (P (some i)) (h (some i)) (-1)) :
    ∫⁻ z in core (physicalDomain U K) P h,
      ENNReal.ofReal (GeneralMultibrot.CanonicalHyperbolic.lam (physicalDomain U K) z ^ 2)
      ≤ ENNReal.ofReal (2*π*(p-1)) := by
  let N : Option (Fin p) → ℝ := fun e => e.elim 1 (fun _ => -1)
  have hN (e : Option (Fin p)) : Turn (P e) (h e) (N e) := by
    cases e with
    | none => simpa [N] using houter
    | some i => simpa [N] using hinner i
  have hs : ∑ e, N e = 1 - (p:ℝ) := by
    rw [Fintype.sum_option]
    simp [N, sub_eq_add_neg]
  exact core_area_of_turns A L.openDomain hc L.end_point_disjoint hN hs
    (fun η hη hη' => L.compact_cutoff A E η hη hη')

/-- The actual marked exterior and its annular end charts generate a
finite family of canonical physical measured strips; ≤3p retained strips
with a total incidence deficit ≤53p. Every wide ideal class occurs in
the complete list. Core area and incidence bounds are both conclusions. -/
theorem physical_finite_diagram
    (A : Sys (physicalDomain U K) (physicalF U K) P h)
    (hc : IsPreconnected (physicalDomain U K)) (E : EndExhaustion (U:=U) (K:=K) P h)
    (houter : Turn (P none) (h none) 1)
    (hinner : ∀ i, Turn (P (some i)) (h (some i)) (-1)) :
    ∃ (m : ℕ) (B : Fin m → Arc P h) (D : MeasuredCanonicalFamily A B)
      (J : Finset (Fin m)), J.card ≤ 3*p ∧
      (∀ a b, a ≠ b → ¬ (B a).Rel A.pos (B b)) ∧
      (∀ b : Arc P h, 2 < b.wid → ∃ i, b.Rel A.pos (B i)) ∧
      (∀ e, ∑ k ∈ J, incid B k e * D.X k ≤ 1/h e) ∧
      ∑ e, (1/h e - ∑ k ∈ J, incid B k e * D.X k) ≤ 53 * p :=
  finite_measured_diagram A L.openDomain L.two (L.core_area A hc E houter hinner)

end GeneralMultibrot.CanonicalCoreArea
