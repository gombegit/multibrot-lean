/-
Private GeneralMultibrot research development.
General-degree actual cusp-lemma bridge from Kurik MLC/LemmaA2.lean
§§9,21, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Critical preimage covers have actual degree d and costs 2d log K.
The resulting CuspLemmas are established from the proved actual
classical uniformization, not adopted as further assumptions.
-/
module
public import GeneralMultibrot.UnboundedA2Cycle
public import GeneralMultibrot.UnboundedCuspUnseen
public import GeneralMultibrot.UnboundedCuspCosts

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
/-! ## 9. Cusp charts: what is taken from Sections 2 and 3 of the nearly-neutral paper -/

/-- The spacing of `e` in the finite set `E`. -/
noncomputable def esp (E : Finset ℂ) (e : ℂ) : ℝ := infDist e ((E : Set ℂ) \ {e})

/-- **Hyperbolic geometry of the planes `ℂ \ E`**, `E` finite with at least two points (Appendix A.1;
[Jas26d, 2.1]). `χ E e` is the cusp chart at `e ∈ E` on the unit disk and `lam E` the density of the hyperbolic
metric. A structure of this kind is constructed in `cuspTheory` from `Cusp.Uniformization`. -/
structure CuspTheory where
  χ : Finset ℂ → ℂ → ℂ → ℂ
  lam : Finset ℂ → ℂ → ℝ
  /-- the cusp chart is holomorphic on the unit disk and takes the value `e` at `0` -/
  diff : ∀ E e, 2 ≤ E.card → e ∈ E → DifferentiableOn ℂ (χ E e) (ball 0 1)
  zero : ∀ E e, 2 ≤ E.card → e ∈ E → χ E e 0 = e
  /-- it maps the punctured disk into `ℂ \ E` ... -/
  omits : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → χ E e t ∉ E
  /-- ... and is a covering there: inverse branches exist on every disk in `ℂ \ E` (monodromy theorem) -/
  lift : ∀ (E : Finset ℂ) (e : ℂ), 2 ≤ E.card → e ∈ E → ∀ (x : ℂ) (r : ℝ), Disjoint (ball x r) (E : Set ℂ) →
    ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → χ E e t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x r) ∧
      MapsTo σ (ball x r) (ball 0 1) ∧ σ (χ E e t) = t ∧ ∀ y ∈ ball x r, χ E e (σ y) = y
  deriv_ne : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, deriv (χ E e) t ≠ 0
  /-- the inclusion of `ℂ \ E'` into `ℂ \ E` lifts, so the cusp radius decreases (Schwarz's lemma) -/
  mono : ∀ E E' e, 2 ≤ E.card → e ∈ E → E ⊆ E' → ‖deriv (χ E' e) 0‖ ≤ ‖deriv (χ E e) 0‖
  lam_nonneg : ∀ E z, 0 ≤ lam E z
  lam_cont : ∀ E, 2 ≤ E.card → ContinuousOn (lam E) (E : Set ℂ)ᶜ
  /-- the cusp chart is a local isometry from the metric `|dt| / (|t| log(1/|t|))` -/
  isometry : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
    lam E (χ E e t) * ‖deriv (χ E e) t‖ = 1 / (‖t‖ * Real.log (1 / ‖t‖))
  /-- Gauss-Bonnet: the area is `2π(#E - 1)` -/
  area : ∀ E : Finset ℂ, 2 ≤ E.card →
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam E z ^ 2) = ENNReal.ofReal (2 * π * (E.card - 1))

namespace CuspTheory
variable (T : CuspTheory)

/-- The cusp radius `R_e^E`. -/
noncomputable def R (E : Finset ℂ) (e : ℂ) : ℝ := ‖deriv (T.χ E e) 0‖

/-- The cost `C_e(V) = log(R_e^E / R_e^{E ∪ V})`; here `E' = E ∪ V`. -/
noncomputable def cost (E E' : Finset ℂ) (e : ℂ) : ℝ := Real.log (T.R E e / T.R E' e)

variable {T}
lemma R_pos {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : 0 < T.R E e :=
  norm_pos_iff.2 (T.deriv_ne E e hE he 0 (mem_ball_self one_pos))

lemma R_mono {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E') : T.R E' e ≤ T.R E e :=
  T.mono E E' e hE he h

lemma cost_nonneg {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E') : 0 ≤ T.cost E E' e :=
  Real.log_nonneg ((one_le_div (R_pos (hE.trans (Finset.card_le_card h)) (h he))).2 (R_mono hE he h))

lemma R_eq_cost {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E') :
    T.R E e = T.R E' e * Real.exp (T.cost E E' e) := by
  have h1 : 0 < T.R E' e := R_pos (hE.trans (Finset.card_le_card h)) (h he)
  rw [cost, Real.exp_log (div_pos (R_pos hE he) h1), mul_div_cancel₀ _ h1.ne']

end CuspTheory

open Classical in
/-- The actual full finite degree-d preimage. -/
noncomputable def preim (c : ℂ) (E : Finset ℂ) : Finset ℂ :=
  (UnboundedCuspTheory.pre_finite c E.finite_toSet).toFinset

lemma mem_preim {c : ℂ} {E : Finset ℂ} {z : ℂ} : z∈preim c E ↔ f c z∈E := by
  classical
  simp [preim,UnboundedCuspTheory.pre,f,UnboundedCuspTheory.P,criticalIter]

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

open Classical in
/-- The cycle as a finite set. -/
noncomputable def bfin : Finset ℂ := Finset.univ.image B.b

lemma mem_bfin {z : ℂ} : z ∈ bfin B ↔ z ∈ pts B := by simp [bfin, pts]

lemma coe_bfin : (bfin B : Set ℂ) = pts B := by ext; exact mem_bfin B

lemma card_bfin : (bfin B).card = p := by
  classical
  rw [bfin, Finset.card_image_of_injective _ B.inj, Finset.card_univ, ZMod.card]

lemma esp_bfin (m : ℕ) : esp (bfin B) (pt B m) = sp B m := by rw [esp, sp, coe_bfin]

/-- `L ≤ K`, where `L` is the ratio of the two smallest moduli of points of `B`, counted with multiplicity. -/
def RatioLe (K : ℝ) : Prop := ∃ i k, i ≠ k ∧ (∀ m, ‖B.b i‖ ≤ ‖B.b m‖) ∧ ‖B.b k‖ ≤ K * ‖B.b i‖

/-- **Transport along `B`** with constants `ρ₀`, `C` (Appendix A.1). -/
structure Transport (ρ₀ C : ℝ) : Prop where
  inj : ∀ m l, 1 ≤ l → l ≤ p → InjOn (f c)^[l] (ball (pt B m) (ρ₀ * sp B m))
  bound : ∀ m l, 1 ≤ l → l ≤ p → ∀ z ∈ ball (pt B m) (ρ₀ * sp B m),
    (f c)^[l] z ∈ ball (pt B (m + l)) (sp B (m + l) / 3) ∧
    C⁻¹ * (‖z - pt B m‖ / sp B m) ≤ ‖(f c)^[l] z - pt B (m + l)‖ / sp B (m + l) ∧
    ‖(f c)^[l] z - pt B (m + l)‖ / sp B (m + l) ≤ C * (‖z - pt B m‖ / sp B m)
  back : ∀ m l, 1 ≤ l → l ≤ p → ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball (pt B (m + l)) (ρ₀ * sp B (m + l))) ∧
    InjOn J (ball (pt B (m + l)) (ρ₀ * sp B (m + l))) ∧ J (pt B (m + l)) = pt B m ∧
    ∀ w ∈ ball (pt B (m + l)) (ρ₀ * sp B (m + l)), (f c)^[l] (J w) = w ∧ J w ∈ ball (pt B m) (sp B m / 3) ∧
      C⁻¹ * (‖w - pt B (m + l)‖ / sp B (m + l)) ≤ ‖J w - pt B m‖ / sp B m ∧
      ‖J w - pt B m‖ / sp B m ≤ C * (‖w - pt B (m + l)‖ / sp B (m + l))

/-- Condition (A.4), with the size bound on `Y`: `Y ⊇ B`, `#Y ≤ 2p` and `f(Y) ∪ {c} ⊆ Y ∪ {v}`. -/
structure Adds (Y : Finset ℂ) (v : ℂ) : Prop where
  sub : bfin B ⊆ Y
  card : Y.card ≤ 2 * p
  inv : ∀ y ∈ Y, f c y = v ∨ f c y ∈ Y
  crit : c = v ∨ c ∈ Y

/-- `dist(b_m, Y \ B) ≥ ε s_m` for at least one `m`. -/
def Apart (Y : Finset ℂ) (ε : ℝ) : Prop := ∃ m, ∀ y ∈ Y, y ∉ pts B → ε * sp B m ≤ ‖y - pt B m‖

end one

open Classical in
/-- **The results of [Jas26d, Sections 2 and 3] that are used**, for each `d ≥ 2`, stated for the cusp charts of `T`. The
statements of 3.2 and 3.4 are given there for sequences; here they are in the equivalent form with `ε`. This is not a
hypothesis of the main theorems: it is proved in `cuspLemmas` from `MLC/Cusps.lean`. -/
structure CuspLemmas (T : CuspTheory) : Prop where
  /-- Lemma 2.1(a), (b) -/
  l21 : ∃ C₀ u : ℝ, 1 ≤ C₀ ∧ 0 < u ∧ u < 1 ∧ ∀ E e, 2 ≤ E.card → e ∈ E →
    esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e ∧ InjOn (T.χ E e) (ball 0 u) ∧
      MapsTo (T.χ E e) (ball 0 u) (ball e (esp E e / 3))
  /-- Lemma 2.2, (2.2): the cost of one point `v`; `e'` is a point of `E` nearest to `v` -/
  l22 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (E : Finset ℂ) (v e' : ℂ), 2 ≤ E.card → v ∉ E → e' ∈ E → (∀ e ∈ E, ‖v - e'‖ ≤ ‖v - e‖) →
    ∑ e ∈ E.erase e', T.cost E (insert v E) e ≤ C₁ ∧
    T.cost E (insert v E) e' ≤ max 0 (Real.log (esp E e' / ‖v - e'‖)) + C₁
  /-- Lemma 2.3 -/
  l23 : ∀ a : ℝ, 0 < a → a < 1 → ∃ C k : ℝ, 1 ≤ C ∧ 0 < k ∧ ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t : ℂ, ‖t‖ ≤ a →
    ‖T.χ E e t - e‖ ≤ C * esp E e ∧ ∀ e' ∈ E, e' ≠ e → k * ‖e - e'‖ ≤ ‖T.χ E e t - e'‖
  /-- the first identity of (2.3), at any point `z ≠ 0` with `f(z) ∈ E`, `c ∈ E` ((2.3) has it at the points of the
  cycle; the proof of Proposition 4.4 uses it along the critical orbit) -/
  cover : ∀ (c : ℂ) (E : Finset ℂ), 2 ≤ E.card → c ∈ E → ∀ z, z ≠ 0 → f c z ∈ E →
    ‖factor Deg.d z‖ * T.R (preim c E) z = T.R E (f c z)
  /-- the same at the critical point, where the local degree is `d` (proof of Proposition 4.4) -/
  cover_zero : ∀ (c : ℂ) (E : Finset ℂ), 2 ≤ E.card → c ∈ E → T.R (preim c E) 0 ^ Deg.d = T.R E c
  /-- Lemma 2.4(b) with (2.3): the bound (A.3) for the costs of `c` and of the full preimage, relative to `B` -/
  l24 : ∃ C₂ : ℝ, ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p) (K : ℝ), 2 ≤ p → B.mult ≠ 0 → 1 ≤ K → RatioLe B K →
    ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂
  /-- Lemma 2.5 with (2.4): transport along `B` -/
  l25 : ∀ K : ℝ, 1 ≤ K → ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 3 ∧ 1 ≤ C ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
    2 ≤ p → B.mult ≠ 0 → ‖B.mult‖ ≤ 2 → RatioLe B K → Transport B ρ₀ C
  /-- Proposition 3.2: a point that is unseen from `S` has small total cost at `S` -/
  p32 : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (E S : Finset ℂ) (v : ℂ), 2 ≤ E.card → S ⊆ E → v ∉ E →
    (∀ e ∈ S, ∀ t : ℂ, ‖t‖ < a → T.χ E e t ≠ v) → ∑ e ∈ S, T.cost E (insert v E) e ≤ ε
  /-- Proposition 3.4: if the costs vanish, the iterates are close to rotations in the cusp charts -/
  p34 : ∀ h ε : ℝ, 0 < h → h < 1 → 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p)
    (E E' : Finset ℂ), 2 ≤ p → |‖B.mult‖ - 1| < τ → bfin B ⊆ E → E ⊆ E' → c ∈ E' → (∀ e ∈ E, f c e ∈ E') →
    ∑ i, T.cost E E' (B.b i) ≤ τ → ∀ m l, 1 ≤ l → l ≤ p → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (f c)^[l] (T.χ E (pt B m) t) = T.χ E (pt B (m + l)) (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = p → ζ = B.mult / ‖B.mult‖)

section bridge
open UnboundedCuspTheory (Uniformization CuspChart)
variable (hU : Uniformization)

lemma nontriv {E : Finset ℂ} (h : 2 ≤ E.card) : (E : Set ℂ).Nontrivial := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < E.card by omega)
  exact ⟨a, ha, b, hb, hab⟩

open Classical in
/-- A choice of cusp charts. -/
noncomputable def chi (E : Finset ℂ) (e : ℂ) : ℂ → ℂ := if h : ∃ q, CuspChart (E : Set ℂ) e q then h.choose else id

include hU in
lemma chi_chart {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : CuspChart (E : Set ℂ) e (chi E e) := by
  have h := hU.chart E E.finite_toSet (nontriv hE) e he
  rw [chi, dite_eq_left h]; exact h.choose_spec

/-- The hyperbolic geometry of `ℂ \ E`, from the uniformization theorem. -/
noncomputable def cuspTheory : CuspTheory where
  χ := chi
  lam E := UnboundedCuspTheory.lam (E : Set ℂ)ᶜ
  diff E e hE he := (chi_chart hU hE he).diff
  zero E e hE he := (chi_chart hU hE he).zero
  omits E e hE he t ht ht0 := (chi_chart hU hE he).maps t ht ht0
  lift E e hE he x r hd t ht ht0 hx := by
    obtain ⟨F, h1, h2, h3, h4⟩ := (chi_chart hU hE he).cov.lift isOpen_ball (convex_ball x r) differentiableOn_id
      (fun y hy => disjoint_left.1 hd hy) hx ⟨ht, ht0⟩ rfl
    exact ⟨F, h1, fun y hy => (h2 hy).1, h4, h3⟩
  deriv_ne E e hE he t ht := by
    have h := chi_chart hU hE he
    by_cases h0 : t = 0
    · rw [h0]; exact h.deriv_ne
    · exact h.cov.deriv_ne ⟨ht, h0⟩ (h.maps t ht h0)
  mono E E' e hE he hEE := (chi_chart hU hE he).norm_deriv_le (chi_chart hU (hE.trans (Finset.card_le_card hEE)) (hEE he))
    (Finset.coe_subset.2 hEE) he
  lam_nonneg _ _ := UnboundedCuspTheory.lam_nonneg _ _
  lam_cont E hE v hv := by
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨P, hP, hPv⟩ := (chi_chart hU hE he).exists_univ (UnboundedCuspTheory.isPathConnected_compl E.finite_toSet) hv
    have := (hP.lam_cont E.finite_toSet.isClosed.isOpen_compl (mem_ball_self one_pos)).1
    rw [hPv] at this; exact this.continuousWithinAt
  isometry E e hE he t ht ht0 := by
    rw [(chi_chart hU hE he).lam_mul E.finite_toSet.isClosed ht ht0, one_div ‖t‖, Real.log_inv]
  area E hE := hU.area E (nontriv hE)

lemma cuspTheory_R {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : (cuspTheory hU).R E e = UnboundedCuspTheory.rad E e :=
  ((chi_chart hU hE he).rad_eq he).symm

lemma cuspTheory_cost {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (hEE : E ⊆ E') :
    (cuspTheory hU).cost E E' e = UnboundedCuspTheory.cost E E' e := by
  rw [CuspTheory.cost, UnboundedCuspTheory.cost, cuspTheory_R hU hE he, cuspTheory_R hU (hE.trans (Finset.card_le_card hEE)) (hEE he)]

lemma coe_preim (c : ℂ) (E : Finset ℂ) : (preim c E : Set ℂ) = UnboundedCuspTheory.pre c E := by
  ext z; rw [Finset.mem_coe, mem_preim]; rfl

lemma card_preim {c : ℂ} {E : Finset ℂ} (hE : 2≤E.card) : 2≤(preim c E).card := by
  classical
  have hsurj : (preim c E).image (f c)=E := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact mem_preim.1 hz
    · intro hw
      obtain ⟨z,hz⟩ := criticalIter_surjective Deg.d (by have := Deg.hd;omega) c w
      exact ⟨z,mem_preim.2 (by rw [show f c z=w from hz];exact hw),hz⟩
  calc
    2≤E.card := hE
    _=( (preim c E).image (f c)).card := congrArg Finset.card hsurj.symm
    _≤_ := Finset.card_image_le
end bridge
section bridge
open UnboundedCuspTheory (Uniformization CuspChart)

lemma sum_range_zmod {p : ℕ} [NeZero p] (F : ZMod p → ℝ) : ∑ i ∈ Finset.range p, F (i : ZMod p) = ∑ i, F i := by
  rw [Finset.sum_range fun k : ℕ => F (k : ZMod p)]
  refine Fintype.sum_bijective (fun k : Fin p => ((k : ℕ) : ZMod p)) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at h
  exact Fin.ext h

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

lemma coe_orb : (UnboundedCuspTheory.orb p (fun i => B.b i) : Set ℂ) = pts B := by
  ext z
  simp only [UnboundedCuspTheory.orb, Finset.coe_image, Finset.coe_range, pts]
  constructor
  · rintro ⟨i, -, rfl⟩; exact mem_range_self _
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, ZMod.val_lt i, by simp⟩

/-- The hypotheses of [Jas26d, Section 3] for the cycle and the one added point `V = {c}`. -/
lemma added_c (hp : 2 ≤ p) (h0 : B.mult ≠ 0) (hc : c ∉ pts B) : UnboundedCuspTheory.Added c (fun i => B.b i) (pts B) {c} where
  fin := pts_finite B
  nontriv := by rw [← coe_bfin]; exact nontriv (by rw [card_bfin]; exact hp)
  finV := finite_singleton c
  disj := disjoint_singleton_right.2 hc
  cycle i := mem_range_self _
  image := by
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨i + 1, B.step i⟩
  crit := Or.inr rfl

/-- (2.3) and (2.4): the sum of the costs of `c` and of the full preimage. -/
lemma cost_sum (hU : Uniformization) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p) (K : ℝ), 2 ≤ p →
    B.mult ≠ 0 → 1 ≤ K → RatioLe B K → c ∉ pts B ∧
    ∑ i, (UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B.b i) + UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B.b i)) ≤
      Real.log ‖B.mult‖ + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂ := by
  obtain ⟨C₂, hC₂, h24⟩ := UnboundedCuspTheory.lemma_2_4_b hU
  refine ⟨C₂, hC₂, fun c p _ B K hp h0 hK ⟨i₀, k₀, hne, hlow, hk⟩ => ?_⟩
  have hb0 := B.b_ne h0
  set B' := B.shift i₀
  have hB' : ∀ i, B'.b i = B.b (i + i₀) := fun i => rfl
  have hpts : pts B' = pts B := B.shift_range i₀
  have hm' : B'.mult = B.mult := B.shift_mult i₀
  have hC := seq_cycle B'
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Ico 1 p) (fun j : ℕ => ‖B'.b j‖) ⟨1, by simp; omega⟩
  rw [Finset.mem_Ico] at hj
  have h00 : B'.b ((0 : ℕ) : ZMod p) = B.b i₀ := by rw [hB']; simp
  have hmod : UnboundedCuspTheory.Moduli p (fun i => B'.b i) ‖B'.b j‖ :=
    ⟨by simp only [h00]; exact hb0 _, fun i => by simp only [h00]; exact hlow _, ⟨j, by omega, hj.2, rfl⟩,
      fun i h1 h2 => hmin i (by rw [Finset.mem_Ico]; omega)⟩
  have hr : ‖B'.b j‖ ≤ K * ‖B.b i₀‖ := by
    refine le_trans ?_ hk
    have e1 : (k₀ - i₀).val < p := ZMod.val_lt _
    have e2 : (k₀ - i₀).val ≠ 0 := fun h => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
    have := hmin (k₀ - i₀).val (by rw [Finset.mem_Ico]; omega)
    simpa [hB'] using this
  have hr0 : 0 < ‖B.b i₀‖ := norm_pos_iff.2 (hb0 _)
  have hlog : Real.log (‖B'.b j‖ / ‖B.b i₀‖) ≤ Real.log K := by
    refine Real.log_le_log (div_pos (norm_pos_iff.2 (B'.b_ne (by rwa [hm']) _)) hr0) ?_
    rwa [div_le_iff₀ hr0]
  have hcB : c ∉ pts B := by
    have := (UnboundedCuspTheory.lemma_2_4_b_sets hC hmod).1
    rwa [← Finset.mem_coe, coe_orb, hpts] at this
  refine ⟨hcB, ?_⟩
  have h1 := (h24 c p _ _ hC hp hmod).1
  have h2 := (UnboundedCuspTheory.lemma_2_4_a hU hC (fun i => B'.b_ne (by rwa [hm']) _) (added_c B' hp (by rwa [hm']) (by rwa [hpts]))).2.2.2
  rw [seq_mult, hm', hpts] at h2
  rw [coe_orb, hpts] at h1
  simp only [h00] at h1
  have s1 := sum_range_zmod (p := p) fun i => UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B'.b i)
  have s2 := sum_range_zmod (p := p) fun i => UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B'.b i)
  rw [s1] at h1 h2
  rw [s2] at h2
  have t1 : ∑ i, UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B'.b i) = ∑ i, UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B.b i) :=
    _root_.Equiv.sum_comp (_root_.Equiv.addRight i₀) fun i => UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B.b i)
  have t2 : ∑ i, UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B'.b i) =
      ∑ i, UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B.b i) :=
    _root_.Equiv.sum_comp (_root_.Equiv.addRight i₀) fun i => UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B.b i)
  rw [t1] at h1 h2
  rw [t2] at h2
  rw [Finset.sum_add_distrib, h2]
  have hdp : (0:ℝ)≤Deg.d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hdp]

end one

lemma abs_log_le {x : ℝ} (h : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 2 * |x - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hx : 0 < x := by linarith
  have h3 := Real.log_le_sub_one_of_pos hx
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h4
  have h5 : x⁻¹ - 1 ≤ 2 * |x - 1| := by
    have e1 : x⁻¹ - 1 = (1 - x) / x := by field_simp
    rw [e1, div_le_iff₀ hx]
    have e2 : 1 - x ≤ |x - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    have e3 := abs_nonneg (x - 1)
    nlinarith
  have h6 := le_abs_self (x - 1)
  exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg (x - 1)]⟩

/-- **Sections 2 and 3 of [Jas26d], in the form used here**, from `UnboundedCuspTheory.Uniformization`. -/
theorem cuspLemmas (hU : Uniformization) : CuspLemmas (cuspTheory hU) := by
  classical
  have hsum1 : ∀ {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p), 2 ≤ p →
      ∑ i, ((cuspTheory hU).cost (bfin B) (insert c (bfin B)) (B.b i) +
        (cuspTheory hU).cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) =
      ∑ i, (UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B.b i) + UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B.b i)) :=
    fun {c p} _ B hp => Finset.sum_congr rfl fun i _ => by
      have h1 : 2 ≤ (bfin B).card := by rw [card_bfin]; exact hp
      have h2 : B.b i ∈ bfin B := (mem_bfin B).2 (mem_range_self i)
      have h3 : bfin B ⊆ preim c (insert c (bfin B)) := fun z hz => by
        rw [mem_preim]
        obtain ⟨k, rfl⟩ := (mem_bfin B).1 hz
        exact Finset.mem_insert_of_mem ((mem_bfin B).2 ⟨k + 1, B.step k⟩)
      rw [cuspTheory_cost hU h1 h2 (Finset.subset_insert _ _), cuspTheory_cost hU h1 h2 h3, coe_preim, Finset.coe_insert,
        coe_bfin, union_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨max UnboundedCuspTheory.C₀ 1, UnboundedCuspTheory.u₀, le_max_right _ _, ?_, ?_, fun E e hE he => ?_⟩
    · exact UnboundedCuspTheory.u₀_pos hU
    · exact (UnboundedCuspTheory.u₀_le hU).trans_lt (by norm_num)
    · have h := chi_chart hU hE he
      obtain ⟨h1, h2⟩ := UnboundedCuspTheory.lemma_2_1_a hU E.finite_toSet (nontriv hE) he
      obtain ⟨h3, h4⟩ := h.lemma_2_1_b hU E.finite_toSet (nontriv hE) he
      rw [cuspTheory_R hU hE he]
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (UnboundedCuspTheory.spacing_nonneg _ _)), h3, h4⟩
  · obtain ⟨C₁, hC₁, h⟩ := UnboundedCuspTheory.lemma_2_2_b hU
    refine ⟨max C₁ (Real.log UnboundedCuspTheory.C₀), hC₁.trans (le_max_left _ _), fun E v e' hE hv he' hmin => ⟨?_, ?_⟩⟩
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) ((h E (nontriv hE) v hv e' he' hmin).trans (le_max_left _ _))
      rw [cuspTheory_cost hU hE (Finset.mem_of_mem_erase he) (Finset.subset_insert _ _), Finset.coe_insert]
    · rw [cuspTheory_cost hU hE he' (Finset.subset_insert _ _), Finset.coe_insert]
      refine (UnboundedCuspTheory.lemma_2_2_c hU E.finite_toSet (nontriv hE) he' (by exact_mod_cast hv)).trans ?_
      refine add_le_add ?_ (le_max_right _ _)
      change Real.log (max 1 (esp E e' / ‖v-e'‖)) ≤ max 0 (Real.log (esp E e' / ‖v-e'‖))
      by_cases hq : 1≤esp E e' / ‖v-e'‖
      · rw [max_eq_right hq];exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge hq),Real.log_one];exact le_max_left _ _
  · intro a ha ha1
    obtain ⟨C, k, h1, h2, h3⟩ := UnboundedCuspTheory.lemma_2_3 hU ha ha1
    exact ⟨C, k, h1, h2, fun E e hE he t ht => h3 E E.finite_toSet (nontriv hE) e he _ (chi_chart hU hE he) t ht⟩
  · intro c E hE hc z hz hzE
    have h1 : z ∈ preim c E := mem_preim.2 hzE
    rw [cuspTheory_R hU (card_preim hE) h1, cuspTheory_R hU hE hzE, coe_preim]
    obtain ⟨ζ, -, -, h2⟩ := UnboundedCuspTheory.covering_step (F := (E : Set ℂ)) (by exact_mod_cast hc) hz (by exact_mod_cast hzE)
      (by rw [← coe_preim]; exact chi_chart hU (card_preim hE) h1) (chi_chart hU hE hzE)
    exact h2
  · intro c E hE hc
    have h1 : (0 : ℂ) ∈ preim c E := mem_preim.2 (by simpa [f,UnboundedCuspTheory.P,criticalIter,zero_pow (by have := Deg.hd;omega : Deg.d≠0)] using hc)
    rw [cuspTheory_R hU (card_preim hE) h1, cuspTheory_R hU hE hc, coe_preim]
    exact UnboundedCuspTheory.rad_critical (by exact_mod_cast hc) (by rw [← coe_preim]; exact chi_chart hU (card_preim hE) h1) (chi_chart hU hE hc)
  · obtain ⟨C₂, -, h⟩ := cost_sum hU
    exact ⟨C₂, fun c p _ B K hp h0 hK hL => by rw [hsum1 B hp]; exact (h c p B K hp h0 hK hL).2⟩
  · intro K hK
    obtain ⟨C₂, hC₂, h⟩ := cost_sum hU
    obtain ⟨ρ₀, C, h1, h2, h3, h25⟩ := UnboundedCuspTheory.lemma_2_5 hU (S := Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂) (by
      have := Real.log_nonneg hK
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity)
    refine ⟨ρ₀, C, h1, h2, h3, fun c p _ B hp h0 hm hL => ?_⟩
    obtain ⟨hcB, hS⟩ := h c p B K hp h0 hK hL
    have hS' := hS.trans (show _ ≤ Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂ by
      have := Real.log_le_log (norm_pos_iff.2 h0) hm; linarith)
    rw [← sum_range_zmod fun i => UnboundedCuspTheory.cost (pts B) (pts B ∪ {c}) (B.b i) +
      UnboundedCuspTheory.cost (pts B) (UnboundedCuspTheory.pre c (pts B ∪ {c})) (B.b i)] at hS'
    have hcard : 2 ≤ (bfin B).card := by rw [card_bfin]; exact hp
    have key := h25 c p (fun i => B.b i) (pts B) {c} (chi (bfin B)) (seq_cycle B) (fun i => B.b_ne h0 _)
      (added_c B hp h0 hcB) (fun i => by rw [← coe_bfin]; exact chi_chart hU hcard ((mem_bfin B).2 (mem_range_self _))) hS'
    have hcast : ∀ m l : ℕ, B.b ((m + l : ℕ) : ZMod p) = pt B (m + l) := fun m l => rfl
    refine ⟨fun m l hl1 hl2 => (key m l hl1 hl2).1.inj, fun m l hl1 hl2 z hz => ⟨(key m l hl1 hl2).1.maps' hz,
      (key m l hl1 hl2).1.bound z hz⟩, fun m l hl1 hl2 => ?_⟩
    obtain ⟨J, hJ, hJb, hJi⟩ := (key m l hl1 hl2).2
    exact ⟨J, hJ.diff, hJ.inj, hJb, fun w hw => ⟨hJi w hw, hJ.maps' hw, hJ.bound w hw⟩⟩
  · intro ε hε
    obtain ⟨a, h1, h2, h3⟩ := UnboundedCuspTheory.prop_3_2_quant hU hε
    refine ⟨a, h1, h2, fun E S v hE hS hv hun => ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) (h3 E S (nontriv hE) hS v hv fun e he q hq t ht hqt => ?_)
    · rw [cuspTheory_cost hU hE (hS he) (Finset.subset_insert _ _), Finset.coe_insert]
    · -- charts agree up to a rotation
      have hc := chi_chart hU hE (hS he)
      obtain ⟨F, -, -, -, hF, -, hF1, -⟩ := hc.compare (by exact_mod_cast hS he) hq.diff hq.zero hq.maps
      have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball h2.le ht
      exact hun e he (F t) ((hF1 t ht1).trans_lt (mem_ball_zero_iff.1 ht)) ((hF t ht1).trans hqt)
  · intro h ε hh hh1 hε
    obtain ⟨δ, hδ, key⟩ := UnboundedCuspTheory.prop_3_4_quant hU hh hh1 hε
    refine ⟨min (1 / 2) (δ / 2), by positivity, fun c p _ B E E' hp hm hBE hEE hc hE' hcost => ?_⟩
    have m1 : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    have m2 : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have h0 : B.mult ≠ 0 := fun h => by rw [h] at hm; norm_num at hm
    have hE2 : 2 ≤ E.card := hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card hBE))
    have hun : (E : Set ℂ) ∪ ((E' : Set ℂ) \ E) = E' := union_sdiff_cancel (by exact_mod_cast hEE)
    have hbE : ∀ i, B.b i ∈ E := fun i => hBE ((mem_bfin B).2 (mem_range_self i))
    have hadd : UnboundedCuspTheory.Added c (fun i => B.b i) (E : Set ℂ) ((E' : Set ℂ) \ E) :=
      ⟨E.finite_toSet, nontriv hE2, E'.finite_toSet.sdiff, disjoint_sdiff_right, fun i => hbE _,
        fun z hz => by rw [hun]; exact hE' z hz, by rw [hun]; exact hc⟩
    have hk := (key c p (fun i => B.b i) E ((E' : Set ℂ) \ E) (chi E) (seq_cycle B) (fun i => B.b_ne h0 _) hadd
      (fun i => chi_chart hU hE2 (hbE _)) (by
        rw [hun, sum_range_zmod fun i => UnboundedCuspTheory.cost (E : Set ℂ) E' (B.b i)]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (cuspTheory_cost hU hE2 (hbE i) hEE).symm)) ?_
        linarith) (by
        rw [seq_mult]
        have := abs_log_le (hm.le.trans m1)
        linarith)).2
    intro m l hl1 hl2
    have := hk m l hl1 hl2
    rwa [seq_mult] at this


end bridge
theorem actual_cuspLemmas :
    CuspLemmas (cuspTheory GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization) :=
  cuspLemmas GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization
end GeneralMultibrot.UnboundedA2
