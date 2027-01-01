module

public import GeneralMultibrot.PlanarTopologyFacts
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! Actual separation constancy for compact moving graphs. Adapted from
KaarelKurik/mandelbrot-mlc MLC/Pseudo.lean §14, pinned Apache2 commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296. The needed Borsuk/Eilenberg
criterion is the vendored pinned and kernel-checked TauCeti theorem, not
an extra axiom. This statement is independent of polynomial degree. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.MovingGraphSeparation

/-- `g` has a continuous logarithm on `𝒢`, compatible with the identifications `r`. -/
def HasLog {𝒢 : Type*} [TopologicalSpace 𝒢] (r : 𝒢 → 𝒢 → Prop) (g : 𝒢 → ℂ) : Prop :=
  ∃ ℓ : 𝒢 → ℂ, Continuous ℓ ∧ (∀ x y, r x y → ℓ x = ℓ y) ∧ ∀ x, exp (ℓ x) = g x

/-- Homotopy invariance of the existence of a logarithm. -/
lemma hasLog_const {P 𝒢 : Type*} [TopologicalSpace P] [PreconnectedSpace P] [TopologicalSpace 𝒢] [CompactSpace 𝒢] {r : 𝒢 → 𝒢 → Prop} {q : P × 𝒢 → ℂ} (hq : Continuous q)
    (h0 : ∀ x, q x ≠ 0) (hr : ∀ s x y, r x y → q (s, x) = q (s, y)) {s₀ s : P} (h : HasLog r fun x => q (s₀, x)) : HasLog r fun x => q (s, x) := by
  have near : ∀ s₁, ∀ᶠ s₂ in 𝓝 s₁, ∀ x, ‖q (s₂, x) / q (s₁, x) - 1‖ < 1 := fun s₁ => by
    have hc : Continuous fun y : P × 𝒢 => ‖q (y.1, y.2) / q (s₁, y.2) - 1‖ :=
      ((hq.div (hq.comp (by fun_prop : Continuous fun y : P × 𝒢 => (s₁, y.2))) fun y => h0 _).sub continuous_const).norm
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s₁) (K := (univ : Set 𝒢)) (P := fun s₂ x => ‖q (s₂, x) / q (s₁, x) - 1‖ < 1) (fun x _ => by
      refine (hc.tendsto (s₁, x)).eventually (gt_mem_nhds ?_)
      simp only [div_self (h0 _), sub_self, norm_zero]; exact one_pos)
    filter_upwards [this] with s₂ h2 x using h2 x (mem_univ x)
  have step : ∀ s₁ s₂, (∀ x, ‖q (s₂, x) / q (s₁, x) - 1‖ < 1) → ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → ∀ u v, (σ = 1 → u = s₁ ∧ v = s₂) → (σ = -1 → u = s₂ ∧ v = s₁) →
      HasLog r (fun x => q (u, x)) → HasLog r fun x => q (v, x) := by
    rintro s₁ s₂ h1 σ hσ u v e1 e2 ⟨ℓ, l1, l2, l3⟩
    have hsl : ∀ x, q (s₂, x) / q (s₁, x) ∈ slitPlane := fun x => by
      have hh := Complex.mem_slitPlane_of_norm_lt_one (h1 x)
      convert hh using 1; ring
    refine ⟨fun x => ℓ x + σ * log (q (s₂, x) / q (s₁, x)), l1.add (continuous_const.mul (Continuous.clog ?_ hsl)), fun x y hxy => ?_, fun x => ?_⟩
    · exact (hq.comp (by fun_prop)).div (hq.comp (by fun_prop)) fun y => h0 _
    · simp only [l2 x y hxy, hr _ x y hxy]
    · rw [exp_add, l3]
      have hne := div_ne_zero (h0 (s₂, x)) (h0 (s₁, x))
      rcases hσ with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := e1 rfl
        rw [one_mul, exp_log hne, mul_div_cancel₀ _ (h0 _)]
      · obtain ⟨rfl, rfl⟩ := e2 rfl
        rw [neg_one_mul, exp_neg, exp_log hne, inv_div, mul_div_cancel₀ _ (h0 _)]
  have hclopen : IsClopen {s | HasLog r fun x => q (s, x)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s₁ h1
      filter_upwards [near s₁] with s₂ h2 h3
      exact h1 (step s₁ s₂ h2 (-1) (Or.inr rfl) s₂ s₁ (fun h => by norm_num at h) (fun _ => ⟨rfl, rfl⟩) h3)
    · rw [isOpen_iff_mem_nhds]
      intro s₁ h1
      filter_upwards [near s₁] with s₂ h2
      exact step s₁ s₂ h2 1 (Or.inl rfl) s₁ s₂ (fun _ => ⟨rfl, rfl⟩) (fun h => by norm_num at h) h1
  have h1 : s ∈ {s | HasLog r fun x => q (s, x)} := by rw [hclopen.eq_univ ⟨s₀, h⟩]; exact mem_univ s
  exact h1

section Sep
variable {𝒢 : Type*} [TopologicalSpace 𝒢] [CompactSpace 𝒢] {φ : 𝒢 → ℂ}

lemma closure_comp {G : Set ℂ} (hG : IsClosed G) (u : ℂ) : closure (connectedComponentIn Gᶜ u) ⊆ connectedComponentIn Gᶜ u ∪ G := fun x hx => by
  by_contra h
  rw [mem_union, not_or] at h
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ (hG.isOpen_compl.connectedComponentIn (x := x)) (mem_connectedComponentIn h.2)
  refine h.1 ?_
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]; exact mem_connectedComponentIn h.2

/-- If a path avoids the graph, the function `(w - u)/(w - v)` of its endpoints has a logarithm on the graph. -/
lemma log_of_same (hφ : Continuous φ) {u v : ℂ} (h : v ∈ connectedComponentIn (range φ)ᶜ u) :
    HasLog (fun x y => φ x = φ y) fun x => (φ x - u) / (φ x - v) :=
  let ⟨l, l1, l2⟩ := TauCeti.hasContinuousLogOn_iff.1 (TauCeti.hasContinuousLogOn_sub_div_sub (isCompact_range hφ).isClosed h)
  ⟨l ∘ φ, l1.comp_continuous hφ mem_range_self, fun _ _ e => congrArg l e, fun x => l2 _ (mem_range_self x)⟩

/-- **Eilenberg's criterion** (Tau Ceti), for a graph with identifications: a logarithm of `(w - u)/(w - v)` joins `u` and `v` in the complement. -/
lemma same_of_log (hφ : Continuous φ) {u v : ℂ} (h : HasLog (fun x y => φ x = φ y) fun x => (φ x - u) / (φ x - v)) :
    v ∈ connectedComponentIn (range φ)ᶜ u := by
  obtain ⟨ℓ, l1, l2, l3⟩ := h
  have hGc := isCompact_range hφ
  have hG := hGc.isClosed
  -- descend to the image and extend to the plane
  have : CompactSpace (range φ) := isCompact_iff_compactSpace.1 hGc
  let F : C(𝒢, range φ) := ⟨rangeFactorization φ, hφ.subtype_mk _⟩
  have hquot : Topology.IsQuotientMap F := Topology.IsQuotientMap.of_surjective_continuous rangeFactorization_surjective F.continuous
  have hF : ∀ x y, F x = F y → (⟨ℓ, l1⟩ : C(𝒢, ℂ)) x = (⟨ℓ, l1⟩ : C(𝒢, ℂ)) y := fun x y hxy => l2 x y (congrArg Subtype.val hxy)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : C(range φ, ℂ), ∀ x, L₀ (F x) = ℓ x :=
    ⟨hquot.lift ⟨ℓ, l1⟩ hF, fun x => congrArg (fun k : C(𝒢, ℂ) => k x) (hquot.lift_comp ⟨ℓ, l1⟩ hF)⟩
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hG L₀
  have hLφ : ∀ x, L (φ x) = ℓ x := fun x => by
    rw [← hL₀ x, ← hL]; rfl
  exact TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn hG hGc.isBounded (TauCeti.hasContinuousLogOn_iff.2 ⟨L, L.continuous.continuousOn, by rintro _ ⟨x, rfl⟩; rw [hLφ, l3]⟩)

/-- **Separation by a moving graph is constant**: if a compact graph moves continuously, with constant identifications, and the points `u`, `v` move continuously without meeting it, then they are separated
by the graph at all parameters of a connected space or at none. This replaces "faces correspond if their boundaries do" and the last connectedness argument of Appendix A.4. -/
theorem separated_const {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {Φ : P × 𝒢 → ℂ} (hΦ : Continuous Φ) (hrel : ∀ s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y))
    {u v : P → ℂ} (hu : Continuous u) (hv : Continuous v) (hu' : ∀ s x, Φ (s, x) ≠ u s) (hv' : ∀ s x, Φ (s, x) ≠ v s) {s₀ : P}
    (h : v s₀ ∉ connectedComponentIn (range fun x => Φ (s₀, x))ᶜ (u s₀)) (s : P) : v s ∉ connectedComponentIn (range fun x => Φ (s, x))ᶜ (u s) := fun hs => by
  have hφ : ∀ s, Continuous fun x => Φ (s, x) := fun s => hΦ.comp (by fun_prop)
  obtain ⟨ℓ, l1, l2, l3⟩ := log_of_same (hφ s) hs
  obtain ⟨ℓ', l1', l2', l3'⟩ := hasLog_const (r := fun x y => Φ (s, x) = Φ (s, y)) (q := fun x => (Φ x - u x.1) / (Φ x - v x.1)) (s₀ := s) (s := s₀)
    ((hΦ.sub (hu.comp continuous_fst)).div (hΦ.sub (hv.comp continuous_fst)) fun x => sub_ne_zero.2 (hv' _ _))
    (fun x => div_ne_zero (sub_ne_zero.2 (hu' _ _)) (sub_ne_zero.2 (hv' _ _))) (fun s' x y hxy => by simp only [hrel s s' x y hxy]) ⟨ℓ, l1, l2, l3⟩
  exact h (same_of_log (hφ s₀) ⟨ℓ', l1', fun x y hxy => l2' x y (hrel s₀ s x y hxy), l3'⟩)

end Sep

end GeneralMultibrot.MovingGraphSeparation
