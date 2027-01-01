/- General-degree simple-root continuation, adaptation of Kurik Sibling20 Part A (Apache-2.0). -/
module
public import GeneralMultibrot.FiniteRootSheets
public import GeneralMultibrot.SatelliteTwoCoordsRoot
public import GeneralMultibrot.UnboundedSibling19Final
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling20
open UnboundedNearRoot (f)
open UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot
variable [Deg:CuspDegree]
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
lemma near_root {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree ≠ 0) (z : ℂ) :
    ∃ a, p.IsRoot a ∧ ‖z - a‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hc : p.roots.card = p.natDegree := hs.natDegree_eq_card_roots.symm
  have he : p.eval z = (p.roots.map fun a => z - a).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hp]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
  have hn : (‖p.eval z‖) = (p.roots.map fun a => ‖z - a‖).prod := by
    rw [he]
    simp
  by_contra! hcon
  have hne : p.roots ≠ 0 := fun h => hd (by rw [← hc, h]; rfl)
  -- the root with the least distance
  obtain ⟨a, ha, hmin⟩ := p.roots.toFinset.exists_min_image (fun a => ‖z - a‖) (by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩)
  have h1 := hcon a (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha))
  have h2 : ‖z - a‖ ^ p.natDegree ≤ (p.roots.map fun a => ‖z - a‖).prod := by
    rw [← hc, ← Multiset.card_map (fun a => ‖z - a‖) p.roots]
    have : ∀ s : Multiset ℝ, (∀ x ∈ s, ‖z - a‖ ≤ x) → ‖z - a‖ ^ s.card ≤ s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons b s ih =>
        intro h
        rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
        exact mul_le_mul (h b (Multiset.mem_cons_self _ _)) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (by positivity)
          ((norm_nonneg _).trans (h b (Multiset.mem_cons_self _ _)))
    refine this _ fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    exact hmin b (Multiset.mem_toFinset.2 hb)
  rw [hn] at h1; linarith

/-- the solutions `y` of `f_{c(w)}^m(y) = t(w)` -/
def Sol {Pm : Type*} [TopologicalSpace Pm] (c t : Pm → ℂ) (m : ℕ) (w : Pm) : Set ℂ := {y | (f (c w))^[m] y = t w}

lemma itP_monic (c : ℂ) {m : ℕ} : (SatelliteTwoCoords.itP c m).Monic := by
  induction m with
  | zero => simp [SatelliteTwoCoords.itP,PolynomialCovering.iteratedPolynomial]
  | succ m ih =>
    rw [SatelliteTwoCoords.itP_succ]
    refine (ih.pow Deg.d).add_of_left (Polynomial.degree_C_le.trans_lt ?_)
    rw [Polynomial.degree_eq_natDegree (ih.pow Deg.d).ne_zero, Polynomial.natDegree_pow, SatelliteTwoCoords.itP_natDegree]
    have hd:0<Deg.d:=by have:=Deg.hd;omega
    exact_mod_cast (Nat.mul_pos hd (Nat.pow_pos hd) : 0 < Deg.d * Deg.d ^ m)

/-- the polynomial `f_c^m - t` -/
noncomputable def Q (c t : ℂ) (m : ℕ) : Polynomial ℂ := SatelliteTwoCoords.itP c m - Polynomial.C t

lemma Q_eval (c t : ℂ) (m : ℕ) (y : ℂ) : (Q c t m).eval y = (f c)^[m] y - t := by simp [Q, SatelliteTwoCoords.itP_eval]

lemma Q_deg (c t : ℂ) (m : ℕ) : (Q c t m).natDegree = Deg.d ^ m := by rw [Q, Polynomial.natDegree_sub_C, SatelliteTwoCoords.itP_natDegree]

lemma Q_monic (c t : ℂ) (m : ℕ) : (Q c t m).Monic := by
  refine (itP_monic c).sub_of_left (Polynomial.degree_C_le.trans_lt ?_)
  rw [Polynomial.degree_eq_natDegree (itP_monic c).ne_zero, SatelliteTwoCoords.itP_natDegree]
  have hd:0<Deg.d:=by have:=Deg.hd;omega
  exact_mod_cast (Nat.pow_pos hd : 0 < Deg.d ^ m)

lemma Q_root {c t : ℂ} {m : ℕ} {y : ℂ} : y ∈ (Q c t m).roots ↔ (f c)^[m] y = t := by
  rw [Polynomial.mem_roots (Q_monic c t m).ne_zero, Polynomial.IsRoot, Q_eval, sub_eq_zero]

lemma Q_card {c t : ℂ} {m : ℕ} (h : ∀ y, (f c)^[m] y = t → deriv (f c)^[m] y ≠ 0) : (Q c t m).roots.toFinset.card = Deg.d ^ m := by
  have h0 := (Q_monic c t m).ne_zero
  have hnd : (Q c t m).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra! hlt
    rw [Polynomial.count_roots] at hlt
    obtain ⟨h2, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot h0).1 hlt
    refine h a (Q_root.1 ((Polynomial.mem_roots h0).2 h2)) ?_
    have h3 : (fun y => (Q c t m).eval y) = fun y => (f c)^[m] y - t := funext fun y => Q_eval c t m y
    have h4 := (Q c t m).hasDerivAt a
    rw [h3] at h4
    have h5 := (h4.add_const t).deriv
    simp only [sub_add_cancel] at h5
    rw [show deriv (f c)^[m] a = deriv (fun y => (f c)^[m] y) a from rfl, h5]; exact h1
  rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Q_deg]

lemma cont_it {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c : Pm → ℂ} (hc : ContinuousOn c D) (m : ℕ) (y : ℂ) : ContinuousOn (fun w => (f (c w))^[m] y) D :=
  (continuous_orbitPoint_joint Deg.d m).comp_continuousOn (f := fun w => (c w, y)) (hc.prodMk continuousOn_const)

lemma near_sol {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c t : Pm → ℂ} (hD : IsOpen D) (hc : ContinuousOn c D) (ht : ContinuousOn t D) (m : ℕ) {x : Pm} (hx : x ∈ D)
    {a : ℂ} (ha : a ∈ Sol c t m x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 x, ∃ y ∈ Sol c t m w, ‖y - a‖ < ε := by
  have h1 : ContinuousAt (fun w => (f (c w))^[m] a - t w) x := ((cont_it hc m a).sub ht).continuousAt (hD.mem_nhds hx)
  have h2 : (f (c x))^[m] a - t x = 0 := sub_eq_zero.2 ha
  have h3 : ∀ᶠ w in 𝓝 x, ‖(f (c w))^[m] a - t w‖ < ε ^ Deg.d ^ m := by
    refine h1.norm.eventually_lt continuousAt_const ?_
    rw [h2, norm_zero]; positivity
  filter_upwards [h3] with w hw
  have hd:0<Deg.d:=by have:=Deg.hd;omega
  obtain ⟨y, hy, hy2⟩ := near_root (Q_monic (c w) (t w) m) (by rw [Q_deg];exact (Nat.pow_pos hd).ne') a
  rw [Q_deg, Q_eval] at hy2
  refine ⟨y, by rw [Polynomial.IsRoot, Q_eval, sub_eq_zero] at hy; exact hy, ?_⟩
  rw [norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ _ hε.le (hy2.trans_lt hw)

/-- The solutions form a finite set that depends continuously on the parameter, if all of them are simple. -/
theorem sheets {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c t : Pm → ℂ} (hD : IsOpen D) (hc : ContinuousOn c D) (ht : ContinuousOn t D) (m : ℕ)
    (hs : ∀ w ∈ D, ∀ y, (f (c w))^[m] y = t w → deriv (f (c w))^[m] y ≠ 0) : FiniteRootSheets.Sheets D (Deg.d ^ m) (Sol c t m) := by
  classical
  intro x hx
  have hcard := Q_card (hs x hx)
  set e := (Q (c x) (t x) m).roots.toFinset.equivFinOfCardEq hcard
  set a : Fin (Deg.d ^ m) → ℂ := fun i => (e.symm i : ℂ) with ha
  have hainj : Injective a := Subtype.val_injective.comp e.symm.injective
  have hamem : ∀ i, a i ∈ Sol c t m x := fun i => Q_root.1 (Multiset.mem_toFinset.1 (e.symm i).2)
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ i j, i ≠ j → 2 * ε ≤ ‖a i - a j‖ := by
    have h1 : ∀ p : Fin (Deg.d ^ m) × Fin (Deg.d ^ m), ∃ ε > 0, p.1 ≠ p.2 → 2 * ε ≤ ‖a p.1 - a p.2‖ := fun p => by
      by_cases h : p.1 = p.2
      · exact ⟨1, one_pos, fun h' => absurd h h'⟩
      · exact ⟨‖a p.1 - a p.2‖ / 2, half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hainj.ne h))), fun _ => by linarith⟩
    choose ε h2 h3 using h1
    have hne : (Finset.univ : Finset (Fin (Deg.d ^ m) × Fin (Deg.d ^ m))).Nonempty := ⟨(⟨0, Nat.pow_pos (by have:=Deg.hd;omega)⟩, ⟨0, Nat.pow_pos (by have:=Deg.hd;omega)⟩), Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff _).2 fun p _ => h2 p, fun i j hij => ?_⟩
    have := Finset.inf'_le ε (Finset.mem_univ (i, j))
    linarith [h3 (i, j) hij]
  have h1 : ∀ᶠ w in 𝓝 x, ∀ i, ∃ y ∈ Sol c t m w, ‖y - a i‖ < ε := eventually_all.2 fun i => near_sol hD hc ht m hx (hamem i) hε
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (h1.and (hD.mem_nhds hx))
  set u : Fin (Deg.d ^ m) → Pm → ℂ := fun i w => if h : ∃ y ∈ Sol c t m w, ‖y - a i‖ < ε then h.choose else 0 with hu
  have hu1 : ∀ w ∈ U, ∀ i, u i w ∈ Sol c t m w ∧ ‖u i w - a i‖ < ε := fun w hw i => by
    have h := (hU hw).1 i
    simp only [hu, h, dite_true]; exact h.choose_spec
  have hsame : ∀ i j (y : ℂ), ‖y - a i‖ < ε → ‖y - a j‖ < ε → i = j := fun i j y h2 h3 => by
    by_contra hij
    have h4 := hsep i j hij
    have h5 := norm_sub_le (y - a j) (y - a i)
    rw [show y - a j - (y - a i) = a i - a j by ring] at h5; linarith
  have hinj : ∀ w ∈ U, ∀ i j, u i w = u j w → i = j := fun w hw i j hij =>
    hsame i j (u i w) (hu1 w hw i).2 (by rw [hij]; exact (hu1 w hw j).2)
  have hrange : ∀ w ∈ U, Sol c t m w = range fun i => u i w := fun w hw => by
    have h2 : Finset.univ.image (fun i => u i w) ⊆ (Q (c w) (t w) m).roots.toFinset := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Multiset.mem_toFinset.2 (Q_root.2 (hu1 w hw i).1)
    have h3 : (Finset.univ.image fun i => u i w).card = Deg.d ^ m := by
      rw [Finset.card_image_of_injective _ fun i j h => hinj w hw i j h, Finset.card_univ, Fintype.card_fin]
    have h4 := Finset.eq_of_subset_of_card_le h2 (by rw [h3, Q_card (hs w (hU hw).2)])
    ext y
    constructor
    · intro hy
      have : y ∈ (Q (c w) (t w) m).roots.toFinset := Multiset.mem_toFinset.2 (Q_root.2 hy)
      rw [← h4] at this
      obtain ⟨i, -, h⟩ := Finset.mem_image.1 this
      exact ⟨i, h⟩
    · rintro ⟨i, rfl⟩; exact (hu1 w hw i).1
  refine ⟨U, u, hUo, hxU, fun w hw => (hU hw).2, fun i w hw => ContinuousAt.continuousWithinAt ?_, hrange, hinj⟩
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have h2 := hu1 w hw i
  filter_upwards [near_sol hD hc ht m (hU hw).2 h2.1 (ε := min δ (ε - ‖u i w - a i‖)) (lt_min hδ (by linarith)), hUo.mem_nhds hw] with w' h3 hw'
  obtain ⟨y, hy, hy2⟩ := h3
  rw [hrange w' hw'] at hy
  obtain ⟨j, rfl⟩ := hy
  dsimp only at hy2
  have h4 : ‖u j w' - a i‖ < ε := by
    have h5 := norm_add_le (u j w' - u i w) (u i w - a i)
    rw [sub_add_sub_cancel] at h5
    linarith [hy2.trans_le (min_le_right _ _)]
  have h5 := hsame i j _ h4 (hu1 w' hw' j).2
  rw [dist_eq_norm, h5]
  rw [h5] at hy2
  exact hy2.trans_le (min_le_left _ _)

/-- a continuous solution is holomorphic, if it is simple -/
lemma sol_diff {D : Set ℂ} {c t y : ℂ → ℂ} (hD : IsOpen D) (hc : DifferentiableOn ℂ c D) (ht : DifferentiableOn ℂ t D) {m : ℕ}
    (hy : ContinuousOn y D) (hsol : ∀ w ∈ D, y w ∈ Sol c t m w) (hs : ∀ w ∈ D, deriv (f (c w))^[m] (y w) ≠ 0) : DifferentiableOn ℂ y D := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  have hDx := hD.mem_nhds hx
  set G : ℂ × ℂ → ℂ := fun p => (f (c p.1))^[m] p.2 - t p.1 with hG
  have hca : AnalyticAt ℂ c x := hc.analyticAt hDx
  have hta : AnalyticAt ℂ t x := ht.analyticAt hDx
  have hGa : AnalyticAt ℂ G (x, y x) := by
    have a1 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1) (x, y x) := AnalyticAt.comp (g := c) (f := fun p : ℂ × ℂ => p.1) hca analyticAt_fst
    have a2 : AnalyticAt ℂ (fun p : ℂ × ℂ => t p.1) (x, y x) := AnalyticAt.comp (g := t) (f := fun p : ℂ × ℂ => p.1) hta analyticAt_fst
    exact (AnalyticAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[m] u.2) (f := fun p : ℂ × ℂ => (c p.1, p.2))
      (analyticAt_orbitPoint_joint Deg.d m (c x,y x)) (a1.prod analyticAt_snd)).sub a2
  have hst := hGa.hasStrictFDerivAt
  set L := fderiv ℂ G (x, y x)
  have hb : L (0, 1) = deriv (f (c x))^[m] (y x) := by
    have h1 := hst.hasFDerivAt.comp (y x) (hasFDerivAt_prodMk_right x (y x))
    have h2 := h1.hasDerivAt
    have h3 : HasDerivAt (fun z => (f (c x))^[m] z - t x) (L (0, 1)) (y x) := h2.congr_deriv (by simp)
    have h4 := (h3.add_const (t x)).deriv
    simp only [sub_add_cancel] at h4
    rw [← h4]
  set b := L (0, 1)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (hb ▸ hs x hx)
  have hyx := hy.continuousAt hDx
  have hlo := hst.isLittleO.bound (half_pos hb0)
  have key : ∀ (p : ℂ) (z z' : ℂ), ‖G (p, z) - G (p, z') - L ((p, z) - (p, z'))‖ ≤ ‖b‖ / 2 * ‖((p, z) : ℂ × ℂ) - (p, z')‖ →
      ‖b‖ / 2 * ‖z - z'‖ ≤ ‖G (p, z) - G (p, z')‖ := by
    intro p z z' h
    have e1 : ((p, z) : ℂ × ℂ) - (p, z') = (z - z') • ((0, 1) : ℂ × ℂ) := by simp
    have e2 : L ((p, z) - (p, z')) = (z - z') * b := by rw [e1, map_smul, smul_eq_mul]
    have e3 : ‖((p, z) : ℂ × ℂ) - (p, z')‖ = ‖z - z'‖ := by rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]; simp
    rw [e2, e3] at h
    have h5 := norm_sub_norm_le ((z - z') * b) (G (p, z) - G (p, z'))
    rw [norm_sub_rev] at h
    rw [norm_mul] at h5
    nlinarith
  refine Passage.implicit (m := ‖b‖ / 2) (G := G) (half_pos hb0) hGa.differentiableAt ?_ ?_ ?_
  · filter_upwards [hDx] with w hw
    have h1 : (f (c w))^[m] (y w) = t w := hsol w hw
    have h2 : (f (c x))^[m] (y x) = t x := hsol x hx
    simp only [hG, h1, h2, sub_self]
  · have h1 : Tendsto (fun w => (((w, y w), (w, y x)) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 x) (𝓝 ((x, y x), (x, y x))) :=
      (tendsto_id.prodMk_nhds hyx).prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [h1.eventually hlo] with w hw using key _ _ _ hw
  · have h1 : Tendsto (fun z => (((x, z), (x, y x)) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 (y x)) (𝓝 ((x, y x), (x, y x))) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually hlo] with z hz using key _ _ _ hz

/-- **The continuation of a simple solution** (monodromy theorem, proof of Lemma 20.1(a),(b)). -/
theorem follow {D : Set ℂ} {c t : ℂ → ℂ} (hD : IsOpen D) (hDc : Convex ℝ D) (hc : DifferentiableOn ℂ c D) (ht : DifferentiableOn ℂ t D) {m : ℕ}
    (hs : ∀ w ∈ D, ∀ y, (f (c w))^[m] y = t w → deriv (f (c w))^[m] y ≠ 0) {v₁ y₁ : ℂ} (hv : v₁ ∈ D) (hy : (f (c v₁))^[m] y₁ = t v₁) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y D ∧ y v₁ = y₁ ∧ ∀ w ∈ D, (f (c w))^[m] (y w) = t w := by
  obtain ⟨y, h1, h2, h3⟩ := FiniteRootSheets.exists_section hD hDc (sheets hD hc.continuousOn ht.continuousOn m hs) hv hy
  exact ⟨y, sol_diff hD hc ht h1 h3 fun w hw => hs w hw _ (h3 w hw), h2, h3⟩


end GeneralMultibrot.ActualSibling20
