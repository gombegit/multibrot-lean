/- Degree-neutral inverse outgoing coordinate lifts, adapted from Kaarel Kurik,
MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.SatelliteTwoCoordsOutgoing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg:CuspDegree]

lemma inv_holo {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) (hi : InjOn φ U) :
    (∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z) ∧
    DifferentiableOn ℂ (Function.invFunOn φ U) (φ '' U) := by
  have h1 : ∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z := fun z hz =>
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  refine ⟨h1, fun z hz => ?_⟩
  obtain ⟨hm, he⟩ := h1 z hz
  set w := Function.invFunOn φ U z
  have h2 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU hd hi hm
  have hO : IsOpen (φ '' U) := open_image' hU hd hi hU Subset.rfl
  refine (HasDerivAt.of_local_left_inverse (f := φ) (f' := deriv φ w) ?_ ?_ h2 ?_).differentiableAt.differentiableWithinAt
  · rw [ContinuousAt, Filter.tendsto_def]
    intro N hN
    obtain ⟨N', hN', hNo, hwN⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hU.mem_nhds hm))
    have h3 : IsOpen (φ '' N') := open_image' hU hd hi hNo fun x hx => (hN' hx).2
    refine mem_of_superset (h3.mem_nhds ⟨w, hwN, he⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h4 := h1 _ (mem_image_of_mem φ (hN' hx).2)
    rw [mem_preimage, hi h4.1 (hN' hx).2 h4.2]; exact (hN' hx).1
  · exact (hd.differentiableAt (hU.mem_nhds hm)).hasDerivAt
  · filter_upwards [hO.mem_nhds hz] with y hy using (h1 y hy).2

/-- The part of `V` at the hyperbolic distance less than `log((1+t)/(1-t))` from `φ(i)`. -/
def Tt (φ : ℂ → ℂ) (t : ℝ) : Set ℂ := φ '' {w ∈ Hp | ‖chi w‖ < t}

lemma Tt_facts {φ : ℂ → ℂ} {V : Set ℂ} (h : Conf φ V) (t : ℝ) : IsOpen (Tt φ t) ∧ IsPreconnected (Tt φ t) ∧
    Tt φ t ⊆ V := by
  have hTo : IsOpen {w ∈ Hp | ‖chi w‖ < t} := by
    have := chi_diff.continuousOn.isOpen_inter_preimage isOpen_Hp (isOpen_ball (x := (0 : ℂ)) (ε := t))
    convert this using 1
    ext w; simp
  refine ⟨open_image' isOpen_Hp h.diff h.inj hTo fun _ hw => hw.1, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (h.diff.continuousOn.mono fun _ hw => hw.1)
    have : {w ∈ Hp | ‖chi w‖ < t} = cay '' (ball 0 1 ∩ ball 0 t) := by
      ext w; constructor
      · rintro ⟨hw, h2⟩; exact ⟨chi w, ⟨chi_mem hw, by simpa using h2⟩, cay_chi hw⟩
      · rintro ⟨x, ⟨hx, h2⟩, rfl⟩; exact ⟨cay_mem hx, by rw [chi_cay hx]; simpa using h2⟩
    rw [this]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ (cay_diff.continuousOn.mono inter_subset_left)
  · rintro _ ⟨w, hw, rfl⟩; exact h.mem hw.1

lemma cay_deriv : HasDerivAt cay (2 * I) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => I * (1 + w)) (I * 1) 0 := ((hasDerivAt_id' (0 : ℂ)).const_add 1).const_mul I
  have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub 1
  have h3 := h1.div h2 (by simp)
  refine h3.congr_deriv ?_
  simp; ring

/-- Growth for a conformal map of the half-plane, around `i`. -/
lemma conf_growth {ψ : ℂ → ℂ} {V : Set ℂ} (h : Conf ψ V) {t : ℝ} (ht : t < 1) {w : ℂ} (hw : w ∈ Hp) (hwt : ‖chi w‖ < t) :
    ‖ψ w - ψ I‖ ≤ 2 * ‖deriv ψ I‖ * t / (1 - t) ^ 2 := by
  have h1 : DifferentiableOn ℂ (ψ ∘ cay) (ball 0 1) := h.diff.comp cay_diff fun _ hz => cay_mem hz
  have h2 : InjOn (ψ ∘ cay) (ball 0 1) := h.inj.comp cay_inj fun _ hz => cay_mem hz
  have h3 : deriv (ψ ∘ cay) 0 = deriv ψ I * (2 * I) := by
    have h4 : HasDerivAt ψ (deriv ψ I) (cay 0) := by
      rw [cay_zero]; exact (h.diff.differentiableAt (isOpen_Hp.mem_nhds I_mem)).hasDerivAt
    exact (HasDerivAt.comp (h₂ := ψ) (h := cay) 0 h4 cay_deriv).deriv
  have h5 := GeneralMultibrot.UnboundedKoebeGrowth.growth h1 h2 (z := chi w) (hwt.trans ht)
  rw [h3, Function.comp, Function.comp, cay_chi hw, cay_zero, norm_mul] at h5
  have h6 : ‖(2 * I : ℂ)‖ = 2 := by simp
  rw [h6] at h5
  refine h5.trans ?_
  have h7 : 0 < 1 - t := by linarith
  have h8 : 1 - t ≤ 1 - ‖chi w‖ := by linarith
  have h9 : 0 ≤ t := (norm_nonneg _).trans hwt.le
  rw [mul_comm ‖deriv ψ I‖ 2]
  gcongr

/-- The critical points of `F_*^L` are mapped by it to some `z_m`, `m ≥ 1`. -/
lemma crit_FL {R : Root} (l : ℕ) {x : ℂ} (h : (itP R.c (R.n * l)).derivative.eval x = 0) :
    ∃ m ≥ 1, R.F^[l] x = (f R.c)^[m] 0 := by
  obtain ⟨i, hi, h2⟩ := itP_crit _ _ _ h
  refine ⟨R.n * l - i, by omega, ?_⟩
  rw [Root.F_iter, ← h2, ← Function.iterate_add_apply]; congr 1; omega

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

/-- **Lemma 18.6**, for a domain `V` with a conformal parametrization `φ` by the half-plane (that is, `V` simply
connected and not the plane, by the Riemann mapping theorem): if `V` does not meet the closure of `{z_m : m ≥ 1}` and
`Ψ(y₀) ∈ V`, then `Ψ'(y₀) ≠ 0` and `Ψ` has a holomorphic inverse branch on `V` with the value `y₀` at `Ψ(y₀)`. -/
theorem lemma_18_6 {V : Set ℂ} (hV : ∃ φ, Conf φ V) (hdis : Disjoint V (closure {z | ∃ m ≥ 1, z = (f R.c)^[m] 0}))
    {y₀ : ℂ} (hy : c.psi y₀ ∈ V) : deriv c.psi y₀ ≠ 0 ∧
      ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ V ∧ Λ (c.psi y₀) = y₀ ∧ ∀ z ∈ V, c.psi (Λ z) = z := by
  obtain ⟨φ₀, hφ₀⟩ := hV
  obtain ⟨φ, hφ, hφI⟩ := hφ₀.exists_center hy
  obtain ⟨hΨ, -⟩ := L.prop_18_4b
  -- the inverse branch of `F^l`
  have key : ∀ l : ℕ, Big C j₀ l → ‖y₀‖ < l / 4000 → deriv c.psi y₀ ≠ 0 ∧ ∃ ψ : ℂ → ℂ, (∃ V', Conf ψ V') ∧
      (∀ w ∈ Hp, R.F^[l] (ψ w) = φ w) ∧ ψ I = c.psi (y₀ + l) ∧
      ‖deriv ψ I‖ * ‖deriv c.psi y₀‖ = ‖deriv φ I‖ * ‖deriv c.psi (y₀ + l)‖ := by
    intro l hl hyl
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hl
    have hP : ∀ z, (itP R.c (R.n * l)).eval z = R.F^[l] z := fun z => by rw [itP_eval, Root.F_iter]
    have hp : (itP R.c (R.n * l)).eval (c.psi (y₀ + l)) = c.psi y₀ := by rw [hP, L.psi_iter]
    have hne : ∀ x, (itP R.c (R.n * l)).eval x ∈ V → (itP R.c (R.n * l)).derivative.eval x ≠ 0 := by
      intro x hx h0
      obtain ⟨m, hm, h1⟩ := crit_FL l h0
      rw [hP] at hx
      exact disjoint_left.1 hdis hx (subset_closure ⟨m, hm, h1⟩)
    obtain ⟨ψ, h1, h2, h3⟩ := lift_component (itP R.c (R.n * l)) (by rw [itP_natDegree]; exact pow_ne_zero _ (by have := Deg.hd; omega)) hφ
      (p := c.psi (y₀ + l)) (by rw [hp]; exact hy) (fun x hx => hne x (of_mem_comp hx))
    rw [hp, ← hφI, hφ.inv_map I_mem] at h3
    set P := itP R.c (R.n * l)
    set p := c.psi (y₀ + l)
    have d1 : deriv c.psi y₀ = P.derivative.eval p * deriv c.psi (y₀ + l) := by
      have a1 : c.psi = fun y => P.eval (c.psi (y + l)) := by funext y; rw [hP, L.psi_iter]
      have a2 : HasDerivAt (fun y => c.psi (y + l)) (deriv c.psi (y₀ + l)) y₀ :=
        (hΨ (y₀ + l)).hasDerivAt.comp_add_const y₀ l
      have a3 := HasDerivAt.comp (h₂ := fun z => P.eval z) (h := fun y => c.psi (y + l)) y₀ (P.hasDerivAt p) a2
      have a4 : deriv c.psi y₀ = deriv (fun y => P.eval (c.psi (y + l))) y₀ := by rw [← a1]
      rw [a4]; exact a3.deriv
    have d2 : deriv φ I = P.derivative.eval p * deriv ψ I := by
      have a1 : HasDerivAt ψ (deriv ψ I) I := (h1.diff.differentiableAt (isOpen_Hp.mem_nhds I_mem)).hasDerivAt
      have a2 := HasDerivAt.comp (h₂ := fun z => P.eval z) (h := ψ) I (P.hasDerivAt (ψ I)) a1
      rw [h3] at a2
      refine (a2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_Hp.mem_nhds I_mem] with w hw
      exact (h2 w hw).symm
    have hmem : y₀ + l ∈ ball (l : ℂ) (l / 2000) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith
    have d3 : deriv c.psi (y₀ + l) ≠ 0 := by
      have h5 := ((L.prop_18_4c hl).2 _ hmem).1
      have h6 := norm_pos_iff.2 (L.he n1)
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity) h5
    refine ⟨?_, ψ, ⟨_, h1⟩, fun w hw => by rw [← hP]; exact h2 w hw, h3, ?_⟩
    · rw [d1]; exact mul_ne_zero (hne p (by rw [hp]; exact hy)) d3
    · rw [d1, d2, norm_mul, norm_mul]; ring
  have hd0 : deriv c.psi y₀ ≠ 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4000 * ‖y₀‖)
    obtain ⟨l, hl, h⟩ := exists_big C j₀ N
    have : (N : ℝ) ≤ l := by exact_mod_cast hl
    exact (key l h (by linarith)).1
  refine ⟨hd0, ?_⟩
  set z₀ := c.psi y₀ with hz₀
  -- the branch on `Tt φ t`
  have branch : ∀ t : ℝ, 0 < t → t < 1 → ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Tt φ t) ∧ Λ z₀ = y₀ ∧
      ∀ z ∈ Tt φ t, c.psi (Λ z) = z := by
    intro t ht0 ht1
    set K := ‖deriv φ I‖ / ‖deriv c.psi y₀‖ with hK
    have hd0' := norm_pos_iff.2 hd0
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4000 * ‖y₀‖) (16000 * (2 * K * t / (1 - t) ^ 2)))
    obtain ⟨l, hl, h⟩ := exists_big C j₀ N
    have hNl : (N : ℝ) ≤ l := by exact_mod_cast hl
    have hyl : ‖y₀‖ < l / 4000 := by have := (le_max_left _ _).trans_lt hN; linarith
    have hKl : 2 * K * t / (1 - t) ^ 2 < l / 16000 := by have := (le_max_right _ _).trans_lt hN; linarith
    obtain ⟨-, ψ, ⟨V', hψ⟩, h2, h3, h4⟩ := key l h hyl
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
    have hl0 : (0 : ℝ) < l := by linarith
    -- the disk on which `Ψ` is univalent
    set U := ball (y₀ + l) ((l : ℝ) / 4000) with hU
    have hUs : U ⊆ ball (l : ℂ) (l / 2000) := fun x hx => by
      rw [hU, mem_ball, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]
      have : x - l = (x - (y₀ + l)) + y₀ := by ring
      rw [this]; refine (norm_add_le _ _).trans_lt ?_; linarith
    have hUi : InjOn c.psi U := (L.prop_18_4c h).1.mono hUs
    obtain ⟨g1, g2⟩ := inv_holo isOpen_ball hΨ.differentiableOn hUi
    have hq := (koebe_disk (f := c.psi) (a := y₀ + l) (ρ := l / 4000) (by positivity) hΨ.differentiableOn hUi).1
    have hsub : ∀ w ∈ Hp, ‖chi w‖ < t → ψ w ∈ c.psi '' U := by
      intro w hw hwt
      refine hq ?_
      rw [mem_ball, dist_eq_norm, ← h3]
      have h5 := conf_growth hψ ht1 hw hwt
      have h6 : ‖deriv ψ I‖ = K * ‖deriv c.psi (y₀ + l)‖ := by
        rw [hK]; field_simp; exact h4
      have hmem : y₀ + l ∈ ball (l : ℂ) (l / 2000) := hUs (mem_ball_self (by positivity))
      have h7 : 0 < ‖deriv c.psi (y₀ + l)‖ := by
        have h5 := ((L.prop_18_4c h).2 _ hmem).1
        have h6 := norm_pos_iff.2 (L.he n1)
        exact lt_of_lt_of_le (by positivity) h5
      rw [h6] at h5
      refine h5.trans_lt ?_
      have e1 : 2 * (K * ‖deriv c.psi (y₀ + l)‖) * t / (1 - t) ^ 2
          = 2 * K * t / (1 - t) ^ 2 * ‖deriv c.psi (y₀ + l)‖ := by ring
      have e2 : (l : ℝ) / 4000 * ‖deriv c.psi (y₀ + l)‖ / 4 = l / 16000 * ‖deriv c.psi (y₀ + l)‖ := by ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_right hKl h7
    have hT : ∀ z ∈ Tt φ t, Conf.inv φ z ∈ Hp ∧ ‖chi (Conf.inv φ z)‖ < t ∧ φ (Conf.inv φ z) = z := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hφ.inv_map hw.1]; exact ⟨hw.1, hw.2, rfl⟩
    refine ⟨fun z => Function.invFunOn c.psi U (ψ (Conf.inv φ z)) - l, ?_, ?_, ?_⟩
    · refine DifferentiableOn.sub_const ?_ _
      refine g2.comp (hψ.diff.comp (hφ.inv_diff.mono (Tt_facts hφ t).2.2) fun z hz => (hT z hz).1) fun z hz => ?_
      exact hsub _ (hT z hz).1 (hT z hz).2.1
    · have h5 : Conf.inv φ z₀ = I := by rw [← hφI]; exact hφ.inv_map I_mem
      have hmem : y₀ + l ∈ U := mem_ball_self (by positivity)
      have h6 := g1 _ (mem_image_of_mem c.psi hmem)
      dsimp only
      rw [h5, h3, hUi h6.1 hmem h6.2]; ring
    · intro z hz
      obtain ⟨a1, a2, a3⟩ := hT z hz
      have h6 := g1 _ (hsub _ a1 a2)
      dsimp only
      rw [← L.psi_iter l, sub_add_cancel, h6.2, h2 _ a1, a3]
  choose! Λ hΛ1 hΛ2 hΛ3 using branch
  -- two branches agree
  have hz0T : ∀ t, 0 < t → z₀ ∈ Tt φ t := fun t ht => ⟨I, ⟨I_mem, by rw [chi_I]; simpa using ht⟩, hφI⟩
  have agree : ∀ s t, 0 < s → s ≤ t → t < 1 → EqOn (Λ s) (Λ t) (Tt φ s) := by
    intro s t hs hst ht
    have ht0 := hs.trans_le hst
    have hsub : Tt φ s ⊆ Tt φ t := image_mono fun w hw => ⟨hw.1, hw.2.trans_le hst⟩
    obtain ⟨To, Tc, -⟩ := Tt_facts hφ s
    refine ((hΛ1 s hs (hst.trans_lt ht)).analyticOnNhd To).eqOn_of_preconnected_of_eventuallyEq
      (((hΛ1 t ht0 ht).mono hsub).analyticOnNhd To) Tc (hz0T s hs) ?_
    -- `Ψ` is injective near `y₀`
    have hst' : HasStrictDerivAt c.psi (deriv c.psi y₀) y₀ :=
      (hΨ.analyticAt y₀).hasStrictDerivAt
    obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 y₀, InjOn c.psi U := by
      have e := hst'.hasStrictFDerivAt_equiv hd0
      refine ⟨(e.toOpenPartialHomeomorph c.psi).source, (e.toOpenPartialHomeomorph c.psi).open_source.mem_nhds
        e.mem_toOpenPartialHomeomorph_source, ?_⟩
      have := (e.toOpenPartialHomeomorph c.psi).injOn
      rwa [e.toOpenPartialHomeomorph_coe] at this
    have c1 : ContinuousAt (Λ s) z₀ := ((hΛ1 s hs (hst.trans_lt ht)).differentiableAt (To.mem_nhds (hz0T s hs))).continuousAt
    have c2 : ContinuousAt (Λ t) z₀ :=
      ((hΛ1 t ht0 ht).differentiableAt ((Tt_facts hφ t).1.mem_nhds (hz0T t ht0))).continuousAt
    rw [ContinuousAt, hΛ2 s hs (hst.trans_lt ht)] at c1
    rw [ContinuousAt, hΛ2 t ht0 ht] at c2
    filter_upwards [c1 hU, c2 hU, To.mem_nhds (hz0T s hs)] with z h1 h2 h3
    exact hUi h1 h2 (by rw [hΛ3 s hs (hst.trans_lt ht) z h3, hΛ3 t ht0 ht z (hsub h3)])
  -- gluing
  set τ : ℂ → ℝ := fun z => (1 + ‖chi (Conf.inv φ z)‖) / 2 with hτ
  have hτ1 : ∀ z ∈ V, 0 < τ z ∧ τ z < 1 ∧ z ∈ Tt φ (τ z) := fun z hz => by
    have h1 : ‖chi (Conf.inv φ z)‖ < 1 := by simpa using chi_mem (hφ.inv_mem hz)
    have h0 := norm_nonneg (chi (Conf.inv φ z))
    exact ⟨by simp only [hτ]; linarith, by simp only [hτ]; linarith, _, ⟨hφ.inv_mem hz, by simp only [hτ]; linarith⟩, hφ.map_inv hz⟩
  refine ⟨fun z => Λ (τ z) z, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hτ1 z hz
    have hTo := (Tt_facts hφ (τ z)).1
    have h1 := (hΛ1 _ a1 a2).differentiableAt (hTo.mem_nhds a3)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hTo.mem_nhds a3] with w hw
    obtain ⟨b1, b2, b3⟩ := hτ1 w ((Tt_facts hφ (τ z)).2.2 hw)
    rcases le_total (τ w) (τ z) with h | h
    · exact agree _ _ b1 h a2 b3
    · exact (agree _ _ a1 h b2 hw).symm
  · obtain ⟨a1, a2, a3⟩ := hτ1 z₀ hy
    exact hΛ2 _ a1 a2
  · obtain ⟨a1, a2, a3⟩ := hτ1 z hz
    exact hΛ3 _ a1 a2 z a3

end Loc

end GeneralMultibrot.SatelliteTwoCoords
