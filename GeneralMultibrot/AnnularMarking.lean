/-
Private general-degree Multibrot bounded satellite formalization.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/WdB.lean (`turn_lift`)
local ring winding, `MLC/CoverFacts.lean` integer deck compatibility;
Apache-2.0. This file constructs the marked loop lift from an actual
low-collar covering, local injectivity modulo the peripheral deck action,
and two ordinary geometric winding witnesses. It does not identify a
physical collar or prove that particular marking without these inputs.
-/
module
public import GeneralMultibrot.AnnularTurnLift
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open Set Filter Topology Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift

namespace GeneralMultibrot.AnnularMarking

/-- A genuine winding witness of an actual closed path G about q: the
    continuous logarithmic lift has specified endpoint difference. -/
structure WindingWitness (G : ℝ → ℂ) (q : ℂ) (d : ℕ) (L : ℝ → ℂ) : Prop where
  cont : ContinuousOn L (Icc (0 : ℝ) 1)
  log_eq : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = G t - q
  delta : L 1 = L 0 + (d : ℂ) * (2 * (Real.pi : ℂ) * I)

/-- The low collar's designated period is valid for every integral translate,
    including negative winding. -/
lemma strip_add_int_deck {h : ℝ} {z : ℂ} (hz : z ∈ verticalStrip h) (n : ℤ) :
    z + (n : ℂ) * I ∈ verticalStrip h := by
  simpa [verticalStrip] using hz

/-- Exact extension of the normalized logarithm's period to all integers. -/
lemma extend_log_deck_int {h : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ verticalStrip h, F (z + I) = F z + I)
    {z : ℂ} (hz : z ∈ verticalStrip h) (n : ℤ) :
    F (z + (n : ℂ) * I) = F z + (n : ℂ) * I := by
  cases n with
  | ofNat n => simpa using extend_deck_period hF hz n
  | negSucc n =>
    have hz' := strip_add_int_deck hz (Int.negSucc n)
    have he := extend_deck_period hF hz' (n + 1)
    have hEq : z + (Int.negSucc n : ℂ) * I + ((n + 1 : ℕ) : ℂ) * I = z := by
      push_cast
      ring
    rw [hEq] at he
    push_cast at he ⊢
    linear_combination -he

/-- An actual real closed-interval path lift through the annular covering.
    It is obtained by the covering lifting theorem, not supplied by a chosen
    deck representative of the endpoint. -/
theorem exists_actual_path_lift {h : ℝ} {X : Set ℂ} {P : ℂ → ℂ}
    (A : AnnularStripCover h X P) {G : ℝ → ℂ} {a₀ : ℂ}
    (hGc : ContinuousOn G (Icc (0 : ℝ) 1)) (hGm : MapsTo G (Icc (0 : ℝ) 1) X)
    (ha₀ : a₀ ∈ verticalStrip h) (hbase : P a₀ = G 0) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (verticalStrip h) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = G t) ∧ γ 0 = a₀ := by
  classical
  have hz : (0 : ℝ) ∈ Icc 0 1 := by simp
  have : ContractibleSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨_, hz⟩
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨γ, ⟨h1, h2⟩, -⟩ := A.cover.existsUnique_continuousMap_lifts
    (⟨fun t : Icc (0 : ℝ) 1 => (⟨G t, hGm t.2⟩ : ↥X),
      (continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk _⟩ : C(Icc (0 : ℝ) 1, ↥X))
    (⟨0, hz⟩ : Icc (0 : ℝ) 1) ⟨a₀, ha₀⟩ (Subtype.ext hbase)
  have h2' : ∀ t : Icc (0 : ℝ) 1, P (γ t) = G t := fun t => congrArg Subtype.val (congrFun h2 t)
  refine ⟨fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (γ ⟨t, ht⟩ : ℂ) else 0,
    ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : ((Icc (0 : ℝ) 1).domRestrict fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then (γ ⟨t, ht⟩ : ℂ) else 0) = fun t => (γ t : ℂ) := by
      ext t
      simp [Set.domRestrict]
    rw [e]
    exact continuous_subtype_val.comp γ.continuous
  · simp only [ht, dite_true]
    exact (γ ⟨t, ht⟩).2
  · simp only [ht, dite_true, h2']
  · simp only [hz, dite_true, h1]

/-- In a genuine low annular collar, with fibers precisely identifiable up to
    integer deck shifts, a physical winding witness determines the *actual*
    endpoint of the lifted loop. The logarithm's branch change along the
    closed physical path must equal the detected deck change, with no phase
    ambiguity or unjustified infinite sliding. -/
theorem mark_loop_with_normalized_log {h : ℝ} {X : Set ℂ} {P E F : ℂ → ℂ}
    (A : AnnularStripCover h X P) {q s₀ a₀ : ℂ} {e : ℕ} {L : ℝ → ℂ}
    (hFc : ContinuousOn F (verticalStrip h))
    (hFlog : ∀ s ∈ verticalStrip h, exp ((2 * (Real.pi : ℂ)) * F s) = P s - q)
    (hFp : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    (hFib : ∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I)
    (hloopc : ContinuousOn (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1))
    (hloopm : MapsTo (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) X)
    (hclosed : E (s₀ + I) = E s₀) (ha₀ : a₀ ∈ verticalStrip h) (hbase : P a₀ = E s₀)
    (W : WindingWitness (fun t : ℝ => E (s₀ + (t : ℂ) * I)) q e L) :
    ∃ γ : ℝ → ℂ, MarkedLoopLift h P E s₀ a₀ e γ := by
  have hb : P a₀ = E (s₀ + ((0 : ℝ) : ℂ) * I) := by simpa using hbase
  obtain ⟨γ, hc, hm, hEq, h0⟩ := exists_actual_path_lift A hloopc hloopm ha₀ hb
  have hz : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ho : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hPE : P (γ 0) = P (γ 1) := by
    rw [hEq 0 hz, hEq 1 ho]
    simpa using hclosed.symm
  obtain ⟨n, hn⟩ := hFib (γ 0) (hm hz) (γ 1) (hm ho) hPE
  let D : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ)) * F (γ t) - L t
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (hFc.comp hc hm)).sub W.cont
  have hDe : ∀ t ∈ Icc (0 : ℝ) 1, exp (D t) = 1 := fun t ht => by
    dsimp [D]
    rw [exp_sub, hFlog _ (hm ht), hEq t ht, ← W.log_eq t ht, div_self (exp_ne_zero _)]
  have hcons : D 1 = D 0 := exp_fiber_const (convex_Icc (0 : ℝ) 1).isPreconnected hDc hDe ho hz
  have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp' : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hdiff : F (γ 1) - F (γ 0) = (e : ℂ) * I := by
    apply mul_left_cancel₀ hp'
    dsimp [D] at hcons
    linear_combination hcons + W.delta
  have hshift : F (γ 1) = F (γ 0) + (n : ℂ) * I := by
    rw [hn, extend_log_deck_int hFp (hm hz) n]
  refine ⟨γ, hc, hm, hEq, h0, ?_⟩
  rw [hn, h0]
  congr 1
  linear_combination hdiff - hshift

/-- Remove the assumed global normalized logarithm as well: a winding-one
    witness for the low collar's own actual physical peripheral loop provides
    the holomorphic logarithm and deck period. Thus the two physical loop
    windings and local collar's actual covering/fiber properties suffice. -/
theorem mark_loop_from_actual_windings {h : ℝ} {X : Set ℂ} {P E : ℂ → ℂ}
    (A : AnnularStripCover h X P) {q s₀ a₀ z₀ : ℂ} {e : ℕ} {LP LE : ℝ → ℂ}
    (hPn : ∀ s ∈ verticalStrip h, P s ≠ q) (hz₀ : z₀ ∈ verticalStrip h)
    (WP : WindingWitness (fun t : ℝ => P (z₀ + (t : ℂ) * I)) q 1 LP)
    (hFib : ∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I)
    (hloopc : ContinuousOn (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1))
    (hloopm : MapsTo (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) X)
    (hclosed : E (s₀ + I) = E s₀) (ha₀ : a₀ ∈ verticalStrip h) (hbase : P a₀ = E s₀)
    (WE : WindingWitness (fun t : ℝ => E (s₀ + (t : ℂ) * I)) q e LE) :
    ∃ γ : ℝ → ℂ, MarkedLoopLift h P E s₀ a₀ e γ := by
  obtain ⟨F, hF, hFlog, hFp⟩ := normalized_log_from_actual_winding hz₀ A.holo hPn A.period WP.cont WP.log_eq
    (by simpa using WP.delta)
  exact mark_loop_with_normalized_log A hF.continuousOn hFlog hFp hFib hloopc hloopm hclosed ha₀ hbase WE

/-- Full local-to-global annular turn inequality starting with actual low
    collar and physical winding data. The global cover may have additional
    deck transformations, and no global fiber-injectivity assumption is made.
    The only injectivity-mod-deck input concerns the low local collar. -/
theorem annular_turn_from_low_collar {h k m : ℝ} {X Y : Set ℂ} {P E : ℂ → ℂ}
    (A : AnnularStripCover h X P) (B : AnnularStripCover k Y P) (hk : k ≤ h)
    {q s₀ a₀ z₀ : ℂ} {e : ℕ} {LP LE : ℝ → ℂ}
    (he : 0 < e) (hPn : ∀ s ∈ verticalStrip k, P s ≠ q) (hz₀ : z₀ ∈ verticalStrip k)
    (WP : WindingWitness (fun t : ℝ => P (z₀ + (t : ℂ) * I)) q 1 LP)
    (hFib : ∀ u ∈ verticalStrip k, ∀ v ∈ verticalStrip k,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I)
    (hE : DifferentiableOn ℂ E (verticalStrip m))
    (hm : MapsTo E (verticalStrip m) X)
    (hEp : ∀ s ∈ verticalStrip m, E (s + I) = E s) (hs₀ : s₀ ∈ verticalStrip m)
    (hloopm : MapsTo (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) Y)
    (ha₀ : a₀ ∈ verticalStrip k) (hbase : P a₀ = E s₀)
    (WE : WindingWitness (fun t : ℝ => E (s₀ + (t : ℂ) * I)) q e LE) :
    (e : ℝ) * m ≤ h := by
  have hlc : ContinuousOn (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) :=
    hE.continuousOn.comp (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)
  obtain ⟨γ, L⟩ := mark_loop_from_actual_windings B hPn hz₀ WP hFib hlc hloopm (hEp s₀ hs₀) ha₀ hbase WE
  have hbig : verticalStrip k ⊆ verticalStrip h := fun z hz => ⟨hz.1, hz.2.trans_le hk⟩
  exact annular_turn_height A he hE hm hEp hs₀
    ⟨L.cont, fun _ ht => hbig (L.maps ht), L.lifts, L.start, L.finish⟩


/-! Exact transfer of physical winding in the critical and noncritical
branches, without requiring a second independent winding witness for the
pulled-back ring. -/

/-- The explicit critical ring has its actual degree-one winding about 0.
    It follows from the constructed rescaled logarithm, not from the formal
    cyclic angle model or a guessed critical-branch phase. -/
theorem critical_ring_actual_winding {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStrip h))
    (hFp : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s₀ : ℂ} (hs₀ : s₀ ∈ verticalStrip (h / d)) :
    ∃ L : ℝ → ℂ, WindingWitness
      (fun t : ℝ => rescaledRing d F (s₀ + (t : ℂ) * I)) 0 1 L := by
  let L : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ)) * rescaledLog d F (s₀ + (t : ℂ) * I)
  refine ⟨L, continuousOn_const.mul ((rescaledLog_holomorphic hd hF).continuousOn.comp
    (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)), ?_, ?_⟩
  · intro t ht
    simp [L, rescaledRing]
  · dsimp [L]
    simp only [one_mul, zero_mul, add_zero]
    rw [rescaledLog_period hd hFp hs₀]
    ring

open scoped BigOperators

/-- Explicit divided difference of the actual unicritical map at q. Unlike
    an expression defined only off q by a quotient, this is defined on the
    entire neighbourhood, with correct value d*q^(d−1) at q. -/
def powerDifference (d : ℕ) (q z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range d, z ^ i * q ^ (d - 1 - i)

lemma powerDifference_factor (d : ℕ) (q z : ℂ) :
    powerDifference d q z * (z - q) = z ^ d - q ^ d :=
  geom_sum₂_mul z q d

lemma powerDifference_diagonal (d : ℕ) (q : ℂ) :
    powerDifference d q q = (d : ℂ) * q ^ (d - 1) := geom_sum₂_self q d

/-- Pullback of a winding along a genuine noncritical branch. The divided
    difference has no zeros on this simply connected branch domain W. Its
    logarithm is single-valued there, and hence contributes zero change along
    a closed loop. Consequently the winding of u(G) about q is *the same*
    actual integer e as the winding of G about f(q). -/
theorem noncritical_winding_pullback {d : ℕ} (hd : 0 < d) {c q : ℂ}
    {W : Set ℂ} (hWo : IsOpen W) (hWsc : IsSimplyConnected W) (hq : q ≠ 0)
    {u : ℂ → ℂ} (huc : ContinuousOn u W)
    (huInv : ∀ w ∈ W, criticalIter d c (u w) = w)
    (_hqW : criticalIter d c q ∈ W) (hqbranch : u (criticalIter d c q) = q)
    {G : ℝ → ℂ} (hGc : ContinuousOn G (Icc (0 : ℝ) 1))
    (hGm : MapsTo G (Icc (0 : ℝ) 1) W) (hclosed : G 1 = G 0)
    {e : ℕ} {L : ℝ → ℂ} (WG : WindingWitness G (criticalIter d c q) e L) :
    ∃ LE : ℝ → ℂ, WindingWitness (fun t => u (G t)) q e LE := by
  let v : ℂ → ℂ := fun w => powerDifference d q (u w)
  have hfactor : ∀ w ∈ W, v w * (u w - q) = w - criticalIter d c q := fun w hw => by
    calc
      v w * (u w - q) = (u w) ^ d - q ^ d := powerDifference_factor d q (u w)
      _ = criticalIter d c (u w) - criticalIter d c q := by unfold criticalIter; ring
      _ = _ := by rw [huInv w hw]
  have hvc : ContinuousOn v W := by
    change ContinuousOn (fun w => ∑ i ∈ Finset.range d, (u w) ^ i * q ^ (d - 1 - i)) W
    fun_prop
  have hVn : ∀ w ∈ W, v w ≠ 0 := fun w hw => by
    by_cases he : w = criticalIter d c q
    · dsimp [v]
      rw [he, hqbranch, powerDifference_diagonal]
      exact critical_map_deriv_ne_zero hd hq
    · intro hn
      have h := hfactor w hw
      rw [hn, zero_mul] at h
      exact he (sub_eq_zero.mp h.symm)
  obtain ⟨M, hMc, hMe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hWsc hWo hvc
    (by rintro ⟨w, hw, he⟩; exact hVn w hw he)
  have hM : ∀ w ∈ W, exp (M w) = v w := fun w hw => hMe hw
  let LE : ℝ → ℂ := fun t => L t - M (G t)
  refine ⟨LE, WG.cont.sub (hMc.comp hGc hGm), ?_, ?_⟩
  · intro t ht
    dsimp [LE]
    rw [exp_sub, WG.log_eq t ht, hM _ (hGm ht)]
    exact (div_eq_iff (hVn (G t) (hGm ht))).mpr (by rw [mul_comm, hfactor _ (hGm ht)])
  · dsimp [LE]
    rw [WG.delta, hclosed]
    ring

/-- Transfer the physical winding of the local inverse branch to the *actual*
    globally lifted ring, via equality of continuous d-th roots with the same
    initial value along the closed interval. -/
theorem noncritical_actual_ring_winding {d : ℕ} (hd : 0 < d) {c q s₀ : ℂ}
    {m : ℝ} {R E : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R (verticalStrip m))
    (hRn : ∀ s ∈ verticalStrip m, R s ≠ c)
    (hRp : ∀ s ∈ verticalStrip m, R (s + I) = R s)
    (hEc : ContinuousOn E (verticalStrip m))
    (hE : ∀ s ∈ verticalStrip m, criticalIter d c (E s) = R s)
    (hs₀ : s₀ ∈ verticalStrip m)
    {W : Set ℂ} (hWo : IsOpen W) (hWsc : IsSimplyConnected W) (hq : q ≠ 0)
    {u : ℂ → ℂ} (huc : ContinuousOn u W)
    (huInv : ∀ w ∈ W, criticalIter d c (u w) = w)
    (hqW : criticalIter d c q ∈ W) (hqbranch : u (criticalIter d c q) = q)
    (hGm : MapsTo (fun t : ℝ => R (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) W)
    (hstart : E s₀ = u (R s₀))
    {e : ℕ} {L : ℝ → ℂ} (WR : WindingWitness
      (fun t : ℝ => R (s₀ + (t : ℂ) * I)) (criticalIter d c q) e L) :
    ∃ LE : ℝ → ℂ, WindingWitness (fun t : ℝ => E (s₀ + (t : ℂ) * I)) q e LE := by
  have hG : ContinuousOn (fun t : ℝ => R (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) :=
    hR.continuousOn.comp (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)
  have hGclosed : R (s₀ + ((1 : ℝ) : ℂ) * I) = R (s₀ + ((0 : ℝ) : ℂ) * I) := by simpa using hRp s₀ hs₀
  obtain ⟨LE, WE⟩ := noncritical_winding_pullback hd hWo hWsc hq huc huInv hqW hqbranch
    hG hGm hGclosed WR
  have hEqPow : ∀ t ∈ Icc (0 : ℝ) 1, E (s₀ + (t : ℂ) * I) ^ d =
      u (R (s₀ + (t : ℂ) * I)) ^ d := fun t ht => add_right_cancel
    ((hE _ (strip_add_real_deck hs₀ t)).trans ((huInv _ (hGm ht)).symm))
  have hu0 : ∀ t ∈ Icc (0 : ℝ) 1, u (R (s₀ + (t : ℂ) * I)) ≠ 0 := fun t ht he => by
    have H := huInv _ (hGm ht)
    rw [he, criticalIter, zero_pow hd.ne', zero_add] at H
    exact hRn _ (strip_add_real_deck hs₀ t) H.symm
  have hEq : EqOn (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (fun t : ℝ => u (R (s₀ + (t : ℂ) * I)))
      (Icc (0 : ℝ) 1) := PowerCovering.eq_of_npow_eq hd (convex_Icc (0 : ℝ) 1).isPreconnected
    (hEc.comp (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)) (huc.comp hG hGm)
    hEqPow hu0 (show (0 : ℝ) ∈ Icc 0 1 by simp) (by simpa using hstart)
  refine ⟨LE, WE.cont, fun t ht => ?_, WE.delta⟩
  rw [WE.log_eq t ht]
  exact congrArg (fun z => z - q) (hEq ht).symm


/-- The closedness of the physical loop also follows from a genuine
    integer-valued winding witness. -/
lemma winding_witness_closes {G : ℝ → ℂ} {q : ℂ} {e : ℕ} {L : ℝ → ℂ}
    (W : WindingWitness G q e L) : G 1 = G 0 := by
  have h0 := W.log_eq 0 (by simp)
  have h1 := W.log_eq 1 (by simp)
  rw [W.delta, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one, h0] at h1
  linear_combination -h1

/-- A verified physical winding closes the chosen loop of any continuous
    lift through the actual unicritical map. Covering/root uniqueness then
    closes the entire strip deck period, not only at the basepoint. -/
theorem noncritical_period_from_winding {d : ℕ} (hd : 0 < d) {c q s₀ : ℂ}
    {m : ℝ} {R E : ℂ → ℂ}
    (hRn : ∀ s ∈ verticalStrip m, R s ≠ c)
    (hRp : ∀ s ∈ verticalStrip m, R (s + I) = R s)
    (hEc : ContinuousOn E (verticalStrip m))
    (hE : ∀ s ∈ verticalStrip m, criticalIter d c (E s) = R s)
    (hs₀ : s₀ ∈ verticalStrip m)
    {e : ℕ} {LE : ℝ → ℂ} (WE : WindingWitness
      (fun t : ℝ => E (s₀ + (t : ℂ) * I)) q e LE) :
    ∀ s ∈ verticalStrip m, E (s + I) = E s := by
  have hfirst : E (s₀ + I) = E s₀ := by simpa using winding_witness_closes WE
  have hshift : ∀ s ∈ verticalStrip m, s + I ∈ verticalStrip m := fun s hs => by
    simpa using strip_add_real_deck hs 1
  have hEq : ∀ s ∈ verticalStrip m, E (s + I) ^ d = E s ^ d := fun s hs =>
    add_right_cancel ((hE _ (hshift s hs)).trans ((hRp s hs).trans (hE _ hs).symm))
  have hE0 : ∀ s ∈ verticalStrip m, E s ≠ 0 := fun s hs he => by
    have h := hE s hs
    rw [he, criticalIter, zero_pow hd.ne', zero_add] at h
    exact hRn s hs h.symm
  exact fun s hs => PowerCovering.eq_of_npow_eq hd (strip_convex m).isPreconnected
    (hEc.comp (by fun_prop) hshift) hEc hEq hE0 hs₀ hfirst hs

/-- Critical width comparison with the pulled-back winding derived directly
    from the critical ring formula. The source low collar P must have its own
    correct physical winding around the critical point 0; its existence and
    the two required image inclusions are the remaining geometric data. -/
theorem critical_step_width_from_low_collar {h k m : ℝ} {X Y : Set ℂ} {P : ℂ → ℂ}
    (A : AnnularStripCover h X P) (B : AnnularStripCover k Y P) (hk : k ≤ h)
    {d : ℕ} (hd : 0 < d) {F R : ℂ → ℂ} {c s₀ a₀ z₀ : ℂ} {LP : ℝ → ℂ}
    (hPn : ∀ s ∈ verticalStrip k, P s ≠ 0) (hz₀ : z₀ ∈ verticalStrip k)
    (WP : WindingWitness (fun t : ℝ => P (z₀ + (t : ℂ) * I)) 0 1 LP)
    (hFib : ∀ u ∈ verticalStrip k, ∀ v ∈ verticalStrip k,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I)
    (hF : DifferentiableOn ℂ F (verticalStrip m))
    (hFp : ∀ s ∈ verticalStrip m, F (s + I) = F s + I)
    (hLog : ∀ s ∈ verticalStrip m, exp ((2 * (Real.pi : ℂ)) * F s) = R s - c)
    (hE : MapsTo (rescaledRing d F) (verticalStrip (m / d)) X)
    (hs₀ : s₀ ∈ verticalStrip (m / d))
    (hloopm : MapsTo (fun t : ℝ => rescaledRing d F (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) Y)
    (ha₀ : a₀ ∈ verticalStrip k) (hbase : P a₀ = rescaledRing d F s₀) :
    1 / h ≤ (d : ℝ) * (1 / m) := by
  obtain ⟨hEd, hEp, _, _⟩ := critical_ring_lift hd hF hFp hLog
  obtain ⟨LE, WE⟩ := critical_ring_actual_winding hd hF hFp hs₀
  have hheight := annular_turn_from_low_collar A B hk Nat.one_pos hPn hz₀ WP hFib hEd hE hEp hs₀ hloopm ha₀ hbase WE
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : 0 < m := (div_pos_iff.mp (lt_trans hs₀.1 hs₀.2)).resolve_right
    (fun hn => not_lt_of_ge hd'.le hn.2) |>.1
  have hbound : m / (d : ℝ) ≤ h := by simpa using hheight
  calc
    1 / h ≤ 1 / (m / (d : ℝ)) := one_div_le_one_div_of_le (div_pos hm' hd') hbound
    _ = (d : ℝ) * (1 / m) := by field_simp

/-- Noncritical width comparison with no independent winding or period input
    for the pulled-back ring E. Its actual starting branch u and the physical
    target-loop winding determine them both. Physical inclusion of the
    actual ring E and of its low marked loop remain explicit geometry data. -/
theorem noncritical_step_width_from_low_collar {h k m : ℝ} {X Y : Set ℂ} {P : ℂ → ℂ}
    (A : AnnularStripCover h X P) (B : AnnularStripCover k Y P) (hk : k ≤ h)
    {d : ℕ} (hd : 0 < d) {R E : ℂ → ℂ} {c q s₀ a₀ z₀ : ℂ} {LP LR : ℝ → ℂ}
    (hPn : ∀ s ∈ verticalStrip k, P s ≠ q) (hz₀ : z₀ ∈ verticalStrip k)
    (WP : WindingWitness (fun t : ℝ => P (z₀ + (t : ℂ) * I)) q 1 LP)
    (hFib : ∀ u ∈ verticalStrip k, ∀ v ∈ verticalStrip k,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I)
    (hR : DifferentiableOn ℂ R (verticalStrip m))
    (hRn : ∀ s ∈ verticalStrip m, R s ≠ c)
    (hRp : ∀ s ∈ verticalStrip m, R (s + I) = R s)
    (hEd : DifferentiableOn ℂ E (verticalStrip m))
    (hE : ∀ s ∈ verticalStrip m, criticalIter d c (E s) = R s)
    (hs₀ : s₀ ∈ verticalStrip m)
    {W : Set ℂ} (hWo : IsOpen W) (hWsc : IsSimplyConnected W) (hq : q ≠ 0)
    {u : ℂ → ℂ} (huc : ContinuousOn u W)
    (huInv : ∀ w ∈ W, criticalIter d c (u w) = w)
    (hqW : criticalIter d c q ∈ W) (hqbranch : u (criticalIter d c q) = q)
    (hGm : MapsTo (fun t : ℝ => R (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) W)
    (hstart : E s₀ = u (R s₀))
    (WR : WindingWitness (fun t : ℝ => R (s₀ + (t : ℂ) * I)) (criticalIter d c q) 1 LR)
    (hEm : MapsTo E (verticalStrip m) X)
    (hloopm : MapsTo (fun t : ℝ => E (s₀ + (t : ℂ) * I)) (Icc (0 : ℝ) 1) Y)
    (ha₀ : a₀ ∈ verticalStrip k) (hbase : P a₀ = E s₀) : 1 / h ≤ 1 / m := by
  obtain ⟨LE, WE⟩ := noncritical_actual_ring_winding hd hR hRn hRp hEd.continuousOn hE hs₀
    hWo hWsc hq huc huInv hqW hqbranch hGm hstart WR
  have hEp := noncritical_period_from_winding hd hRn hRp hEd.continuousOn hE hs₀ WE
  have H := annular_turn_from_low_collar A B hk Nat.one_pos hPn hz₀ WP hFib hEd hEm hEp hs₀ hloopm ha₀ hbase WE
  have HH : m ≤ h := by simpa using H
  exact one_div_le_one_div_of_le (lt_trans hs₀.1 hs₀.2) HH

end GeneralMultibrot.AnnularMarking
