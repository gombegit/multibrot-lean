module

public import GeneralMultibrot.GreenPotential
public import GeneralMultibrot.Fullness

@[expose] public section

/-! General-degree adaptation of the zero-level connectedness argument in
KaarelKurik/mandelbrot-mlc (fixed 1927e00ddc59c199d6968d699b3ab8f20c5e8296),
MLC/BoettC.lean §§4–5, Apache-2.0. The coercive estimate below is for the
actual degree-d potential, and connectedness of equipotential curves is an
explicit remaining analytic hypothesis. -/

open Set Filter Topology Metric Complex

set_option maxHeartbeats 1000000

namespace GeneralMultibrot

theorem continuous_parameterPotential (d : ℕ) (hd : 2 ≤ d) :
    Continuous fun c : ℂ => greenPotential d c 0 := by
  have h : Continuous (fun c : ℂ => (c,(0:ℂ))) := by fun_prop
  have hcomp := (continuous_greenPotential d hd).comp h
  exact hcomp

/-- Coercivity at large parameter, from the actual two critical iterates. -/
theorem parameterPotential_large_lower {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : 2 ≤ ‖c‖) : Real.log (‖c‖ / 3) ≤ (d : ℝ)^2 * greenPotential d c 0 := by
  have hdpos : 0 < d := by omega
  let w := criticalIter d c c
  have hw : ‖c‖ ^ 2 - ‖c‖ ≤ ‖w‖ := by
    have h := norm_sub_le (c ^ d + c) c
    rw [add_sub_cancel_right, norm_pow] at h
    change ‖c‖ ^ 2 - ‖c‖ ≤ ‖c ^ d + c‖
    have hp : ‖c‖ ^ 2 ≤ ‖c‖ ^ d := pow_le_pow_right₀ (by linarith) hd
    linarith
  have hm : (‖c‖ / 3) * (1 + ‖c‖) ≤ max 1 ‖w‖ := by
    apply le_trans _ ((le_max_right 1 ‖w‖))
    nlinarith [mul_nonneg (norm_nonneg c) (show 0 ≤ ‖c‖ - 2 by linarith)]
  have hl := Real.log_le_log (by positivity : 0 < (‖c‖ / 3) * (1 + ‖c‖)) hm
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  have he := greenPotential_error d hd c w
  have h0 : criticalIter d c 0 = c := by simp [criticalIter, zero_pow hdpos.ne']
  have h1 : greenPotential d c c = (d : ℝ) * greenPotential d c 0 := by
    simpa only [h0] using greenPotential_step d hd c 0
  have h2 : greenPotential d c w = (d : ℝ)^2 * greenPotential d c 0 := by
    unfold w
    rw [greenPotential_step d hd c c, h1]
    ring
  change Real.log (‖c‖ / 3) + Real.log (1 + ‖c‖) ≤ logPlus w at hl
  rw [h2] at he
  linarith [le_abs_self (logPlus w - (d : ℝ)^2 * greenPotential d c 0)]

/-- Bounded parameter-potential sublevel sets are genuinely bounded. -/
theorem isBounded_parameterPotential_sublevel {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    Bornology.IsBounded {c | greenPotential d c 0 ≤ t} := by
  refine isBounded_iff_forall_norm_le.2 ⟨2 + 3 * Real.exp ((d : ℝ)^2 * t), ?_⟩
  intro c hc
  change greenPotential d c 0 ≤ t at hc
  by_cases h : 2 ≤ ‖c‖
  · have hl := (parameterPotential_large_lower hd h).trans
      (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    have hb := (Real.log_le_iff_le_exp (show 0 < ‖c‖ / 3 by positivity)).1 hl
    linarith
  · have he := Real.exp_pos ((d : ℝ)^2 * t)
    linarith [lt_of_not_ge h]

/-- The zero set of any proper nonnegative continuous potential on the
connected complex plane is connected if every positive level is preconnected.
This is the topological step needed after constructing the parameter Böttcher map. -/
theorem zeroSet_preconnected_of_levels {G : ℂ → ℝ} (hG : Continuous G)
    (hnonneg : ∀ c, 0 ≤ G c)
    (hbd : ∀ t : ℝ, Bornology.IsBounded {c | G c ≤ t})
    (hL : ∀ t > 0, IsPreconnected {c | G c = t}) :
    IsPreconnected {c | G c = 0} := by
  let K : Set ℂ := {c | G c = 0}
  have hKc : IsCompact K := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hG continuous_const) (hbd 0)).of_isClosed_subset
      (isClosed_eq hG continuous_const) (fun c hc => le_of_eq hc)
  apply isPreconnected_closed_iff.2
  intro A B hA hB hAB hA1 hB1
  by_contra hcon
  have hd : Disjoint (K ∩ A) (K ∩ B) := Set.disjoint_left.2 fun x h1 h2 => hcon ⟨x,h1.1,h1.2,h2.2⟩
  obtain ⟨V,W,hV,hW,hAV,hBW,hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hKc.inter_right hA) (hKc.inter_right hB) hd
  have hKVW : K ⊆ V ∪ W := fun x hx => (hAB hx).elim
    (fun h => Or.inl (hAV ⟨hx,h⟩)) (fun h => Or.inr (hBW ⟨hx,h⟩))
  obtain ⟨t, ht, htVW⟩ : ∃ t > 0, {c | G c ≤ t} ⊆ V ∪ W := by
    have hcompact : IsCompact ({c | G c ≤ 1} \ (V ∪ W)) :=
      (Metric.isCompact_of_isClosed_isBounded (isClosed_le hG continuous_const) (hbd 1)).diff (hV.union hW)
    rcases ({c | G c ≤ 1} \ (V ∪ W)).eq_empty_or_nonempty with hempty | hne
    · exact ⟨1,one_pos,sdiff_eq_empty.1 hempty⟩
    · obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn hne hG.continuousOn
      have h1 : 0 < G x := lt_of_le_of_ne (hnonneg _) fun h2 => hx.2 (hKVW h2.symm)
      refine ⟨min 1 (G x / 2),lt_min one_pos (by linarith),fun c hc => ?_⟩
      by_contra h2
      have hc' : G c ≤ min 1 (G x/2) := hc
      have h3 : G x ≤ G c := hmin ⟨hc'.trans (min_le_left _ _),h2⟩
      linarith [hc'.trans (min_le_right _ _)]
  have key : ∀ V W : Set ℂ, IsOpen V → IsOpen W → Disjoint V W →
      {c | G c ≤ t} ⊆ V ∪ W → {c | G c = t} ⊆ V → (K ∩ W).Nonempty → False := by
    rintro V W hV hW hVW h1 h2 ⟨x,hxK,hxW⟩
    have e1 : {c | G c ≤ t} ∩ W = {c | G c ≤ t} ∩ Vᶜ := by
      ext c
      exact ⟨fun h => ⟨h.1,fun h3 => Set.disjoint_left.1 hVW h3 h.2⟩,
        fun h => ⟨h.1,(h1 h.1).resolve_left h.2⟩⟩
    have e2 : {c | G c ≤ t} ∩ W = {c | G c < t} ∩ W := by
      ext c
      refine ⟨fun h => ⟨lt_of_le_of_ne h.1 fun h3 => Set.disjoint_left.1 hVW (h2 h3) h.2,h.2⟩,
        fun h => ⟨show G c ≤ t from le_of_lt (show G c < t from h.1),h.2⟩⟩
    have h3 : IsClopen ({c | G c ≤ t} ∩ W) := ⟨by rw [e1]; exact (isClosed_le hG continuous_const).inter hV.isClosed_compl,
      by rw [e2]; exact (isOpen_lt hG continuous_const).inter hW⟩
    have hx0 : G x = 0 := hxK
    have h4 := (isClopen_iff.1 h3).resolve_left (nonempty_iff_ne_empty.1
      ⟨x,by show G x ≤ t; rw [hx0]; exact ht.le,hxW⟩)
    have h5 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← h4]; exact (hbd t).subset inter_subset_left
    exact NormedSpace.unbounded_univ ℂ ℂ h5
  obtain ⟨a,haK,haA⟩ := hA1
  obtain ⟨b,hbK,hbB⟩ := hB1
  rcases (hL t ht).subset_or_subset hV hW hVW (fun c hc => htVW (le_of_eq hc)) with h | h
  · exact key V W hV hW hVW htVW h ⟨b,hbK,hBW ⟨hbK,hbB⟩⟩
  · exact key W V hW hV hVW.symm (by rwa [union_comm]) h ⟨a,haK,hAV ⟨haK,haA⟩⟩

/-- Once the actual positive parameter-equipotential levels are connected,
    the actual Multibrot parameter set is connected. The analytic level-set
    hypothesis is explicitly retained, not yet proved in this module. -/
theorem connected_multibrotSet_of_parameter_levels {d : ℕ} (hd : 2 ≤ d)
    (hL : ∀ t > 0, IsPreconnected {c | greenPotential d c 0 = t}) :
    IsConnected (multibrotSet d) := by
  refine ⟨⟨0,zero_mem_multibrotSet d⟩, ?_⟩
  have heq : multibrotSet d = {c | greenPotential d c 0 = 0} := by
    ext c; exact (greenPotential_zero_iff_mem hd).symm
  rw [heq]
  exact zeroSet_preconnected_of_levels (continuous_parameterPotential d hd)
    (fun c => greenPotential_nonneg d hd c 0) (isBounded_parameterPotential_sublevel hd) hL

end GeneralMultibrot
