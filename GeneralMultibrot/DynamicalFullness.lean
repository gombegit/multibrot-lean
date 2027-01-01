module

public import GeneralMultibrot.FilledJulia
public import GeneralMultibrot.Fullness

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot

/-- Any exterior of a nonnegative-radius disk in the complex plane is preconnected. -/
theorem exterior_preconnected (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {z : ℂ | R < ‖z‖} := by
  let S : Set (ℝ × ℂ) := Ioi R ×ˢ sphere 0 1
  let g : ℝ × ℂ → ℂ := fun p => (p.1 : ℂ) * p.2
  have hS : IsPreconnected S := isPreconnected_Ioi.prod (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1)
  have hg : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hEq : g '' S = {z : ℂ | R < ‖z‖} := by
    ext c
    constructor
    · rintro ⟨⟨r,u⟩, h, rfl⟩
      have hr : R < r := h.1
      have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 h.2
      change R < ‖(r : ℂ) * u‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR.trans_lt hr), hu, mul_one]
      exact hr
    · intro hc
      change R < ‖c‖ at hc
      have hn : 0 < ‖c‖ := hR.trans_lt hc
      have hnC : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      refine ⟨(‖c‖, c / (‖c‖ : ℂ)), ⟨hc, ?_⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.2
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']
      · dsimp [g]; field_simp
  rw [← hEq]
  exact hS.image _ hg.continuousOn

/-- A modulus superlevel set of an entire function has no bounded connected
    component, by the maximum modulus principle. -/
theorem entire_superlevel_component_unbounded {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t : ℝ} {x : ℂ} (hx : t < ‖f x‖) :
    ¬ Bornology.IsBounded (connectedComponentIn {z | t < ‖f z‖} x) := by
  let _ : LocallyConnectedSpace ℂ := complex_locallyConnected
  intro hbd
  let U : Set ℂ := {z | t < ‖f z‖}
  let V := connectedComponentIn U x
  have hU : IsOpen U := isOpen_lt continuous_const hf.continuous.norm
  have hV : IsOpen V := hU.connectedComponentIn
  have hcl : closure V ⊆ V ∪ Uᶜ := by
    simpa [V] using CutTopology.closure_comp (X := ℂ) hU.isClosed_compl x
  have hfront : ∀ z ∈ frontier V, ‖f z‖ ≤ t := by
    intro z hz
    rcases hcl (frontier_subset_closure hz) with hv | hu
    · have : z ∈ interior V := by rwa [hV.interior_eq]
      exact (hz.2 this).elim
    · change ¬ (t < ‖f z‖) at hu
      exact not_lt.mp hu
  have hdc : DiffContOnCl ℂ f V := hf.diffContOnCl
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hdc hfront
    (subset_closure (mem_connectedComponentIn hx))
  exact (not_le_of_gt hx) hmax

/-- If an entire-function modulus superlevel set contains an exterior disk,
    it is preconnected. Every component is unbounded and hence meets that same
    preconnected exterior. -/
theorem entire_superlevel_preconnected {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (hR : 0 ≤ R) {t : ℝ}
    (hE : {z : ℂ | R < ‖z‖} ⊆ {z | t < ‖f z‖}) :
    IsPreconnected {z | t < ‖f z‖} := by
  let b : ℂ := (R+1 : ℝ)
  have hbE : b ∈ {z : ℂ | R < ‖z‖} := by
    change R < ‖((R+1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine isPreconnected_of_forall b ?_
  intro c hc
  let U : Set ℂ := {z | t < ‖f z‖}
  let V := connectedComponentIn U c
  have hub := entire_superlevel_component_unbounded hf hc
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ V, R < ‖z‖ := by
    by_contra h
    apply hub
    apply isBounded_iff_forall_norm_le.2
    refine ⟨R, ?_⟩
    intro z hz
    exact not_lt.mp (fun hlt => h ⟨z,hz,hlt⟩)
  have hside := (exterior_preconnected R hR).subset_connectedComponentIn hz' hE
  have h3 : b ∈ V := by
    change b ∈ connectedComponentIn U c
    rw [connectedComponentIn_eq hz]
    exact hside hbE
  exact ⟨V, connectedComponentIn_subset _ _, h3, mem_connectedComponentIn hc,
    isPreconnected_connectedComponentIn⟩

/-- For an actual unicritical map the dynamical plane filled set is full:
    the complement is connected. It may itself be disconnected. -/
theorem filledJuliaSet_compl_connected {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    IsConnected (filledJuliaSet d c)ᶜ := by
  let R : ℝ := 2 + ‖c‖
  let U : ℕ → Set ℂ := fun n => {z | R < ‖(criticalIter d c)^[n] z‖}
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hE (n : ℕ) : {z : ℂ | R < ‖z‖} ⊆ U n := by
    intro z hz
    change R < ‖z‖ at hz
    change R < ‖(criticalIter d c)^[n] z‖
    have he := escape hd (c := c) (z := z) (r := 1) le_rfl
      (by dsimp [R] at hz; linarith) (by dsimp [R] at hz; linarith [norm_nonneg c]) n
    simp only [one_pow, one_mul] at he
    exact hz.trans_le he
  have hU (n : ℕ) : IsPreconnected (U n) := by
    have hD : Differentiable ℂ (criticalIter d c) := by
      unfold criticalIter
      exact (differentiable_id.pow d).add_const c
    exact entire_superlevel_preconnected (hD.iterate n) hR (hE n)
  have hEq : (filledJuliaSet d c)ᶜ = ⋃ n, U n := by
    ext z
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hz
      by_contra hn
      apply hz
      change Bornology.IsBounded (Set.range fun n : ℕ => (criticalIter d c)^[n] z)
      apply isBounded_iff_forall_norm_le.2
      refine ⟨R, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact not_lt.mp (fun hlt => hn ⟨n,hlt⟩)
    · rintro ⟨n,hn⟩ hz
      have h0 := (mem_filledJuliaSet_iff_green hd).1 hz
      have hg : greenPotential d c ((criticalIter d c)^[n] z) = 0 := by
        rw [greenPotential_iterate d hd c z n,h0,mul_zero]
      have hmem := (mem_filledJuliaSet_iff_green hd).2 hg
      have hb := filledJuliaSet_subset_closedBall hd c hmem
      rw [mem_closedBall_zero_iff] at hb
      dsimp [U, R] at hn
      linarith
  rw [hEq]
  let b : ℂ := (R+1 : ℝ)
  have hb : b ∈ {z : ℂ | R < ‖z‖} := by
    change R < ‖((R+1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  exact ⟨⟨b, mem_iUnion.2 ⟨0,hE 0 hb⟩⟩,
    isPreconnected_iUnion ⟨b,mem_iInter.2 fun n => hE n hb⟩ hU⟩

end GeneralMultibrot
