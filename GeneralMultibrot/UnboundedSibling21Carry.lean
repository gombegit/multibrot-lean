/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling20Motion
public import GeneralMultibrot.ActualHolomorphicMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot (f)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp)
open GeneralMultibrot.ActualSibling20
open GeneralMultibrot.FiniteRootSheets
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
section sheets
variable {Pm : Type*} [TopologicalSpace Pm]

/-- Two continuous selections of a finite set that depends continuously on the parameter agree along a path, if they agree
at one point of it. -/
lemma section_unique {D : Set Pm} {n : ℕ} {V : Pm → Set ℂ}
    (hloc : ∀ x ∈ D, ∃ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ (∀ i, ContinuousOn (u i) U) ∧
      (∀ s ∈ U, V s = range fun i => u i s) ∧ ∀ s ∈ U, ∀ i j, u i s = u j s → i = j)
    {γ : ℝ → Pm} (hγ : Continuous γ) (hγD : ∀ d, γ d ∈ D) {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (haV : ∀ d, a d ∈ V (γ d)) (hbV : ∀ d, b d ∈ V (γ d)) {d₀ : ℝ} (h0 : a d₀ = b d₀) : ∀ d, a d = b d := by
  have hcl : IsClosed {d | a d = b d} := isClosed_eq ha hb
  have near : ∀ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U → (∀ i, ContinuousOn (u i) U) →
      (∀ s ∈ U, V s = range fun i => u i s) → (∀ s ∈ U, ∀ i j, u i s = u j s → i = j) → ∀ (a : ℝ → ℂ), Continuous a →
      (∀ d, a d ∈ V (γ d)) → ∀ d, γ d ∈ U → ∀ i, a d = u i (γ d) → ∀ᶠ d' in 𝓝 d, a d' = u i (γ d') := by
    intro U u hU hc hV hinj a ha haV d hd i hi
    have h3 : ∀ᶠ s in 𝓝 d, ∀ j, j ≠ i → a s ≠ u j (γ s) := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · have hcj : ContinuousAt (fun s => u j (γ s)) d :=
          ContinuousAt.comp (g := u j) (f := γ) ((hc j).continuousAt (hU.mem_nhds hd)) hγ.continuousAt
        exact ((ha.continuousAt.sub hcj).eventually_ne (sub_ne_zero.2 fun h => hj (hinj _ hd _ _ (by beta_reduce at h; rw [← h, hi])))).mono
          fun _ h _ => sub_ne_zero.1 h
    filter_upwards [h3, hγ.continuousAt.eventually (hU.mem_nhds hd)] with s h4 h5
    have h6 := haV s
    rw [hV _ h5] at h6
    obtain ⟨j, hj⟩ := h6
    by_cases hji : j = i
    · rw [← hji]; exact hj.symm
    · exact absurd hj.symm (h4 j hji)
  have hop : IsOpen {d | a d = b d} := by
    rw [isOpen_iff_mem_nhds]
    intro d hd
    obtain ⟨U, u, hU, hxU, -, hc, hV, hinj⟩ := hloc _ (hγD d)
    have h1 := haV d
    rw [hV _ hxU] at h1
    obtain ⟨i, hi⟩ := h1
    filter_upwards [near U u hU hc hV hinj a ha haV d hxU i hi.symm, near U u hU hc hV hinj b hb hbV d hxU i
      ((show a d = b d from hd) ▸ hi.symm)] with s h2 h3
    show a s = b s
    rw [h2, h3]
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨d₀, h0⟩
  intro d
  have h2 : d ∈ {d | a d = b d} := by rw [this]; trivial
  exact h2

end sheets
/-- Displacement of a holomorphic function that omits `0` and `1` (Lemma 20.1(c), with Schottky's theorem). -/
lemma disp {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (h01 : ∀ w ∈ ball (0 : ℂ) ρ, g w ≠ 0 ∧ g w ≠ 1) {v : ℂ} (hv : ‖v‖ < ρ / 4) (h1 : ‖g v‖ ≤ 1) :
    ‖g 0 - g v‖ ≤ 8 * Sc / ρ * ‖v‖ := by
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, v + (ρ / 2 : ℝ) * z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hbd : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖g (v + (ρ / 2 : ℝ) * z)‖ ≤ Sc := fun z hz => by
    refine hSc (fun z => g (v + (ρ / 2 : ℝ) * z)) (hg.comp (by fun_prop) hmap) (fun z hz => h01 _ (hmap z hz)) (by simpa using h1) z ?_
    rw [mem_ball_zero_iff] at hz; exact hz.le
  have hρ' : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (ρ / 2 : ℝ) ≠ 0)
  have hn : ‖-v / (ρ / 2 : ℝ)‖ = ‖v‖ / (ρ / 2) := by rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz : -v / (ρ / 2 : ℝ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hn, div_lt_iff₀ (by positivity)]; linarith
  have h2 := ElementarySchottkyConsequences.osc (g := fun z => g (v + (ρ / 2 : ℝ) * z))
    ((hg.comp (by fun_prop) hmap).mono (ball_subset_ball (by norm_num))) hbd hz
  have e : v + (ρ / 2 : ℝ) * (-v / (ρ / 2 : ℝ)) = 0 := by rw [mul_div_cancel₀ _ hρ']; ring
  simp only [e, mul_zero, add_zero, sub_zero] at h2
  rw [hn] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

section
variable (R : Rec) {D : Set ℂ} {J : ℕ}

lemma u_diffOn (hc : DifferentiableOn ℂ R.c D) : DifferentiableOn ℂ (fun w => R.comp.u J w) D := by
  refine (iter_diffOn hc (differentiableOn_const 0) (R.n * J)).congr fun w _ => ?_
  rw [Rec.comp_u]; rfl

lemma e_diffOn (hc : DifferentiableOn ℂ R.c D) : DifferentiableOn ℂ (fun w => R.comp.e J w) D := by
  refine ((iter_diffOn hc (differentiableOn_const 0) (R.n * J + R.h)).sub
    (iter_diffOn hc (differentiableOn_const 0) (R.n * J))).congr fun w _ => ?_
  simp only [Comp.e, Rec.comp_u, Rec.comp_uh]; rfl

lemma pos_diffOn (hc : DifferentiableOn ℂ R.c D) (he : ∀ w ∈ D, R.comp.e J w ≠ 0) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y D) :
    DifferentiableOn ℂ (fun w => pos R.comp J w (y w)) D :=
  (hy.sub (u_diffOn R hc)).div (e_diffOn R hc) he

lemma pos_inj {w : ℂ} (he : R.comp.e J w ≠ 0) {x y : ℂ} (h : pos R.comp J w x = pos R.comp J w y) : x = y := by
  rw [← SibP.ch_pos he x, h, SibP.ch_pos he]

/-- **The marked points** (proof of Lemma 20.1(a)): the points `z_0, ..., z_N`, written in the chart at `J`, move over the
disk `D(0, ρ)` on which they are distinct, and by Słodkowski's theorem this motion extends to the sphere. -/
lemma marks {ρ : ℝ} (hρ : 0 < ρ) (hc : DifferentiableOn ℂ R.c (ball 0 ρ))
    (he : ∀ w ∈ ball (0 : ℂ) ρ, R.comp.e J w ≠ 0) {N : ℕ}
    (hinj : ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ≤ N, ∀ b ≤ N, R.z w a = R.z w b → a = b) :
    ∃ M : Slod.Motion, ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ≤ N, M.H (w / ρ) (pos R.comp J 0 (R.z 0 a)) = pos R.comp J w (R.z w a) := by
  classical
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hmap : ∀ s ∈ ball (0 : ℂ) 1, ρ * s ∈ ball (0 : ℂ) ρ := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  set S : Set ℂ := {x | ∃ a ≤ N, pos R.comp J 0 (R.z 0 a) = x}
  set m : ℂ → ℂ → ℂ := fun s p => if h : ∃ a ≤ N, pos R.comp J 0 (R.z 0 a) = p then pos R.comp J (ρ * s) (R.z (ρ * s) h.choose) else p with hm
  have hm1 : ∀ s, ∀ a ≤ N, m s (pos R.comp J 0 (R.z 0 a)) = pos R.comp J (ρ * s) (R.z (ρ * s) a) := fun s a ha => by
    have h : ∃ b ≤ N, pos R.comp J 0 (R.z 0 b) = pos R.comp J 0 (R.z 0 a) := ⟨a, ha, rfl⟩
    have h2 := h.choose_spec
    have h3 := hinj 0 h0 _ h2.1 _ ha (pos_inj R (he 0 h0) h2.2)
    simp only [hm, h, dite_true]
    rw [h3]
  obtain ⟨M, hM⟩ := Slod.exists_motion (A:=S) (m:=m) ⟨(by
    rintro _ ⟨a, ha, rfl⟩; rw [hm1 _ a ha, mul_zero]), (by
    rintro _ ⟨a, ha, rfl⟩
    have h2 : DifferentiableOn ℂ (fun w => pos R.comp J w (R.z w a)) (ball 0 ρ) :=
      pos_diffOn R hc he (iter_diffOn hc (differentiableOn_const 0) a)
    exact (h2.comp (f := fun s : ℂ => (ρ : ℂ) * s) (by fun_prop) hmap).congr fun s _ => hm1 s a ha), (by
    rintro s hs _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hm1 s a ha, hm1 s b hb] at hab
    rw [hinj _ (hmap s hs) a ha b hb (pos_inj R (he _ (hmap s hs)) hab)])⟩
  refine ⟨M, fun w hw a ha => ?_⟩
  have h1 : w / ρ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hw
  rw [hM _ h1 _ ⟨a, ha, rfl⟩, hm1 _ a ha, mul_div_cancel₀ _ hρc]

end

lemma ch_diffOn (R : Rec) {D : Set ℂ} {J : ℕ} (hc : DifferentiableOn ℂ R.c D) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y D) :
    DifferentiableOn ℂ (fun w => R.comp.ch J w (y w)) D :=
  (u_diffOn R hc).add ((e_diffOn R hc).mul hy)

lemma pos_ch {c : Comp} {j : ℕ} {v : ℂ} (he : c.e j v ≠ 0) (x : ℂ) : pos c j v (c.ch j v x) = x := by
  rw [pos, Comp.ch, add_sub_cancel_left, mul_div_cancel_left₀ _ he]

/-- a point is `0` or `1` in the chart at `J` iff it is `z_{Jn}` or `z_{Jn+h}` -/
lemma pos_z (R : Rec) {J : ℕ} {w : ℂ} (he : R.comp.e J w ≠ 0) :
    pos R.comp J w (R.z w (R.n * J)) = 0 ∧ pos R.comp J w (R.z w (R.n * J + R.h)) = 1 := by
  constructor
  · rw [pos, Rec.comp_u, sub_self, zero_div]
  · rw [pos, ← Rec.comp_uh, div_eq_one_iff_eq he]; rfl

set_option maxHeartbeats 800000 in
/-- **Carrying two points of the orbit to the root** (Lemma 20.1 for `K = J`, and its use in the proof of Lemma 20.2).
`Q d` and `P d = F^{2J}(Q d)` depend continuously on `d` at the parameter `v d`; `P d` is not one of the points
`z_0, ..., z_{4Jn}`. Then there are points `Q0 d`, `P0 d` at `v = 0`, continuous in `d`, with `F_*^{2J}(Q0 d) = P0 d` whose positions
in the chart at `J` differ from those of `Q d`, `P d` by `O(|v d|/ρ)`. The paper takes `Q0 = H_v⁻¹(Q)`, `P0 = h_v⁻¹(P)`; here
`P0` is the same and `Q0` is the continuation of `Q` as a preimage of `h_w(P0)`. -/
theorem carry (R : Rec) {J : ℕ} (hJ : 1 ≤ J) {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc)
    (hc : DifferentiableOn ℂ R.c (ball 0 ρ)) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ≤ 4 * J * R.n, ∀ b ≤ 4 * J * R.n, R.z w a = R.z w b → a = b)
    {v P Q : ℝ → ℂ} (hv : Continuous v) (hvρ : ∀ d, ‖v d‖ < ρ / 4) (hQc : Continuous Q)
    (hPQ : ∀ d, (f (R.c (v d)))^[R.n * (2 * J)] (Q d) = P d) (hPz : ∀ d, ∀ a ≤ 4 * J * R.n, P d ≠ R.z (v d) a)
    (hQ1 : ∀ d, ‖pos R.comp J (v d) (Q d)‖ ≤ 1) (hP1 : ∀ d, ‖pos R.comp J (v d) (P d)‖ ≤ 1) :
    ∃ Q0 P0 : ℝ → ℂ, Continuous Q0 ∧ R.comp.e J 0 ≠ 0 ∧ ∀ d, (f (R.c 0))^[R.n * (2 * J)] (Q0 d) = P0 d ∧ R.comp.e J (v d) ≠ 0 ∧
      ‖pos R.comp J 0 (Q0 d) - pos R.comp J (v d) (Q d)‖ ≤ 8 * Sc / ρ * ‖v d‖ ∧
      ‖pos R.comp J 0 (P0 d) - pos R.comp J (v d) (P d)‖ ≤ 8 * Sc / ρ * ‖v d‖ := by
  have hn : 1 ≤ R.n := by omega
  have hJn : R.n * J = J * R.n := mul_comm _ _
  have hJn1 : R.n ≤ J * R.n := Nat.le_mul_of_pos_left _ hJ
  have h4 : 4 * J * R.n = 4 * (J * R.n) := by ring
  have h2 : R.n * (2 * J) = 2 * (J * R.n) := by ring
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hvD : ∀ d, v d ∈ ball (0 : ℂ) ρ := fun d => by rw [mem_ball_zero_iff]; linarith [hvρ d]
  have he : ∀ w ∈ ball (0 : ℂ) ρ, R.comp.e J w ≠ 0 := fun w hw hw0 => by
    have h1 : R.z w (R.n * J + R.h) = R.z w (R.n * J) := by
      rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at hw0; exact hw0
    have := hinj w hw _ (by omega) _ (by omega) h1
    omega
  obtain ⟨M, hM⟩ := marks R (J := J) hρ hc he hinj
  have hs1 : ∀ w ∈ ball (0 : ℂ) ρ, w / ρ ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hw
  have hu := u_diffOn R (J := J) hc
  have hee := e_diffOn R (J := J) hc
  have hPc : Continuous P := by
    have h1 : Continuous fun d => (f (R.c (v d)))^[R.n * (2 * J)] (Q d) :=
      (continuous_orbitPoint_joint Deg.d (R.n * (2 * J))).comp (f := fun d => (R.c (v d), Q d))
        ((hc.continuousOn.comp_continuous hv hvD).prodMk hQc)
    exact h1.congr hPQ
  have hposP : Continuous fun d => pos R.comp J (v d) (P d) :=
    (hPc.sub (hu.continuousOn.comp_continuous hv hvD)).div (hee.continuousOn.comp_continuous hv hvD) fun d => he _ (hvD d)
  -- the point `x₀`
  set x₀ : ℝ → ℂ := fun d => (M.H (v d / ρ)).symm (pos R.comp J (v d) (P d)) with hx₀
  have hx₀c : Continuous x₀ :=
    M.cont_symm.comp_continuous (f := fun d => ((v d / ρ, pos R.comp J (v d) (P d)) : ℂ × ℂ)) ((hv.div_const _).prodMk hposP)
      fun d => ⟨hs1 _ (hvD d), trivial⟩
  have hx₀v : ∀ d, M.H (v d / ρ) (x₀ d) = pos R.comp J (v d) (P d) := fun d => Homeomorph.apply_symm_apply _ _
  have hx₀z : ∀ d, ∀ a ≤ 4 * J * R.n, x₀ d ≠ pos R.comp J 0 (R.z 0 a) := fun d a ha h => by
    have h3 := hx₀v d
    rw [h, hM _ (hvD d) a ha] at h3
    exact hPz d a ha (pos_inj R (he _ (hvD d)) h3).symm
  -- the target
  set T : ℂ × ℝ → ℂ := fun p => R.comp.ch J p.1 (M.H (p.1 / ρ) (x₀ p.2)) with hT
  set D : Set (ℂ × ℝ) := ball 0 ρ ×ˢ univ with hD
  have hDo : IsOpen D := isOpen_ball.prod isOpen_univ
  have hDc : Convex ℝ D := (convex_ball _ _).prod convex_univ
  have hcD : ContinuousOn (fun p : ℂ × ℝ => R.c p.1) D := hc.continuousOn.comp continuousOn_fst fun p hp => hp.1
  have hHc : ContinuousOn (fun p : ℂ × ℝ => M.H (p.1 / ρ) (x₀ p.2)) D :=
    M.cont.comp (f := fun p : ℂ × ℝ => ((p.1 / ρ, x₀ p.2) : ℂ × ℂ))
      ((continuous_fst.div_const _).prodMk (hx₀c.comp continuous_snd)).continuousOn fun p hp => ⟨hs1 _ hp.1, trivial⟩
  have hfst : MapsTo (fun p : ℂ × ℝ => p.1) D (ball 0 ρ) := fun p hp => hp.1
  have hTc : ContinuousOn T D := by
    have a1 : ContinuousOn (fun p : ℂ × ℝ => R.comp.u J p.1) D := hu.continuousOn.comp continuousOn_fst hfst
    have a2 : ContinuousOn (fun p : ℂ × ℝ => R.comp.e J p.1) D := hee.continuousOn.comp continuousOn_fst hfst
    exact a1.add (a2.mul hHc)
  have hTv : ∀ d, T (v d, d) = P d := fun d => by
    show R.comp.ch J (v d) (M.H (v d / ρ) (x₀ d)) = P d
    rw [hx₀v d, SibP.ch_pos (he _ (hvD d))]
  have hTz : ∀ p ∈ D, ∀ a ≤ 4 * J * R.n, T p ≠ R.z p.1 a := fun p hp a ha h => by
    have h3 : M.H (p.1 / ρ) (x₀ p.2) = pos R.comp J p.1 (R.z p.1 a) := by rw [← h]; exact (pos_ch (he _ hp.1) _).symm
    rw [← hM _ hp.1 a ha] at h3
    exact hx₀z p.2 a ha ((M.H (p.1 / ρ)).injective h3)
  have hs : ∀ p ∈ D, ∀ y, (f (R.c p.1))^[R.n * (2 * J)] y = T p → deriv (f (R.c p.1))^[R.n * (2 * J)] y ≠ 0 := fun p hp y hy hd => by
    obtain ⟨a, ha, h1⟩ := SibP.crit_pt hd
    refine hTz p hp (R.n * (2 * J) - a) (by omega) ?_
    calc T p = (f (R.c p.1))^[R.n * (2 * J)] y := hy.symm
      _ = (f (R.c p.1))^[R.n * (2 * J) - a] ((f (R.c p.1))^[a] y) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
      _ = R.z p.1 (R.n * (2 * J) - a) := by rw [h1]; rfl
  have hloc := ActualSibling20.sheets hDo hcD hTc (R.n * (2 * J)) hs
  obtain ⟨y, hyc, hy0, hyV⟩ := FiniteRootSheets.exists_section hDo hDc hloc (x₀ := (v 0, 0)) (z₀ := Q 0) ⟨hvD 0, trivial⟩
    (by show (f (R.c (v 0)))^[R.n * (2 * J)] (Q 0) = T (v 0, 0); rw [hTv, hPQ])
  have hyQ : ∀ d, y (v d, d) = Q d := section_unique hloc (γ := fun d => (v d, d)) (by fun_prop) (fun d => ⟨hvD d, trivial⟩)
    (hyc.comp_continuous (by fun_prop) fun d => ⟨hvD d, trivial⟩) hQc (fun d => hyV _ ⟨hvD d, trivial⟩)
    (fun d => by show (f (R.c (v d)))^[R.n * (2 * J)] (Q d) = T (v d, d); rw [hTv, hPQ]) hy0
  refine ⟨fun d => y (0, d), fun d => T (0, d), hyc.comp_continuous (by fun_prop) fun d => ⟨h0, trivial⟩, he 0 h0,
    fun d => ⟨hyV (0, d) ⟨h0, trivial⟩, he _ (hvD d), ?_, ?_⟩⟩
  · -- the displacement of `Q`
    have hin : ∀ w ∈ ball (0 : ℂ) ρ, (w, d) ∈ D := fun w hw => ⟨hw, trivial⟩
    have hTd : DifferentiableOn ℂ (fun w => T (w, d)) (ball 0 ρ) :=
      ch_diffOn R hc ((M.hol (x₀ d)).comp (f := fun w : ℂ => w / ρ) (by fun_prop) hs1)
    have hyd : DifferentiableOn ℂ (fun w => y (w, d)) (ball 0 ρ) :=
      ActualSibling20.sol_diff isOpen_ball hc hTd (hyc.comp (by fun_prop) hin) (fun w hw => hyV _ (hin w hw))
        fun w hw => hs _ (hin w hw) _ (hyV _ (hin w hw))
    have h3 := disp hρ hSc (g := fun w => pos R.comp J w (y (w, d))) (pos_diffOn R hc he hyd) (fun w hw => ?_) (hvρ d)
      (by simp only [hyQ d]; exact hQ1 d)
    · simpa only [hyQ d] using h3
    · have hw' := hin w hw
      have hV : (f (R.c w))^[R.n * (2 * J)] (y (w, d)) = T (w, d) := hyV _ hw'
      have hpz := pos_z R (he w hw)
      have key : ∀ a, R.n * (2 * J) + a ≤ 4 * J * R.n → y (w, d) ≠ R.z w a := fun a ha h => by
        refine hTz _ hw' _ ha ?_
        rw [← hV, h, Rec.z, Rec.z, ← Function.iterate_add_apply]
      refine ⟨fun h => key (R.n * J) (by omega) ?_, fun h => key (R.n * J + R.h) (by omega) ?_⟩
      · exact pos_inj R (he w hw) (by rw [hpz.1]; exact h)
      · exact pos_inj R (he w hw) (by rw [hpz.2]; exact h)
  · have h3 := disp hρ hSc (g := fun w => M.H (w / ρ) (x₀ d)) ((M.hol (x₀ d)).comp (f := fun w : ℂ => w / ρ) (by fun_prop) hs1)
      (fun w hw => ?_) (hvρ d) (by simp only [hx₀v d]; exact hP1 d)
    · simp only [hx₀v d] at h3
      have e : pos R.comp J 0 (T (0, d)) = M.H (0 / ρ) (x₀ d) := pos_ch (he 0 h0) _
      rw [e]; exact h3
    · have hpz := pos_z R (he w hw)
      constructor
      · intro h
        rw [← hpz.1, ← hM w hw _ (by omega)] at h
        exact hx₀z d _ (by omega) ((M.H (w / ρ)).injective h)
      · intro h
        rw [← hpz.2, ← hM w hw _ (by omega)] at h
        exact hx₀z d _ (by omega) ((M.H (w / ρ)).injective h)


end GeneralMultibrot.ActualSibling21
