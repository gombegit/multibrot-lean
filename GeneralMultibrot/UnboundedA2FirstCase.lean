/-
Private GeneralMultibrot research development.
General-degree A.2 first-case critical value separation, adapted from
Kurik MLC/LemmaA2.lean §11 Steps4--5, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
The actual d-fold fan replaces quadratic negation; all roots of unity
encountered during inverse transport are retained.
-/
module
public import GeneralMultibrot.UnboundedA2CaseGeometry

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
section one
variable {T : CuspTheory} {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K ρ₀ C r : ℝ}

lemma FirstAt.mono {ε ε₁ ε₂ : ℝ} (h : FirstAt T B ε ε₁) (h2 : ε₂ ≤ ε₁) : FirstAt T B ε ε₂ := fun Y v ha hb => by
  obtain ⟨h3, m, t, ht, h4⟩ := h Y v ha hb
  exact ⟨h3, m, t, by linarith, h4⟩

lemma exists_nearest (hp : 2 ≤ p) (m : ℕ) : ∃ z ∈ pts B, z ≠ pt B m ∧ ‖z - pt B m‖ = sp B m := by
  obtain ⟨w, hw, hwm⟩ := exists_other (B := B) hp m
  have hf : (pts B \ {pt B m}).Finite := (pts_finite B).subset sdiff_subset
  obtain ⟨z, hz, hz'⟩ := hf.isCompact.exists_infDist_eq_dist ⟨w, hw, hwm⟩ (pt B m)
  exact ⟨z, hz.1, hz.2, by rw [sp, hz', dist_comm, dist_eq_norm]⟩

variable (F : Frame B K ρ₀ C r)
include F

open Classical in
/-- `dist(b_m, -B) ≥ c₁₂ s_m`, from the bound (A.3) for the costs of the full preimage. -/
lemma Frame.rot_apart (hμ : ‖B.mult‖ ≤ 2) {C₀ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (h21 : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e)
    (h24 : ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂) (ζ : ℂ) (hζ : ζ^Deg.d=1) (hζ1 : ζ≠1) (m m' : ℕ) :
    Real.exp (-(Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)) / C₀ * sp B m ≤ ‖pt B m - ζ*pt B m'‖ := by
  set E := bfin B
  set E' := preim c (insert c E)
  have hE : 2 ≤ E.card := by rw [card_bfin]; exact F.hp
  have hmem : ∀ i, B.b i ∈ E := fun i => (mem_bfin B).2 (mem_range_self i)
  have hsub : E ⊆ E' := fun y hy => mem_preim.2 (Finset.mem_insert_of_mem ((mem_bfin B).2 (iter_mem ((mem_bfin B).1 hy) 1)))
  have h1 : T.cost E E' (pt B m) ≤ Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂ := by
    have h2 : T.cost E (insert c E) (pt B m) + T.cost E E' (pt B m) ≤ _ :=
      (Finset.single_le_sum (f := fun i => T.cost E (insert c E) (B.b i) + T.cost E E' (B.b i)) (fun i _ =>
        add_nonneg (CuspTheory.cost_nonneg hE (hmem i) (Finset.subset_insert _ _)) (CuspTheory.cost_nonneg hE (hmem i) hsub))
        (Finset.mem_univ (m : ZMod p))).trans h24
    have h3 := CuspTheory.cost_nonneg (T := T) hE (hmem (m : ZMod p)) (Finset.subset_insert c E)
    have h4 : Real.log ‖B.mult‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 F.mult_ne) hμ
    change T.cost E (insert c E) (B.b m) + T.cost E E' (B.b m) ≤ _ at h2
    change T.cost E E' (B.b m) ≤ _
    linarith
  have hE' : 2 ≤ E'.card := hE.trans (Finset.card_le_card hsub)
  have hpE : pt B m ∈ E := hmem _
  have h2 := (h21 E _ hE hpE).1
  rw [esp_bfin, CuspTheory.R_eq_cost hE hpE hsub] at h2
  have h3 := (h21 E' _ hE' (hsub hpE)).2
  have h4 : ζ*pt B m' ∈ E' := mem_preim.2 (Finset.mem_insert_of_mem ((mem_bfin B).2 (by
    rw [show f c (ζ*pt B m')=f c (pt B m') by rw [f_eq,f_eq,mul_pow,hζ,one_mul]]
    exact iter_mem (pt_mem B m') 1)))
  have h5 : ζ*pt B m' ≠ pt B m := fun h => by
    have h6 : f c (pt B m') = f c (pt B m) := by rw [←h,f_eq,f_eq,mul_pow,hζ,one_mul]
    rw [← pt_step, ← pt_step, pt_eq_iff] at h6
    have h7 : m' + 1 ≡ m + 1 [MOD p] := h6
    have h8 : pt B m' = pt B m := pt_eq_iff B |>.2 (Nat.ModEq.add_right_cancel' 1 h7)
    rw [h8] at h
    apply hζ1
    exact mul_right_cancel₀ (B.b_ne F.mult_ne _) (by simpa using h : ζ*pt B m=1*pt B m)
  have h6 := esp_le h4 h5
  set S := Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂
  have h7 : sp B m ≤ C₀ * ‖pt B m - ζ*pt B m'‖ * Real.exp S := by
    refine h2.trans ?_
    have : 0 ≤ T.R E' (pt B m) := norm_nonneg _
    have h8 : T.R E' (pt B m) ≤ C₀ * ‖pt B m - ζ*pt B m'‖ := h3.trans (by gcongr)
    gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **Step 4: separation holds.** -/
theorem Frame.step4 {c₁₂ c' α δ ε₀ h : ℝ} (hc₁₂ : 0 < c₁₂) (hneg : ∀ ζ : ℂ, ζ^Deg.d=1→ζ≠1→∀ m m', c₁₂ * sp B m ≤ ‖pt B m - ζ*pt B m'‖)
    (hα : 0 < α) (hhit : ∀ x : ℂ, ‖x‖ < α * r → ∀ l ≤ p, (f c)^[l] x ∉ pts B)
    (h3 : ∀ l, 1 ≤ l → l ≤ p → (∀ m, c₁₂ / 2 * sp B m ≤ ‖(f c)^[l] 0 - pt B m‖) →
      ∀ D, (∀ m, D ≤ ‖(f c)^[l] 0 - pt B m‖) → c' * D ≤ ‖Pil c l‖ * r ^ Deg.d)
    (hε₀ : (2 * (4:ℝ)^Deg.d) * ε₀ < α ^ Deg.d * (c' * c₁₂))
    (hsmall : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ δ →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ ε₀)
    (hh : 0 < h) (hh1 : C * (C * h) < ρ₀) (hh2 : C * h ≤ c₁₂ / 2) (hh3 : C * h ≤ δ) (hh4 : C * h < (1 + K)⁻¹) :
    ∀ l, 1 ≤ l → l ≤ p → ∀ m, h * sp B m ≤ ‖(f c)^[l] 0 - pt B m‖ := by
  intro l₁ hl₁ hl₁p m₁
  by_contra hcon
  push Not at hcon
  have hC := F.C_pos
  have hCh : 0 < C * h := by positivity
  have hhC : h ≤ C * h := le_mul_of_one_le_left hh.le F.hC
  have hChρ : C * h < ρ₀ := lt_of_le_of_lt (le_mul_of_one_le_left hCh.le F.hC) hh1
  set z : ℕ → ℂ := fun i => (f c)^[i] 0 with hz
  set M := m₁ + p
  have hM : pt B M = pt B m₁ := pt_add_p B m₁
  have hsM : sp B M = sp B m₁ := by rw [sp, sp, hM]
  -- follow `z_{l₁}` backwards along the cycle, for `d` steps
  let Q : ℕ → Prop := fun d => ‖z (l₁ - d) - pt B (M - d)‖ ≤ C * h * sp B (M - d)
  have hQ0 : Q 0 := by
    simp only [Q, Nat.sub_zero]
    rw [hM, hsM]
    exact hcon.le.trans (mul_le_mul_of_nonneg_right hhC (F.sp_pos _).le)
  have hQl : ∃ d, d ≤ l₁ ∧ ¬ Q d := ⟨l₁, le_rfl, fun h0 => by
    simp only [Q, Nat.sub_self] at h0
    have h1 := (F.zero_apart (M - l₁)).trans h0
    exact absurd (le_of_mul_le_mul_right h1 (F.sp_pos _)) (not_le.2 hh4)⟩
  classical
  obtain ⟨d, ⟨hdl, hd⟩, hmin⟩ : ∃ d, (d ≤ l₁ ∧ ¬ Q d) ∧ ∀ e < d, Q e := by
    refine ⟨Nat.find hQl, Nat.find_spec hQl, fun e he => ?_⟩
    have := Nat.find_min hQl he
    rw [not_and_not_right] at this
    exact this (he.le.trans (Nat.find_spec hQl).1)
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ hQ0)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hQe := hmin e (Nat.lt_succ_self e)
  have hMe : M - (e + 1) + (e + 1) = M := by omega
  set n := M - (e + 1)
  have hne : M - e = n + 1 := by omega
  have hie : l₁ - e = l₁ - (e + 1) + 1 := by omega
  set i := l₁ - (e + 1)
  simp only [Q, hne, hie] at hQe
  -- the point `y` on the backward orbit along the cycle
  obtain ⟨J, -, -, -, hJ⟩ := F.tr.back n (e + 1) (by omega) (by omega)
  rw [hMe] at hJ
  have hzball : z l₁ ∈ ball (pt B M) (ρ₀ * sp B M) := by
    rw [mem_ball_iff_norm, hM, hsM]
    exact hcon.trans_le (mul_le_mul_of_nonneg_right (hhC.trans hChρ.le) (F.sp_pos _).le)
  obtain ⟨hJ1, -, -, hJ2⟩ := hJ _ hzball
  set y := J (z l₁)
  have hsn := F.sp_pos n
  have hyn : ‖y - pt B n‖ ≤ C * h * sp B n := by
    rw [← div_le_iff₀ hsn]
    refine hJ2.trans ?_
    gcongr
    rw [div_le_iff₀ (F.sp_pos _), hM, hsM]; exact hcon.le
  have hyball : y ∈ ball (pt B n) (ρ₀ * sp B n) := by
    rw [mem_ball_iff_norm]; exact hyn.trans_lt (by gcongr)
  have hfy : f c y = z (i + 1) := by
    rcases Nat.eq_zero_or_pos e with he | he
    · have : i + 1 = l₁ := by omega
      rw [this, ← hJ1, he]; rfl
    · refine F.tr.inj (n + 1) e he (by omega) ?_ ?_ ?_
      · have h1 := (F.tr.bound n 1 le_rfl (by have := F.hp; omega) y hyball).2.2
        rw [Function.iterate_one] at h1
        rw [mem_ball_iff_norm, ← div_lt_iff₀ (F.sp_pos _)]
        refine h1.trans_lt (lt_of_le_of_lt ?_ hh1)
        gcongr; exact (div_le_iff₀ hsn).2 hyn
      · rw [mem_ball_iff_norm]
        exact hQe.trans_lt (mul_lt_mul_of_pos_right hChρ (F.sp_pos _))
      · have h1 : (f c)^[e] (f c y) = z l₁ := by rw [← Function.iterate_succ_apply]; exact hJ1
        rw [h1]; simp only [z]
        rw [← Function.iterate_add_apply]; congr 1; omega
  have hzi : z (i + 1) = f c (z i) := Function.iterate_succ_apply' _ _ _
  have h1 : z i ^ Deg.d = y ^ Deg.d := by
    have h2 := hfy.trans hzi
    rw [f_eq,f_eq] at h2;linear_combination -h2
  have hne : z i≠y := fun h2=>hd (by simp only [Q];rw [h2];exact hyn)
  have hd0 : Deg.d≠0 := by have := Deg.hd;omega
  have hy0 : y≠0 := fun hh=>hne (by rw [hh,zero_pow hd0] at h1;rw [hh];exact (pow_eq_zero_iff hd0).1 h1)
  let ζ := z i / y
  have hζ : ζ^Deg.d=1 := by
    unfold ζ
    rw [div_pow,h1,div_self (pow_ne_zero _ hy0)]
  have hζ1 : ζ≠1 := fun hh=>hne ((div_eq_one_iff_eq hy0).1 hh)
  have hζ0 : ζ≠0 := by intro hh;rw [hh,zero_pow hd0] at hζ;exact zero_ne_one hζ
  have hζnorm : ‖ζ‖=1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hd0).1 (by rw [←norm_pow,hζ,norm_one,one_pow])
  have hzy : z i=ζ*y := by unfold ζ;rw [div_mul_cancel₀ _ hy0]
  have hi0 : 1 ≤ i := by
    by_contra! hh
    have hi : i=0 := by omega
    have hzero : z i=0 := by rw [hi];rfl
    exact (mul_ne_zero hζ0 hy0) (hzy ▸ hzero)
  have hip : i + 1 ≤ p := by omega
  have hrot (m : ℕ) : c₁₂*sp B n ≤ ‖ζ*pt B n-pt B m‖ := by
    have hinv : ζ⁻¹^Deg.d=1 := by rw [inv_pow,hζ,inv_one]
    have hinv1 : ζ⁻¹≠1 := fun hh=>hζ1 (by simpa using congrArg Inv.inv hh)
    have hh := hneg ζ⁻¹ hinv hinv1 n m
    have he : ‖pt B n-ζ⁻¹*pt B m‖=‖ζ*pt B n-pt B m‖ := by
      rw [←show ζ*(pt B n-ζ⁻¹*pt B m)=ζ*pt B n-pt B m by rw [mul_sub,←mul_assoc,mul_inv_cancel₀ hζ0,one_mul],norm_mul,hζnorm,one_mul]
    rwa [he] at hh
  -- z_i is far from every physical cycle mark by the entire fan, not just -B.
  have hsum : ∀ m,1/2*‖ζ*pt B n-pt B m‖≤‖z i-pt B m‖ := fun m=>by
    have hA := hrot m
    have hB : ‖ζ*pt B n-pt B m‖ ≤ ‖z i-pt B m‖+‖y-pt B n‖ := by
      have he : ζ*pt B n-pt B m=(z i-pt B m)-ζ*(y-pt B n) := by rw [hzy];ring
      rw [he]
      exact (norm_sub_le _ _).trans (by rw [norm_mul,hζnorm,one_mul])
    have h3 : C*h*sp B n≤c₁₂/2*sp B n := mul_le_mul_of_nonneg_right hh2 hsn.le
    linarith
  have h5 := h3 i hi0 (by omega) (fun m=>by
    have hh := hneg ζ hζ hζ1 m n
    rw [norm_sub_rev] at hh
    have := hsum m
    linarith) (c₁₂/2*sp B n) fun m=>by have hh := hrot m;have := hsum m;linarith
  -- the functions that omit `0` and `1`
  obtain ⟨b', hb', hb'n, hb's⟩ := exists_nearest (B := B) F.hp n
  set w := ζ*(b' - pt B n) with hw
  have hwn : ‖w‖ = sp B n := by rw [hw,norm_mul,hζnorm,one_mul,hb's]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact hsn)
  have hr := F.r_pos
  set g : ℂ → ℂ := fun u => ((f c)^[i] ((α * r : ℝ) * u) + (-(ζ*pt B n))) / w with hg
  have h6 := hsmall g (by
      refine Differentiable.differentiableOn ?_
      exact (((diff_iter i).comp (differentiable_id.const_mul _)).add_const _).div_const _) (fun u hu => by
      have hx : ‖((α * r : ℝ) : ℂ) * u‖ < α * r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.1 hu)
      have h7 := hhit _ hx (i + 1) hip
      rw [Function.iterate_succ_apply'] at h7
      constructor
      · intro h8
        have h9 : (f c)^[i] ((α * r : ℝ) * u) = ζ*pt B n := by
          have := (div_eq_zero_iff.1 h8).resolve_right hw0; linear_combination this
        rw [h9,show f c (ζ*pt B n)=f c (pt B n) by rw [f_eq,f_eq,mul_pow,hζ,one_mul]] at h7
        exact h7 (iter_mem (pt_mem B n) 1)
      · intro h8
        have h9 : (f c)^[i] ((α * r : ℝ) * u) = ζ*b' := by
          have := (div_eq_one_iff_eq hw0).1 h8; rw [hw] at this;linear_combination this
        rw [h9,show f c (ζ*b')=f c b' by rw [f_eq,f_eq,mul_pow,hζ,one_mul]] at h7
        exact h7 (iter_mem hb' 1)) (by
      simp only [hg, mul_zero]
      change ‖(z i-ζ*pt B n)/w‖≤δ
      rw [hzy,norm_div,hwn,←mul_sub,norm_mul,hζnorm,one_mul]
      exact ((div_le_iff₀ hsn).2 hyn).trans hh3)
  -- the coefficient of `u²`
  have h7 := coeff_bound (c := c) hi0 (a := α * r) (by positivity) (b := -(ζ*pt B n)) hw0 h6
  rw [hwn] at h7
  have h8 : α ^ Deg.d * (c' * (c₁₂ / 2 * sp B n)) ≤ α ^ Deg.d * (‖Pil c i‖ * r ^ Deg.d) := by gcongr
  have h9 : α ^ Deg.d * (c' * c₁₂) * sp B n ≤ (2 * (4:ℝ)^Deg.d) * ε₀ * sp B n := by
    have : ‖Pil c i‖ * (α * r) ^ Deg.d = α ^ Deg.d * (‖Pil c i‖ * r ^ Deg.d) := by rw [mul_pow];ring
    rw [this] at h7
    linarith
  exact absurd (le_of_mul_le_mul_right h9 hsn) (not_le.2 hε₀)

end one

/-- **Inverse branches of a polynomial** on a disk without critical values. -/
theorem exists_branch (P : Polynomial ℂ) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hcv : ∀ x, P.derivative.eval x = 0 → P.eval x ∉ ball (P.eval a) R) :
    InjOn P.eval (ball a (R / (4 * ‖P.derivative.eval a‖))) := by
  classical
  set b := P.eval a
  set S : Set ℂ := (P.eval '' {k | P.derivative.eval k = 0})ᶜ
  have hS : ball b R ⊆ S := by
    rintro y hy ⟨x, hx, rfl⟩; exact hcv x hx hy
  have hcov := (P.isCoveringMapOn_eval.mono hS).isCoveringMap_restrictPreimage
  have hb : b ∈ ball b R := mem_ball_self hR
  have : ContractibleSpace (ball b R) := (convex_ball b R).contractibleSpace ⟨b, hb⟩
  have : LocallyPathConnectedSpace (ball b R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (ball b R)) ⟨b, hb⟩
    ⟨a, hb⟩ rfl
  let G : ℂ → ℂ := fun y => if h : y ∈ ball b R then ((g ⟨y, h⟩ : P.eval ⁻¹' ball b R) : ℂ) else 0
  have hGe : ∀ y (h : y ∈ ball b R), G y = (g ⟨y, h⟩ : P.eval ⁻¹' ball b R) := fun y h => dite_eq_left h
  have hPG : ∀ y ∈ ball b R, P.eval (G y) = y := fun y h => by
    rw [hGe y h]
    have := congrFun hg ⟨y, h⟩
    exact congrArg Subtype.val this
  have hGc : ContinuousOn G (ball b R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp g.continuous).congr fun y => ?_
    rw [restrict_apply, hGe _ y.2]; rfl
  have hGa : G b = a := by rw [hGe b hb, hg0]
  have hder : ∀ y ∈ ball b R, HasDerivAt G (P.derivative.eval (G y))⁻¹ y := fun y h => by
    have hne : P.derivative.eval (G y) ≠ 0 := fun h0 => hcv _ h0 (by rw [hPG y h]; exact h)
    refine HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds h)) (P.hasDerivAt _) hne ?_
    filter_upwards [isOpen_ball.mem_nhds h] with z hz using hPG z hz
  have hGd : DifferentiableOn ℂ G (ball b R) := fun y h => (hder y h).differentiableAt.differentiableWithinAt
  have hGi : InjOn G (ball b R) := fun y h z h' he => by rw [← hPG y h, he, hPG z h']
  have hq := KoebeQuarter.quarter' hR hGd hGi
  rw [hGa, (hder b hb).deriv, hGa, norm_inv] at hq
  have he : R * ‖P.derivative.eval a‖⁻¹ / 4 = R / (4 * ‖P.derivative.eval a‖) := by
    rw [mul_comm 4, ← div_div]; rfl
  rw [he] at hq
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := hq hx
  obtain ⟨y', hy', rfl⟩ := hq hy
  simp only [hPG x' hx', hPG y' hy'] at hxy
  rw [hxy]

/-! ## 12. The first case, Step 5 -/

lemma finite_of_sep' {S : Set ℂ} {d : ℝ} (hd : 0 < d) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ ‖a - b‖) {R : ℝ}
    (hR : ∀ a ∈ S, ‖a‖ ≤ R) : S.Finite := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : ((fun z : ℂ => z / d) '' S).Finite := by
    refine finite_of_sep (R := R / d) ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [← sub_div, norm_div, norm_real, Real.norm_of_nonneg hd.le, one_le_div hd]
      exact hs a ha b hb fun h => hab (by rw [h])
    · rintro _ ⟨a, ha, rfl⟩
      rw [norm_div, norm_real, Real.norm_of_nonneg hd.le]; have := hR a ha; gcongr
  exact h1.of_finite_image fun a _ b _ hab => by
    simpa [div_left_inj' hd'] using hab

/-- **Step 5: continuation.** Polynomials that converge to the identity near `0`, and whose critical values keep a
fixed distance from `0` and from each other, converge to the identity locally uniformly on the plane. -/
theorem spread_plane {ι : Type*} {𝒰 : Ultrafilter ι} {P : ι → Polynomial ℂ} {V : ι → Set ℂ} {h d : ℝ} (hh : 0 < h)
    (hd : 0 < d) (h0 : IdAt 𝒰 (fun n => (P n).eval) 0)
    (hcrit : ∀ᶠ n in 𝒰, ∀ x, (P n).derivative.eval x = 0 → (P n).eval x ∈ V n)
    (hfar : ∀ᶠ n in 𝒰, ∀ v ∈ V n, h ≤ ‖v‖) (hsep : ∀ᶠ n in 𝒰, ∀ v ∈ V n, ∀ w ∈ V n, v ≠ w → d ≤ ‖v - w‖) :
    ∀ x, IdAt 𝒰 (fun n => (P n).eval) x := by
  -- the limit set of the critical values
  set S : Set ℂ := {x | ∀ r > 0, ∀ᶠ n in 𝒰, ∃ v ∈ V n, ‖v - x‖ < r}
  have hSsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ ‖a - b‖ := fun a ha b hb hab => by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    set r := min (‖a - b‖ / 3) ((d - ‖a - b‖) / 3)
    have hr : 0 < r := lt_min (by positivity) (by linarith)
    have hr1 : r ≤ ‖a - b‖ / 3 := min_le_left _ _
    have hr2 : r ≤ (d - ‖a - b‖) / 3 := min_le_right _ _
    obtain ⟨n, ⟨v, hv, hva⟩, ⟨w, hw, hwb⟩, hn⟩ := ((ha r hr).and ((hb r hr).and hsep)).exists
    by_cases hvw : v = w
    · rw [hvw] at hva
      have := norm_sub_le_norm_sub_add_norm_sub a w b
      rw [norm_sub_rev a w] at this; linarith
    · have h1 := hn v hv w hw hvw
      have h2 := norm_sub_le_norm_sub_add_norm_sub v a w
      have h3 := norm_sub_le_norm_sub_add_norm_sub a b w
      rw [norm_sub_rev b w] at h3; linarith
  have hScount : S.Countable := by
    have : S = ⋃ N : ℕ, S ∩ closedBall 0 N := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun hx => (exists_nat_ge ‖x‖).imp fun N hN => ⟨hx, hN⟩, fun ⟨_, hx, _⟩ => hx⟩
    rw [this]
    refine countable_iUnion fun N => Set.Finite.countable ?_
    refine finite_of_sep' hd (R := N) ?_ ?_
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab; exact hSsep a ha b hb hab
    · rintro a ⟨-, ha⟩; simpa using ha
  have hconn : IsPreconnected Sᶜ := (hScount.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hW : IsOpen {x | IdAt 𝒰 (fun n => (P n).eval) x} := IdAt.isOpen _ _
  have hmain : Sᶜ ⊆ {x | IdAt 𝒰 (fun n => (P n).eval) x} := by
    refine hconn.subset_of_closure_inter_subset hW ⟨0, fun h1 => ?_, h0⟩ ?_
    · obtain ⟨n, ⟨v, hv, hv'⟩, h2⟩ := ((h1 h hh).and hfar).exists
      rw [sub_zero] at hv'; exact absurd (h2 v hv) (not_le.2 hv')
    · rintro x ⟨hxc, hxS⟩
      have hx : ∃ r > 0, ∀ᶠ n in 𝒰, ∀ v ∈ V n, r ≤ ‖v - x‖ := by
        simp only [S, mem_compl_iff, mem_ofPred_eq] at hxS
        push Not at hxS
        obtain ⟨r, hr, h1⟩ := hxS
        exact ⟨r, hr, h1⟩
      obtain ⟨r, hr, hrV⟩ := hx
      obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 20) (by positivity)
      have hx' : IdAt 𝒰 (fun n => (P n).eval) x' := hx'
      refine IdAt.spread (r := r / 10) (by positivity)
        (Eventually.of_forall fun n => (P n).differentiable.differentiableOn) ?_ hx' x (by rw [mem_ball]; linarith)
      have h1 := hx'.deriv_tendsto ⟨1, one_pos, Eventually.of_forall fun n => (P n).differentiable.differentiableOn⟩
      obtain ⟨s, hs, h2⟩ := hx'
      filter_upwards [h1.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num)), h2 (r / 10) (by positivity),
        hrV, hcrit] with n h3 h4 h5 h6
      have h3 : dist (deriv (fun x => (P n).eval x) x') 1 < 1 / 4 := h3
      rw [Polynomial.deriv, dist_eq_norm] at h3
      have h7 := h4 x' (mem_ball_self hs)
      have h8 := exists_branch (P n) (a := x') (R := r / 2) (by positivity) fun y hy hyb => by
        have h9 := h5 _ (h6 y hy)
        rw [mem_ball_iff_norm] at hyb
        rw [dist_comm, dist_eq_norm] at hxx'
        have h10 : (P n).eval y - x = ((P n).eval y - (P n).eval x') + ((P n).eval x' - x') + (x' - x) := by ring
        rw [h10] at h9
        have := h9.trans norm_add₃_le
        linarith
      refine h8.mono (ball_subset_ball ?_)
      have h9 : ‖(P n).derivative.eval x'‖ ≤ 5 / 4 := by
        have := norm_add_le ((P n).derivative.eval x' - 1) 1
        rw [sub_add_cancel, norm_one] at this; linarith
      have h10 : 3 / 4 ≤ ‖(P n).derivative.eval x'‖ := by
        have := norm_sub_norm_le 1 ((P n).derivative.eval x')
        rw [norm_one, norm_sub_rev] at this; linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  intro x
  by_cases hx : x ∈ S
  · refine IdAt.of_sphere (r := d / 2) (by positivity)
      (Eventually.of_forall fun n => (P n).differentiable.differentiableOn) fun w hw => hmain fun hwS => ?_
    rw [mem_sphere_iff_norm] at hw
    have := hSsep w hwS x hx fun h => by rw [h, sub_self, norm_zero] at hw; linarith
    linarith
  · exact hmain hx

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ}

/-- The return in the coordinate `x` is a polynomial. -/
lemma exists_poly_iter (c : ℂ) (m : ℕ) : ∃ P : Polynomial ℂ, ∀ z, P.eval z = (f c)^[m] z := by
  induction m with
  | zero => exact ⟨Polynomial.X, fun z => by simp⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P ^ Deg.d + Polynomial.C c, fun z => ?_⟩
    rw [Function.iterate_succ_apply', ← hP]; simp [f_eq]

lemma exists_poly_GG (j : ℕ) : ∃ P : Polynomial ℂ, P.eval = GG B j := by
  obtain ⟨P, hP⟩ := exists_poly_iter c p
  refine ⟨Polynomial.C (lm B j 0)⁻¹ * (P.comp (Polynomial.C (pt B 0) + Polynomial.C (lm B j 0) * Polynomial.X) -
    Polynomial.C (pt B 0)), funext fun x => ?_⟩
  simp [hP, GG, PsiI, Psi, Polynomial.eval_comp]; ring

/-- The critical values of `G` are the points `Ψ⁻¹(z_l)`, `1 ≤ l ≤ p`. -/
lemma GG_crit (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) {x : ℂ} (hx : deriv (GG B j) x = 0) :
    ∃ l, 1 ≤ l ∧ l ≤ p ∧ GG B j x = PsiI B j 0 ((f c)^[l] 0) := by
  have h1 : HasDerivAt (Psi B j 0) (lm B j 0) x := by
    have : HasDerivAt (Psi B j 0) (lm B j 0 * 1) x := ((hasDerivAt_id' x).const_mul (lm B j 0)).const_add (pt B 0)
    rwa [mul_one] at this
  have h2 := hasDerivAt_iterate c (Psi B j 0 x) p
  have h3 : HasDerivAt (fun x => (f c)^[p] (Psi B j 0 x))
      ((∏ k ∈ Finset.range p, factor Deg.d ((f c)^[k] (Psi B j 0 x))) * lm B j 0) x := HasDerivAt.comp (h₂ := (f c)^[p]) x h2 h1
  have h4 : HasDerivAt (GG B j)
      ((∏ k ∈ Finset.range p, factor Deg.d ((f c)^[k] (Psi B j 0 x))) * lm B j 0 / lm B j 0) x := (h3.sub_const _).div_const _
  rw [h4.deriv, mul_div_cancel_right₀ _ (lm_ne B hμ hj 0), Finset.prod_eq_zero_iff] at hx
  obtain ⟨k, hk, hk0⟩ := hx
  have hk := Finset.mem_range.1 hk
  have hk0 : (f c)^[k] (Psi B j 0 x) = 0 := by_contra (fun hne=>factor_ne_zero Deg.hd hne hk0)
  refine ⟨p - k, by omega, by omega, ?_⟩
  rw [GG]; congr 1
  have : (f c)^[p] (Psi B j 0 x) = (f c)^[p - k] ((f c)^[k] (Psi B j 0 x)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  rw [this, hk0]

end one

/-- **Lemma A.2(a) in the first case.** -/
theorem first_case {T : CuspTheory} (N : CuspLemmas T) (hS : GeneralMultibrot.ElementarySchottkyConsequences.Schottky) {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ}
    [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ} (hp : ∀ n, 2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n))
    (hG : IdAt 𝒰 (fun n => GG (B n) (j n)) 0) (hF : FirstCase T 𝒰 B) : ∀ x, IdAt 𝒰 (fun n => GG (B n) (j n)) x := by
  obtain ⟨ρ₀, C, hρ, hρ3, hC, h25⟩ := N.l25 K hK
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₁, hC₁, h22⟩ := N.l22
  obtain ⟨C₂, h24⟩ := N.l24
  have h21' : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e := fun E e h1 h2 =>
    ⟨(h21 E e h1 h2).1, (h21 E e h1 h2).2.1⟩
  have hC0 : 0 < C := by linarith
  -- a statement of the first case with the constants of Lemma 2.3
  have hFS : ∀ ε > 0, ∃ ε' C' k : ℝ, 0 < ε' ∧ ε' < 1 ∧ 1 ≤ C' ∧ 0 < k ∧ Seen T (1 - ε') C' k ∧
      ∀ᶠ n in 𝒰, FirstAt T (B n) ε ε' := fun ε hε => by
    obtain ⟨ε', h1, h2, h3⟩ := hF ε hε
    obtain ⟨C', k, h4, h5, h6⟩ := N.l23 (1 - ε') (by linarith) (by linarith)
    exact ⟨ε', C', k, h1, h2, h4, h5, h6, h3⟩
  have hK1 : (0 : ℝ) < (1 + K)⁻¹ := by positivity
  -- Step 3, for a given `h₁`
  have hstep3 : ∀ h₁ > 0, ∃ d c' : ℝ, 0 < d ∧ 0 < c' ∧ ∀ᶠ n in 𝒰, ∀ r, Frame (B n) K ρ₀ C r → ∀ l, 1 ≤ l → l ≤ p n →
      (∀ m, h₁ * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) →
      (∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖) ∧
      ∀ D, (∀ m, D ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) → c' * D ≤ ‖Pil (c n) l‖ * r ^ Deg.d := fun h₁ hh₁ => by
    have hε₂ : 0 < min (min ρ₀ (h₁ / C)) (1 + K)⁻¹ := by positivity
    have hε₃ : 0 < min (1 / 3) (1 + K)⁻¹ := by positivity
    obtain ⟨e2, e2p, e2l, hf2⟩ := hF _ hε₂
    obtain ⟨e3, e3p, e3l, hf3⟩ := hF _ hε₃
    have hm : 0 < min e2 e3 := lt_min e2p e3p
    have hm1 : min e2 e3 < 1 := (min_le_left _ _).trans_lt e2l
    obtain ⟨C', k, hC', hk, hseen⟩ := N.l23 (1 - min e2 e3) (by linarith) (by linarith)
    refine ⟨k * min (min ρ₀ (h₁ / C)) (1 + K)⁻¹,
      min k h₁ / C' / (C₀ ^ Deg.d * Real.exp (Real.log (2 * C' / min k h₁) + 2 * C₁)), by positivity, ?_, ?_⟩
    rotate_left 1
    · filter_upwards [hf2, hf3] with n g2 g3 r Fr l hl hlp hz
      obtain ⟨a1, a2⟩ := Fr.step3 N hh₁ (g2.mono (min_le_left _ _)) (g3.mono (min_le_right _ _)) hseen hC' hk hC₀ hC₁
        h21' h22 hl hlp hz
      exact ⟨fun i hi => (a1 i hi).imp fun m hm => by rw [mul_assoc]; exact hm, a2⟩
    · have : 0 < min k h₁ := lt_min hk hh₁
      positivity
  -- Step 1
  obtain ⟨ε₁, C'₁, k₁, e1, e2, hC'₁, hk₁, hseen₁, hf₁⟩ := hFS (min ρ₀ C⁻¹) (lt_min hρ (inv_pos.2 hC0))
  obtain ⟨α, hα, hα1, hαk⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ C'₁ * α ^ Deg.d < k₁ := by
    have hC'p : 0 < C'₁ := by linarith
    refine ⟨min (1 / 2) (k₁ / (2 * C'₁)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    set a := min (1 / 2) (k₁ / (2 * C'₁))
    have ha : 0 < a := by positivity
    have h1 : a ≤ 1 / 2 := min_le_left _ _
    have h2 : a ≤ k₁ / (2 * C'₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have hpow : a^Deg.d≤a := by
      exact (pow_le_pow_of_le_one ha.le (by linarith) (by have := Deg.hd;omega : 1≤Deg.d)).trans_eq (pow_one _)
    have hh := mul_le_mul_of_nonneg_left hpow hC'p.le
    nlinarith
  -- Step 4
  set c₁₂ := Real.exp (-(Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)) / C₀
  have hc₁₂ : 0 < c₁₂ := by positivity
  obtain ⟨_, c', _, hc', h3⟩ := hstep3 (c₁₂ / 2) (by positivity)
  set ε₀ := α ^ Deg.d * (c' * c₁₂) / (4 * (4:ℝ)^Deg.d)
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀' : (2 * (4:ℝ)^Deg.d) * ε₀ < α ^ Deg.d * (c' * c₁₂) := by
    have : 0 < α ^ Deg.d * (c' * c₁₂) := by positivity
    have hden : (0:ℝ)<(4:ℝ)^Deg.d := by positivity
    calc _ = α^Deg.d*(c'*c₁₂)/2 := by
           unfold ε₀
           field_simp
           ring
      _ < _ := half_lt_self this
  obtain ⟨δ, hδ, hsmall⟩ := small_of_omit hS hε₀
  obtain ⟨h, hh, hh1, hh2, hh3, hh4⟩ : ∃ h > 0, C * (C * h) < ρ₀ ∧ C * h ≤ c₁₂ / 2 ∧ C * h ≤ δ ∧ C * h < (1 + K)⁻¹ := by
    set q := min (min (ρ₀ / (2 * C)) (c₁₂ / 2)) (min δ ((1 + K)⁻¹ / 2))
    have hq : 0 < q := by positivity
    have q1 : q ≤ ρ₀ / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have q2 : q ≤ c₁₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have q3 : q ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have q4 : q ≤ (1 + K)⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨q / C, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ hC0.ne']
    refine ⟨?_, q2, q3, by linarith⟩
    rw [le_div_iff₀ (by positivity)] at q1; linarith
  obtain ⟨d, _, hd, _, h5⟩ := hstep3 h hh
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 := hμ.eventually_ne one_ne_zero
  have hμ2 : ∀ᶠ n in 𝒰, ‖(B n).mult‖ ≤ 2 := by
    have := hμ.norm
    rw [norm_one] at this
    exact this.eventually_le_const one_lt_two
  -- the critical values are separated
  have key : ∀ᶠ n in 𝒰, (∀ l, 1 ≤ l → l ≤ p n → ∀ m, h * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) ∧
      ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖ := by
    filter_upwards [hμ0, hμ2, hf₁, h3, h5] with n g0 g2 g3 g4 g5
    obtain ⟨r, hr, hr1, hr2⟩ := exists_r (B n) g0
    have Fr : Frame (B n) K ρ₀ C r := ⟨hp n, g0, hK, hL n, h25 _ _ (B n) (hp n) g0 g2 (hL n), hρ, hρ3, hC, hr, hr1, hr2⟩
    have hneg := Fr.rot_apart g2 hC₀ h21' (h24 _ _ (B n) K (hp n) g0 hK (hL n))
    have hall := Fr.step4 hc₁₂ hneg hα (fun x hx => Fr.step1 g3 hseen₁ hC'₁ hα hα1 hαk hx)
      (fun l hl hlp hz => (g4 r Fr l hl hlp hz).2) hε₀' hsmall hh hh1 hh2 hh3 hh4
    exact ⟨hall, fun l hl hlp => (g5 r Fr l hl hlp (hall l hl hlp)).1⟩
  have hsℓ : ∀ n m, ‖ell (B n) (j n)‖ ≤ sp (B n) m := fun n m => by
    obtain ⟨w, hw, hwm⟩ := exists_other (B := B n) (hp n) m
    refine (le_infDist (show (pts (B n) \ {pt (B n) m}).Nonempty from ⟨w, hw, hwm⟩)).2 fun z hz => ?_
    rw [dist_comm, dist_eq_norm]; exact (hcl n).sep hz.1 (pt_mem _ _) hz.2
  choose P hP using fun n => exists_poly_GG (B n) (j n)
  have hPG : (fun n => (P n).eval) = fun n => GG (B n) (j n) := funext hP
  have := spread_plane (𝒰 := 𝒰) (P := P) (V := fun n => {v | ∃ l, 1 ≤ l ∧ l ≤ p n ∧ v = PsiI (B n) (j n) 0 ((f (c n))^[l] 0)})
    hh hd (by rw [hPG]; exact hG) ?_ ?_ ?_
  · rw [hPG] at this; exact this
  · filter_upwards [hμ0] with n g0 x hx
    have h1 : deriv (GG (B n) (j n)) x = 0 := by rw [← hP n, ← hx]; exact Polynomial.deriv _
    have h2 := GG_crit (B n) g0 (hj n) h1
    rw [← hP n] at h2; exact h2
  · filter_upwards [key] with n g
    obtain ⟨g1, -⟩ := g
    rintro v ⟨l, hl, hlp, rfl⟩
    rw [norm_PsiI, lm_zero, le_div_iff₀ (norm_pos_iff.2 (hj n))]
    exact (mul_le_mul_of_nonneg_left (hsℓ n 0) hh.le).trans (g1 l hl hlp 0)
  · filter_upwards [key] with n g
    obtain ⟨-, g2⟩ := g
    have : ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, d ≤ ‖PsiI (B n) (j n) 0 ((f (c n))^[l] 0) - PsiI (B n) (j n) 0 ((f (c n))^[i] 0)‖ :=
      fun l hl hlp i hi => by
        obtain ⟨m, hm⟩ := g2 l hl hlp i hi
        rw [PsiI_sub, norm_div, lm_zero, le_div_iff₀ (norm_pos_iff.2 (hj n))]
        exact (mul_le_mul_of_nonneg_left (hsℓ n m) hd.le).trans hm
    rintro v ⟨l, hl, hlp, rfl⟩ w ⟨i, hi, hip, rfl⟩ hvw
    rcases lt_trichotomy l i with h1 | h1 | h1
    · rw [norm_sub_rev]; exact this i hi hip l h1
    · exact absurd (by rw [h1]) hvw
    · exact this l hl hlp i h1


end GeneralMultibrot.UnboundedA2
