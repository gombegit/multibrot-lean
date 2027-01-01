/-
Private GeneralMultibrot research development.
Generalization of Kurik MLC/QuadDiff.lean (cycles), MLC/NoTwins.lean
(relabel), MLC/NearNeutral.lean (cycle sequence), and degree-neutral
MLC/LemmaA2.lean, NearTools.lean normalized cycle phase maps.
Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0;
license retained in ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.UnboundedCuspCriticalRadius
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.UnboundedCuspNearRotation
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
abbrev f (c : ℂ) : ℂ→ℂ := UnboundedCuspTheory.P c

/-- A cycle of exact period `p`, indexed by `ℤ/p`. -/
structure Cycle (c : ℂ) (p : ℕ) [NeZero p] where
  b : ZMod p → ℂ
  inj : Injective b
  step : ∀ i, b (i + 1) = f c (b i)

lemma differentiable_f (c : ℂ) : Differentiable ℂ (f c) := by
  unfold f UnboundedCuspTheory.P
  exact fun z=>(hasDerivAt_criticalIter Deg.d c z).differentiableAt

lemma hasDerivAt_f (c z : ℂ) :
    HasDerivAt (f c) (factor Deg.d z) z :=
  hasDerivAt_criticalIter Deg.d c z

lemma hasDerivAt_iterate (c z : ℂ) (n : ℕ) :
    HasDerivAt (f c)^[n] (∏ k ∈ Finset.range n, factor Deg.d ((f c)^[k] z)) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact (hasDerivAt_f c _).comp z ih

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- The multiplier `μ`. It is the derivative of the return map: `hasDerivAt_return`. -/
noncomputable def mult : ℂ := ∏ i, factor Deg.d (B.b i)

lemma iterate_b (i : ZMod p) (k : ℕ) : (f c)^[k] (B.b i) = B.b (i + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← B.step]; push_cast; ring_nf

lemma prod_shift (g : ZMod p → ℂ) (i : ZMod p) :
    ∏ k ∈ Finset.range p, g (i + k) = ∏ j, g j := by
  rw [Finset.prod_range fun k => g (i + k)]
  refine Fintype.prod_bijective (fun k : Fin p => i + ((k : ℕ) : ZMod p)) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
  have := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at this
  exact Fin.ext this

lemma iterate_period (i : ZMod p) : (f c)^[p] (B.b i) = B.b i := by
  rw [B.iterate_b]; simp

lemma hasDerivAt_return (i : ZMod p) : HasDerivAt (f c)^[p] B.mult (B.b i) := by
  have := hasDerivAt_iterate c (B.b i) p
  simp_rw [B.iterate_b] at this
  rwa [prod_shift (fun j => factor Deg.d (B.b j)) i] at this

lemma b_ne (h : B.mult ≠ 0) (i : ZMod p) : B.b i ≠ 0 := by
  intro h0
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0,factor,zero_pow (by have := Deg.hd;omega),mul_zero]))

/-- Relabelling. -/
def shift (t : ZMod p) : Cycle c p where
  b := fun i => B.b (i + t)
  inj := fun _ _ h => add_right_cancel (B.inj h)
  step := fun i => by rw [← B.step]; congr 1; ring

lemma shift_mult (t : ZMod p) : (B.shift t).mult = B.mult :=
  Fintype.prod_equiv (Equiv.addRight t) _ _ fun _ => rfl

lemma shift_range (t : ZMod p) : range (B.shift t).b = range B.b :=
  (Equiv.addRight t).surjective.range_comp B.b


end Cycle
/-- the points of a cycle as a sequence -/
lemma seq_cycle {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) : UnboundedCuspTheory.Cycle c p fun i => B.b i where
  pos := Nat.pos_of_ne_zero (NeZero.ne p)
  step := fun i => by
    have := B.step i
    push_cast; rw [this]; rfl
  per := fun i => by simp
  inj := fun i hi j hj h => by
    have h1 : (i : ZMod p) = j := B.inj h
    have h2 := (ZMod.natCast_eq_natCast_iff' i j p).1 h1
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

lemma seq_mult {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) : (UnboundedCuspTheory.mult p fun i => B.b i) = B.mult := by
  have := Cycle.prod_shift (fun i => factor Deg.d (B.b i)) 0
  simpa [UnboundedCuspTheory.mult, Cycle.mult] using this

/-- A univalent function on a large disk is nearly affine. -/
theorem near_affine {F : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hF : DifferentiableOn ℂ F (ball 0 L))
    (hi : InjOn F (ball 0 L)) (h0 : F 0 = 0) {x : ℂ} (hx : ‖x‖ < L / 2) :
    ‖F x - deriv F 0 * x‖ ≤ 10 * ‖deriv F 0‖ * ‖x‖ ^ 2 / L := by
  -- rescale to the unit disk
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, L * w ∈ ball (0 : ℂ) L := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hL.le]
    exact mul_lt_of_lt_one_right hL (by simpa using hw)
  let G : ℂ → ℂ := fun w => F (L * w)
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hF.comp (by fun_prop) hm
  have hGi : InjOn G (ball 0 1) := fun a ha b hb hab =>
    mul_left_cancel₀ hL' (hi (hm a ha) (hm b hb) hab)
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hFd : HasDerivAt F (deriv F 0) 0 := (hF.differentiableAt (ball_mem_nhds 0 hL)).hasDerivAt
  have hGd0 : deriv G 0 = deriv F 0 * L := by
    have h1 : HasDerivAt (fun w : ℂ => (L : ℂ) * w) L 0 := by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (L : ℂ)
    have h2 : HasDerivAt F (deriv F 0) ((L : ℂ) * 0) := by rwa [mul_zero]
    exact (h2.comp 0 h1).deriv
  let E : ℂ → ℂ := fun z => F z - deriv F 0 * z
  have hE0 : E 0 = 0 := by simp [E, h0]
  have hsub : ball (0 : ℂ) (L / 2) ⊆ ball 0 L := ball_subset_ball (by linarith)
  have hEb : MapsTo E (ball 0 (L / 2)) (closedBall (E 0) (5 / 2 * ‖deriv F 0‖ * L)) := by
    intro z hz
    rw [hE0, mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hz
    have hu : ‖z / L‖ < 1 / 2 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL]; linarith
    have hg := UnboundedKoebeGrowth.growth hGd hGi (z := z / L) (by linarith)
    have hz' : G (z / L) = F z := by simp only [G]; rw [mul_div_cancel₀ _ hL']
    rw [hz', hG0, sub_zero, hGd0, norm_mul, norm_real, Real.norm_of_nonneg hL.le] at hg
    have h3 : ‖deriv F 0‖ * L * ‖z / L‖ / (1 - ‖z / L‖) ^ 2 ≤ ‖deriv F 0‖ * L * 2 := by
      rw [div_le_iff₀ (by have : 0 < 1 - ‖z / L‖ := by linarith
                          positivity), mul_assoc _ (2 : ℝ), ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [norm_nonneg (z / L)]
    have h4 : ‖deriv F 0 * z‖ ≤ ‖deriv F 0‖ * (L / 2) := by rw [norm_mul]; gcongr
    have h5 := norm_sub_le (F z) (deriv F 0 * z)
    simp only [E]
    nlinarith
  have ho : (E · - E 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ 1) := by
    have := hFd.isLittleO
    simp only [hE0, sub_zero, pow_one, h0, smul_eq_mul] at this ⊢
    exact (this.congr_left fun z => by simp only [E]; ring).norm_right
  have hf := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1)
    (f := E) ((hF.mono hsub).sub (by fun_prop)) hEb ho (z := x) (by simpa using hx)
  rw [hE0, dist_zero_right, dist_zero_right] at hf
  refine hf.trans (le_of_eq ?_)
  have hLn := hL.ne'
  rw [div_div_eq_mul_div, div_pow, eq_div_iff hLn, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-! ## 4. A cycle in the coordinates of its points -/

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- The points `b_m` of the cycle, `m ∈ ℕ` read modulo `p`. -/
def pt (m : ℕ) : ℂ := B.b (m : ZMod p)

/-- The cycle as a set. -/
def pts : Set ℂ := range B.b

/-- The spacing `s_m = dist(b_m, B \ {b_m})`. -/
noncomputable def sp (m : ℕ) : ℝ := infDist (pt B m) (pts B \ {pt B m})

/-- `(f^m)'(b_0)`. -/
noncomputable def Dm (m : ℕ) : ℂ := deriv (f c)^[m] (pt B 0)

/-- `ℓ = b_j - b_0`. -/
def ell (j : ℕ) : ℂ := pt B j - pt B 0

/-- `ℓ_m = ℓ (f^m)'(b_0)`. -/
noncomputable def lm (j m : ℕ) : ℂ := ell B j * Dm B m

/-- `Ψ_m(x) = b_m + ℓ_m x`; `Ψ = Ψ_0`. -/
noncomputable def Psi (j m : ℕ) (x : ℂ) : ℂ := pt B m + lm B j m * x

/-- `Ψ_m⁻¹`. -/
noncomputable def PsiI (j m : ℕ) (z : ℂ) : ℂ := (z - pt B m) / lm B j m

/-- `T_m = Ψ_m⁻¹ ∘ f^m ∘ Ψ`. -/
noncomputable def TT (j m : ℕ) (x : ℂ) : ℂ := PsiI B j m ((f c)^[m] (Psi B j 0 x))

/-- The return in the coordinate of `b_0`, `G = Ψ⁻¹ ∘ f^p ∘ Ψ`. -/
noncomputable def GG (j : ℕ) (x : ℂ) : ℂ := PsiI B j 0 ((f c)^[p] (Psi B j 0 x))

lemma pt_mem (m : ℕ) : pt B m ∈ pts B := mem_range_self _

lemma exists_pt {z : ℂ} (hz : z ∈ pts B) : ∃ m < p, pt B m = z := by
  obtain ⟨i, rfl⟩ := hz
  exact ⟨i.val, ZMod.val_lt i, by rw [pt, ZMod.natCast_zmod_val]⟩

lemma iter_pt (m k : ℕ) : (f c)^[k] (pt B m) = pt B (m + k) := by
  rw [pt, B.iterate_b, pt, Nat.cast_add]

lemma pt_add_p (m : ℕ) : pt B (m + p) = pt B m := by simp [pt]

lemma pt_p : pt B p = pt B 0 := by simp [pt]

lemma pt_inj {m k : ℕ} (hm : m < p) (hk : k < p) (h : pt B m = pt B k) : m = k := by
  have := B.inj h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at this
  exact this

lemma pt_eq_iff {m k : ℕ} : pt B m = pt B k ↔ m % p = k % p := by
  rw [← ZMod.natCast_eq_natCast_iff']; exact B.inj.eq_iff

lemma pt_step (m : ℕ) : pt B (m + 1) = f c (pt B m) := by
  have := iter_pt B m 1; rw [← this]; rfl

lemma pts_finite : (pts B).Finite := finite_range _

lemma diff_iter (m : ℕ) : Differentiable ℂ (f c)^[m] := (differentiable_f c).iterate m

lemma Dm_eq (m : ℕ) : Dm B m = ∏ k ∈ Finset.range m, factor Deg.d (pt B k) := by
  rw [Dm, (hasDerivAt_iterate c _ m).deriv]
  exact Finset.prod_congr rfl fun k _ => by rw [iter_pt, zero_add]

lemma Dm_zero : Dm B 0 = 1 := by simp [Dm_eq]

lemma Dm_p : Dm B p = B.mult := (B.hasDerivAt_return _).deriv

lemma Dm_ne (h : B.mult ≠ 0) (m : ℕ) : Dm B m ≠ 0 := by
  rw [Dm_eq]
  exact Finset.prod_ne_zero_iff.2 fun k _ => factor_ne_zero Deg.hd (B.b_ne h _)

lemma lm_zero (j : ℕ) : lm B j 0 = ell B j := by rw [lm, Dm_zero, mul_one]

variable {j : ℕ}

lemma lm_ne (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) : lm B j m ≠ 0 := mul_ne_zero hj (Dm_ne B h m)

lemma Psi_PsiI (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (z : ℂ) : Psi B j m (PsiI B j m z) = z := by
  rw [Psi, PsiI, mul_div_cancel₀ _ (lm_ne B h hj m)]; ring

lemma PsiI_Psi (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) : PsiI B j m (Psi B j m x) = x := by
  rw [PsiI, Psi, add_sub_cancel_left, mul_div_cancel_left₀ _ (lm_ne B h hj m)]

lemma PsiI_pt (m : ℕ) : PsiI B j m (pt B m) = 0 := by simp [PsiI]

lemma Psi_zero (m : ℕ) : Psi B j m 0 = pt B m := by simp [Psi]

lemma Psi_one : Psi B j 0 1 = pt B j := by rw [Psi, lm_zero, ell]; ring

lemma PsiI_sub (m : ℕ) (z w : ℂ) : PsiI B j m z - PsiI B j m w = (z - w) / lm B j m := by
  rw [PsiI, PsiI, ← sub_div]; congr 1; ring

lemma Psi_TT (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) :
    Psi B j m (TT B j m x) = (f c)^[m] (Psi B j 0 x) := Psi_PsiI B h hj m _

lemma Psi_GG (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (x : ℂ) :
    Psi B j 0 (GG B j x) = (f c)^[p] (Psi B j 0 x) := Psi_PsiI B h hj 0 _

lemma differentiable_Psi (m : ℕ) : Differentiable ℂ (Psi B j m) := by unfold Psi; fun_prop

lemma differentiable_PsiI (m : ℕ) : Differentiable ℂ (PsiI B j m) := by
  unfold PsiI; exact (differentiable_id.sub_const _).div_const _

lemma differentiable_TT (m : ℕ) : Differentiable ℂ (TT B j m) :=
  (differentiable_PsiI B m).comp ((diff_iter m).comp (differentiable_Psi B 0))

lemma differentiable_GG : Differentiable ℂ (GG B j) :=
  (differentiable_PsiI B 0).comp ((diff_iter p).comp (differentiable_Psi B 0))

lemma TT_zero (m : ℕ) : TT B j m 0 = 0 := by
  rw [TT, Psi_zero, iter_pt, zero_add, PsiI_pt]

lemma deriv_TT (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) : deriv (TT B j m) 0 = 1 := by
  have h1 : HasDerivAt (Psi B j 0) (ell B j) 0 := by
    have : HasDerivAt (Psi B j 0) (lm B j 0 * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_mul (lm B j 0)).const_add (pt B 0)
    rwa [mul_one, lm_zero] at this
  have h2 : HasDerivAt (f c)^[m] (Dm B m) (Psi B j 0 0) := by
    rw [Psi_zero]; exact ((diff_iter m) _).hasDerivAt
  have h3 := ((h2.comp 0 h1).sub_const (pt B m)).div_const (lm B j m)
  have h4 : HasDerivAt (TT B j m) (Dm B m * ell B j / lm B j m) 0 := h3
  rw [h4.deriv, lm, mul_comm (Dm B m)]
  exact div_self (lm_ne B h hj m)

/-- `T_m` is injective where `G` is. -/
lemma TT_inj (h : B.mult ≠ 0) (hj : ell B j ≠ 0) {m : ℕ} (hm : m ≤ p) {S : Set ℂ} (hG : InjOn (GG B j) S) :
    InjOn (TT B j m) S := by
  intro x hx y hy hxy
  refine hG hx hy ?_
  have h1 : (f c)^[m] (Psi B j 0 x) = (f c)^[m] (Psi B j 0 y) := by
    rw [← Psi_TT B h hj, ← Psi_TT B h hj, hxy]
  have h2 : ∀ z, (f c)^[p] z = (f c)^[p - m] ((f c)^[m] z) := fun z => by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  rw [GG, GG, h2, h2, h1]

/-- **The bound behind (A.9)**: Koebe's growth theorem. -/
lemma TT_near (h : B.mult ≠ 0) (hj : ell B j ≠ 0) {m : ℕ} (hm : m ≤ p) {L : ℝ} (hL : 0 < L)
    (hG : InjOn (GG B j) (ball 0 L)) {x : ℂ} (hx : ‖x‖ < L / 2) : ‖TT B j m x - x‖ ≤ 10 * ‖x‖ ^ 2 / L := by
  have := near_affine hL (differentiable_TT B m).differentiableOn (TT_inj B h hj hm hG) (TT_zero B m) hx
  rwa [deriv_TT B h hj, one_mul, norm_one, mul_one] at this


end one
end GeneralMultibrot.UnboundedA2
