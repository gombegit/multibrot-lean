/-
Physical inverse-branch continuation with normalized partial phase
bounds, adapted from Kurik MLC/NoTwins.lean (pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0). All inverse branches here are of the actual degree-d
polynomial, with only its true critical values removed.
-/
module
public import GeneralMultibrot.OffOneInverseLimitTools

@[expose] public section
noncomputable section
open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real Polynomial
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
noncomputable def sp (i : ZMod p) : ℝ := infDist (B.b i) (pts B \ {B.b i})
theorem sp_val (i : ZMod p) : B.sp i=UnboundedA2.sp B i.val := by
  simp [sp,UnboundedA2.sp,pt,ZMod.natCast_zmod_val]
theorem sp_pos (hp : 2≤p) (i : ZMod p) : 0<B.sp i := by rw [sp_val];exact UnboundedA2.sp_pos hp _
theorem sp_le {i j : ZMod p} (hne : i≠j) : B.sp i≤‖B.b i-B.b j‖ := by
  rw [Cycle.sp,←dist_eq_norm]
  exact infDist_le_dist_of_mem ⟨mem_range_self j, fun h=>hne ((B.inj h).symm)⟩
end Cycle

def crit (c : ℂ) (j : ℕ) : ℂ := (f c)^[j] 0

/-- A genuine polynomial inverse branch on any disk avoiding all
critical values of the iterate. -/
theorem exists_inverse_branch (c : ℂ) {a : ℂ} {R : ℝ} (hR : 0<R) (m : ℕ) (w : ℂ)
    (hcv : ∀ j,1≤j→j≤m→crit c j∉ball a R)
    (hw : (f c)^[m] w∈ball a R) :
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball a R) ∧
      (∀ z∈ball a R,(f c)^[m] (G z)=z) ∧ G ((f c)^[m] w)=w := by
  classical
  obtain ⟨P,hP⟩ := exists_poly_iter c m
  have hfun : P.eval=(f c)^[m] := funext hP
  have hcv' : ∀ z,P.derivative.eval z=0→P.eval z∉ball a R := by
    intro z hz
    have h1 := (P.hasDerivAt z).unique (hfun.symm ▸ hasDerivAt_iterate c z m)
    have hprod : (∏ k∈Finset.range m,GeneralMultibrot.Levin.factor Deg.d ((f c)^[k] z))=0 := h1.symm.trans hz
    obtain ⟨i,hi,hfactor⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hi' := Finset.mem_range.1 hi
    have hzero : (f c)^[i] z=0 := by
      unfold GeneralMultibrot.Levin.factor at hfactor
      by_contra hne
      exact (pow_ne_zero _ hne) ((mul_eq_zero.1 hfactor).resolve_left (by exact_mod_cast (show Deg.d≠0 by have := Deg.hd;omega)))
    have he : P.eval z=crit c (m-i) := by
      rw [hP z,crit,show m=m-i+i by omega,iterate_add_apply,hzero,Nat.add_sub_cancel]
    rw [he]
    exact hcv _ (by omega) (by omega)
  let S : Set ℂ := (P.eval '' {k | P.derivative.eval k=0})ᶜ
  have hS : ball a R⊆S := by
    rintro y hy ⟨x,hx,rfl⟩;exact hcv' x hx hy
  have hcov := (P.isCoveringMapOn_eval.mono hS).isCoveringMap_restrictPreimage
  have hb : P.eval w∈ball a R := by rwa [hP w]
  letI : ContractibleSpace (ball a R) := (convex_ball a R).contractibleSpace ⟨a,mem_ball_self hR⟩
  letI : LocallyPathConnectedSpace (ball a R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g,⟨hg0,hg⟩,-⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (ball a R)) ⟨P.eval w,hb⟩ ⟨w,hb⟩ rfl
  let G : ℂ→ℂ := fun y=>if h:y∈ball a R then ((g ⟨y,h⟩ : P.eval ⁻¹' ball a R):ℂ) else 0
  have hGe : ∀ y (h:y∈ball a R),G y=(g ⟨y,h⟩ : P.eval ⁻¹' ball a R) := fun y h=>dite_eq_left h
  have hPG : ∀ y∈ball a R,P.eval (G y)=y := by
    intro y h
    rw [hGe y h]
    exact congrArg Subtype.val (congrFun hg ⟨y,h⟩)
  have hGc : ContinuousOn G (ball a R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp g.continuous).congr fun y=>?_
    rw [restrict_apply,hGe _ y.2];rfl
  have hGw : G (P.eval w)=w := by rw [hGe _ hb,hg0]
  have hGd : DifferentiableOn ℂ G (ball a R) := by
    intro y hy
    have hn : P.derivative.eval (G y)≠0 := fun he=>hcv' _ he (by rw [hPG y hy];exact hy)
    exact (HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds hy))
      (P.hasDerivAt _) hn (by filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hPG z hz)).differentiableAt.differentiableWithinAt
  exact ⟨G,hGd,fun z hz=>(hP (G z)).symm.trans (hPG z hz),by rw [←hP w,hGw]⟩

theorem koebe_half_derivative_bounds {g : ℂ→ℂ} {a : ℂ} {R : ℝ}
    (hR : 0<R) (hg : DifferentiableOn ℂ g (ball a R)) (hi : InjOn g (ball a R)) :
    ∀ z∈ball a (R/2),‖deriv g z‖≤16*‖deriv g a‖ ∧ ‖deriv g a‖≤16*‖deriv g z‖ := by
  let F : ℂ→ℂ := fun w=>g (a+(R:ℂ)*w)
  have hAffine (w : ℂ) (hw : w∈ball (0:ℂ) 1) : a+(R:ℂ)*w∈ball a R := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hw)
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    hg.comp (by fun_prop) hAffine
  have hFc : (R:ℂ)≠0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hFI : InjOn F (ball 0 1) := by
    intro w hw v hv he
    have ee := hi (hAffine w hw) (hAffine v hv) he
    exact mul_left_cancel₀ hFc (add_left_cancel ee)
  have hDer (w : ℂ) (hw : w∈ball (0:ℂ) 1) :
      ‖deriv F w‖=R*‖deriv g (a+(R:ℂ)*w)‖ := by
    have hlin : HasDerivAt (fun w : ℂ=>a+(R:ℂ)*w) (R:ℂ) w := by
      simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (R:ℂ)).const_add a
    have hd : HasDerivAt F (deriv g (a+(R:ℂ)*w)*(R:ℂ)) w :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hAffine w hw))).hasDerivAt.comp w hlin
    rw [hd.deriv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,mul_comm]
  intro z hz
  let w := (z-a)/(R:ℂ)
  have hw : ‖w‖<1/2 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_iff₀ hR]
    have h := mem_ball_iff_norm.1 hz; linarith
  have hwD : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hw.trans (by norm_num))
  have he : a+(R:ℂ)*w=z := by dsimp [w]; field_simp; ring
  have hKoebe := UnboundedKoebeGrowth.distortion hF hFI (mem_ball_zero_iff.1 hwD)
  rw [hDer w hwD,he,hDer 0 (mem_ball_self one_pos)] at hKoebe
  simp only [mul_zero,add_zero] at hKoebe
  have hUp : ‖deriv g z‖≤16*‖deriv g a‖ := by
    have h := hKoebe.1
    rw [le_div_iff₀ (pow_pos (by linarith : 0<1-‖w‖) _)] at h
    have hden : (1/2:ℝ)^3≤(1-‖w‖)^3 := by gcongr <;> linarith
    have hnum : 1+‖w‖≤(3/2:ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hden (mul_nonneg hR.le (norm_nonneg (deriv g z)))
    have h2 := mul_le_mul_of_nonneg_left hnum (mul_nonneg hR.le (norm_nonneg (deriv g a)))
    have h3 : R*‖deriv g z‖≤16*(R*‖deriv g a‖) := by nlinarith [h1,h2,h]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc,mul_left_comm,mul_comm] using h3) hR
  have hLow : ‖deriv g a‖≤16*‖deriv g z‖ := by
    have h := hKoebe.2
    rw [div_le_iff₀ (pow_pos (by positivity) _)] at h
    have hden : (1+‖w‖)^3≤(3/2:ℝ)^3 := by gcongr <;> linarith
    have hnum : (1/2:ℝ)≤1-‖w‖ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnum (mul_nonneg hR.le (norm_nonneg (deriv g a)))
    have h2 := mul_le_mul_of_nonneg_left hden (mul_nonneg hR.le (norm_nonneg (deriv g z)))
    have h3 : R*‖deriv g a‖≤16*(R*‖deriv g z‖) := by nlinarith [h1,h2,h]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc,mul_left_comm,mul_comm] using h3) hR
  exact ⟨hUp,hLow⟩

lemma koebe_two {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball a (2 * r)))
    (hi : InjOn g (ball a (2 * r))) {y z : ℂ} (hy : y ∈ ball a r) (hz : z ∈ ball a r) :
    ‖deriv g z‖ ≤ 4096 * ‖deriv g y‖ ∧ ‖g z - g y‖ ≤ 8192 * r * ‖deriv g y‖ := by
  have H : ∀ y∈ball a r,∀ z∈ball a r,‖deriv g z‖≤4096*‖deriv g y‖ := by
    intro y hy z hz
    have hhalf := koebe_half_derivative_bounds (by positivity : 0<2*r) hg hi
    have hy' : y∈ball a (2*r/2) := by convert hy using 1 <;> ring
    have hz' : z∈ball a (2*r/2) := by convert hz using 1 <;> ring
    nlinarith [(hhalf y hy').2,(hhalf z hz').1,norm_nonneg (deriv g y)]
  refine ⟨H y hy z hz, ?_⟩
  have h3 := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le (f := g) (C := 4096 * ‖deriv g y‖)
    (fun w hw => hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw)))
    (fun w hw => H y hy w hw) hy hz
  refine h3.trans ?_
  have h4 : ‖z - y‖ ≤ 2 * r := by
    rw [mem_ball_iff_norm] at hy hz
    have : z - y = (z - a) - (y - a) := by ring
    rw [this]; linarith [norm_sub_le (z - a) (y - a)]
  calc 4096 * ‖deriv g y‖ * ‖z - y‖ ≤ 4096 * ‖deriv g y‖ * (2 * r) := by gcongr
    _ = _ := by ring

lemma near_unique {F : ℂ → ℂ} {w d : ℂ} (hF : HasStrictDerivAt F d w) (hd : d ≠ 0) {u v : ℂ → ℂ} {y : ℂ}
    (hu : ContinuousAt u y) (hv : ContinuousAt v y) (huy : u y = w) (hvy : v y = w)
    (h : ∀ᶠ z in 𝓝 y, F (u z) = F (v z)) : ∀ᶠ z in 𝓝 y, u z = v z := by
  have hs' := hF.hasStrictFDerivAt_equiv hd
  set e := hs'.toOpenPartialHomeomorph _
  have he : e.source ∈ 𝓝 w := e.open_source.mem_nhds hs'.mem_toOpenPartialHomeomorph_source
  filter_upwards [h, hu.preimage_mem_nhds (huy ▸ he), hv.preimage_mem_nhds (hvy ▸ he)] with z h1 h2 h3
  exact e.injOn h2 h3 h1

/-- `I` is a branch on `D(x, r)` of the inverse of `Ψ⁻¹ ∘ P^p ∘ Ψ`, `Ψ(z) = αz + γ`, and for `0 ≤ j ≤ p` the partial
branch `P^{p-j} ∘ Ψ ∘ I` stays within `C s_{k-j}` of `b_{k-j}`, with derivative of modulus comparable to `s_{k-j}`. -/
structure BD {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (k : ZMod p) (α γ : ℂ) (C : ℝ) (x : ℂ) (r : ℝ)
    (I : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ I (ball x r)
  right : ∀ z ∈ ball x r, (f c)^[p] (α * I z + γ) = α * z + γ
  size : ∀ z ∈ ball x r, ∀ j ≤ p, ‖(f c)^[p - j] (α * I z + γ) - B.b (k - j)‖ ≤ C * B.sp (k - j)
  lower : ∀ z ∈ ball x r, ∀ j ≤ p, B.sp (k - j) ≤ C * ‖deriv (fun y => (f c)^[p - j] (α * I y + γ)) z‖
  upper : ∀ z ∈ ball x r, ∀ j ≤ p, ‖deriv (fun y => (f c)^[p - j] (α * I y + γ)) z‖ ≤ C * B.sp (k - j)

section single
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p} {α γ : ℂ} {C : ℝ} {x : ℂ} {r : ℝ} {I : ℂ → ℂ}

lemma BD.C_nonneg (h : BD B k α γ C x r I) (hp : 2 ≤ p) {z : ℂ} (hz : z ∈ ball x r) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.size z hz 0 (Nat.zero_le _))) (B.sp_pos hp _)

lemma BD.part_diff (h : BD B k α γ C x r I) (j : ℕ) :
    DifferentiableOn ℂ (fun y => (f c)^[p - j] (α * I y + γ)) (ball x r) :=
  ((differentiable_f c).iterate _).comp_differentiableOn ((h.diff.const_mul α).add_const γ)

lemma BD.part_right (h : BD B k α γ C x r I) {j : ℕ} (hj : j ≤ p) {z : ℂ} (hz : z ∈ ball x r) :
    (f c)^[j] ((f c)^[p - j] (α * I z + γ)) = α * z + γ := by
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, h.right z hz]

lemma inj_of_right {g : ℂ → ℂ} {S : Set ℂ} (hα : α ≠ 0) {j : ℕ} (h : ∀ z ∈ S, (f c)^[j] (g z) = α * z + γ) :
    InjOn g S := fun u hu v hv e => by
  have h1 := (h u hu).symm.trans ((congrArg _ e).trans (h v hv))
  simpa [hα] using h1

/-- **Step 3 of Proposition 7.2**, one step of the continuation: a branch continues to every disk whose double
contains no critical value, and the bounds persist by the Koebe distortion theorem. -/
theorem BD.propagate (h : BD B k α γ C x r I) (hp : 2 ≤ p) (hα : α ≠ 0) {x' : ℂ} {r' : ℝ} (hr' : 0 < r') {y : ℂ}
    (hy : y ∈ ball x r) (hy' : y ∈ ball x' r')
    (hc : ∀ z ∈ ball x' (2 * r'), ∀ j, 1 ≤ j → j ≤ p → α * z + γ ≠ crit c j) :
    ∃ I', BD B k α γ (8192 * (1 + r') * C) x' r' I' ∧ ∀ᶠ z in 𝓝 y, I' z = I z := by
  have hC := h.C_nonneg hp hy
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hbig : ball x' r' ⊆ ball x' (2 * r') := ball_subset_ball (by linarith)
  have hΨ : ∀ z ∈ ball x' (2 * r'), α * z + γ ∈ ball (α * x' + γ) (‖α‖ * (2 * r')) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    have : α * z + γ - (α * x' + γ) = α * (z - x') := by ring
    rw [this, norm_mul]; exact mul_lt_mul_of_pos_left hz hαn
  have hΨ' : ∀ w ∈ ball (α * x' + γ) (‖α‖ * (2 * r')), ∃ z ∈ ball x' (2 * r'), α * z + γ = w := fun w hw => by
    refine ⟨(w - γ) / α, ?_, by field_simp; ring⟩
    rw [mem_ball_iff_norm] at hw ⊢
    have : (w - γ) / α - x' = (w - (α * x' + γ)) / α := by field_simp; ring
    rw [this, norm_div, div_lt_iff₀ hαn]; linarith
  set w₀ := α * I y + γ
  have hw₀ : (f c)^[p] w₀ = α * y + γ := h.right y hy
  obtain ⟨G, hGd, hGr, hGw⟩ := exists_inverse_branch c (a := α * x' + γ) (R := ‖α‖ * (2 * r')) (by positivity) p w₀
    (fun j h1 h2 hj => by
      obtain ⟨z, hz, e⟩ := hΨ' _ hj
      exact hc z hz j h1 h2 e) (by rw [hw₀]; exact hΨ y (hbig hy'))
  rw [hw₀] at hGw
  set I' : ℂ → ℂ := fun z => (G (α * z + γ) - γ) / α
  have hI'G : ∀ z, α * I' z + γ = G (α * z + γ) := fun z => by simp only [I']; field_simp; ring
  have hI'd : DifferentiableOn ℂ I' (ball x' (2 * r')) :=
    ((hGd.comp (by fun_prop) hΨ).sub_const γ).div_const α
  have hI'r : ∀ z ∈ ball x' (2 * r'), (f c)^[p] (α * I' z + γ) = α * z + γ := fun z hz => by
    rw [hI'G, hGr _ (hΨ z hz)]
  have hI'y : I' y = I y := by simp only [I', hGw, w₀]; field_simp; ring
  -- agreement near `y`
  have hnear : ∀ᶠ z in 𝓝 y, I' z = I z := by
    have hId := (h.diff.differentiableAt (isOpen_ball.mem_nhds hy))
    have hI'dy := (hI'd.differentiableAt (isOpen_ball.mem_nhds (hbig hy')))
    have hs : HasStrictDerivAt (f c)^[p] (deriv (f c)^[p] w₀) w₀ :=
      (((differentiable_f c).iterate p).analyticAt w₀).hasStrictDerivAt
    have hne : deriv (f c)^[p] w₀ ≠ 0 := fun h0 => by
      have h1 : HasDerivAt (fun z => (f c)^[p] (α * I z + γ)) (deriv (f c)^[p] w₀ * (α * deriv I y)) y :=
        hs.hasDerivAt.comp y ((hId.hasDerivAt.const_mul α).add_const γ)
      have h2 : HasDerivAt (fun z => α * z + γ) α y := by
        simpa using ((hasDerivAt_id y).const_mul α).add_const γ
      have h3 := h1.unique (h2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using h.right z hz))
      rw [h0, zero_mul] at h3; exact hα h3.symm
    have := near_unique hs hne (u := fun z => α * I' z + γ) (v := fun z => α * I z + γ) (y := y)
      ((hI'dy.continuousAt.const_mul α).add_const γ) ((hId.continuousAt.const_mul α).add_const γ)
      (by simp only [hI'y, w₀]) rfl (by
        filter_upwards [isOpen_ball.mem_nhds hy, isOpen_ball.mem_nhds (hbig hy')] with z hz hz'
        rw [h.right z hz, hI'r z hz'])
    filter_upwards [this] with z hz
    simpa [hα] using hz
  refine ⟨I', ?_, hnear⟩
  have hK : ∀ j ≤ p, ∀ z ∈ ball x' r',
      let g := fun y => (f c)^[p - j] (α * I' y + γ)
      ‖deriv g z‖ ≤ 4096 * ‖deriv g y‖ ∧ ‖deriv g y‖ ≤ 4096 * ‖deriv g z‖ ∧ ‖g z - g y‖ ≤ 8192 * r' * ‖deriv g y‖ := by
    intro j hj z hz g
    have hg : DifferentiableOn ℂ g (ball x' (2 * r')) :=
      ((differentiable_f c).iterate _).comp_differentiableOn ((hI'd.const_mul α).add_const γ)
    have hi : InjOn g (ball x' (2 * r')) := inj_of_right (c := c) (γ := γ) hα (j := j) fun z hz => by
      simp only [g]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, hI'r z hz]
    exact ⟨(koebe_two hr' hg hi hy' hz).1, (koebe_two hr' hg hi hz hy').1, (koebe_two hr' hg hi hy' hz).2⟩
  have hgy : ∀ j, (fun y => (f c)^[p - j] (α * I' y + γ)) =ᶠ[𝓝 y] fun y => (f c)^[p - j] (α * I y + γ) := fun j => by
    filter_upwards [hnear] with z hz; rw [hz]
  refine ⟨hI'd.mono hbig, fun z hz => hI'r z (hbig hz), fun z hz j hj => ?_, fun z hz j hj => ?_, fun z hz j hj => ?_⟩
  · obtain ⟨-, -, h3⟩ := hK j hj z hz
    have h4 := h.size y hy j hj
    have h5 := h.upper y hy j hj
    rw [(hgy j).deriv_eq] at h3
    simp only [hI'y] at h3
    have hs := (B.sp_pos hp (k - j)).le
    have e : (f c)^[p - j] (α * I' z + γ) - B.b (k - j) = ((f c)^[p - j] (α * I' z + γ) - (f c)^[p - j] (α * I y + γ)) +
      ((f c)^[p - j] (α * I y + γ) - B.b (k - j)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    calc _ ≤ 8192 * r' * (C * B.sp (k - j)) + C * B.sp (k - j) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC hs]
  · obtain ⟨-, h2, -⟩ := hK j hj z hz
    have h5 := h.lower y hy j hj
    rw [(hgy j).deriv_eq] at h2
    refine h5.trans ((mul_le_mul_of_nonneg_left h2 hC).trans ?_)
    have h6 := norm_nonneg (deriv (fun y => (f c)^[p - j] (α * I' y + γ)) z)
    nlinarith [mul_nonneg hC h6, mul_nonneg (mul_nonneg hC h6) hr'.le]
  · obtain ⟨h1, -, -⟩ := hK j hj z hz
    have h5 := h.upper y hy j hj
    rw [(hgy j).deriv_eq] at h1
    have hs := (B.sp_pos hp (k - j)).le
    refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by norm_num)).trans ?_)
    nlinarith [mul_nonneg hC hs, mul_nonneg (mul_nonneg hC hs) hr'.le]


theorem BD.overlap_count (h : BD B k α γ C x r I) (hp : 2 ≤ p) (hα : α ≠ 0) {v : ℂ} {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (hsub : ball v (t + τ) ⊆ ball x r) (hpole : ∀ z ∈ ball x r, ∀ i, α * z + γ ≠ B.b i) {ν : ℕ}
    (hν : (1 + 8 * C ^ 3 / τ) ^ 2 ≤ ν) :
    ∀ z : ℂ, ∑ j∈Finset.range p, ((fun y=> (f c)^[p-j] (α*I y+γ)) '' closedBall v t).indicator (fun _=>(1:ℝ)) z ≤ (ν:ℝ) := by
  classical
  intro z
  set g : ℕ → ℂ → ℂ := fun j y => (f c)^[p - j] (α * I y + γ)
  have hv : v ∈ ball x r := hsub (mem_ball_self (by linarith))
  have hC := h.C_nonneg hp hv
  have hC0 : 0 < C := by
    refine hC.lt_of_ne fun h0 => ?_
    have := h.lower v hv 0 (Nat.zero_le _)
    rw [← h0, zero_mul] at this
    linarith [B.sp_pos hp (k - (0 : ℕ))]
  set s := (Finset.range p).filter fun j => z ∈ g j '' closedBall v t
  have h1 : ∑ j∈Finset.range p, (g j '' closedBall v t).indicator (fun _=>(1:ℝ)) z = (s.card:ℝ) := by
    simp only [s,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hm : z∈g j '' closedBall v t <;> simp [hm]
  change (∑ j∈Finset.range p, (g j '' closedBall v t).indicator (fun _=>(1:ℝ)) z)≤(ν:ℝ)
  rw [h1]
  rcases s.eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
  · simp [he]
  set d := infDist z (range B.b)
  have hdle : ∀ i, d ≤ ‖z - B.b i‖ := fun i => by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨i, rfl⟩
  have key : ∀ j ∈ s, j < p ∧ ‖z - B.b (k - j)‖ ≤ C * B.sp (k - j) ∧ τ / (4 * C) * B.sp (k - j) ≤ d := fun j hj => by
    obtain ⟨hjp, y, hy, rfl⟩ := Finset.mem_filter.1 hj
    have hjp := Finset.mem_range.1 hjp
    have hyb : ball y τ ⊆ ball x r := (ball_subset_ball' (by
      have := mem_closedBall.1 hy; linarith)).trans hsub
    have hyx : y ∈ ball x r := hyb (mem_ball_self hτ)
    refine ⟨hjp, h.size y hyx j hjp.le, ?_⟩
    have hq := KoebeQuarter.quarter' hτ ((h.part_diff j).mono hyb)
      (inj_of_right (c := c) (γ := γ) hα (j := j) fun z hz => h.part_right hjp.le (hyb hz))
    have hlow := h.lower y hyx j hjp.le
    have hle : τ / (4 * C) * B.sp (k - j) ≤ τ * ‖deriv (g j) y‖ / 4 := by
      calc _ ≤ τ / (4 * C) * (C * ‖deriv (g j) y‖) := by gcongr
        _ = _ := by field_simp
    refine hle.trans (le_infDist (range_nonempty B.b) |>.2 ?_)
    rintro _ ⟨i, rfl⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨z', hz', e⟩ := hq (mem_ball'.2 hlt)
    have h2 := h.part_right hjp.le (hyb hz')
    simp only at e
    rw [e, B.iterate_b] at h2
    exact hpole z' (hyb hz') _ h2.symm
  have hd0 : 0 < d := lt_of_lt_of_le (by have := B.sp_pos hp (k - j₀); positivity) (key j₀ hj₀).2.2
  have hinj : InjOn (fun j : ℕ => B.b (k - j)) s := fun i hi j hj e => by
    have h2 := sub_right_injective (B.inj e)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (key i hi).1, Nat.mod_eq_of_lt (key j hj).1] at h2
    exact h2
  have hpack := OffOneInverseLimitTools.packing (s := s.image fun j : ℕ => B.b (k - j)) (a := z) (R := 4 * C ^ 2 * d / τ) (ε := d / C)
    (by positivity) (by positivity) (by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨-, h2, h3⟩ := key j hj
      rw [norm_sub_rev]
      refine h2.trans ?_
      have h4 : B.sp (k - j) ≤ 4 * C * d / τ := by
        rw [le_div_iff₀ hτ]
        have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * C by positivity)
        have e : 4 * C * (τ / (4 * C) * B.sp (k - j)) = B.sp (k - j) * τ := by field_simp
        linarith
      calc C * B.sp (k - j) ≤ C * (4 * C * d / τ) := by gcongr
        _ = _ := by ring)
    (by
      intro w hw w' hw' hne
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hw'
      have h2 := (hdle _).trans (key j hj).2.1
      rw [div_le_iff₀ hC0]
      have h3 := B.sp_le (i := k - j) (j := k - j') fun e => hne (by rw [e])
      calc d ≤ C * B.sp (k - j) := h2
        _ ≤ C * ‖B.b (k - j) - B.b (k - j')‖ := by gcongr
        _ = _ := by ring)
  rw [Finset.card_image_of_injOn hinj] at hpack
  have e : 1 + 2 * (4 * C ^ 2 * d / τ) / (d / C) = 1 + 8 * C ^ 3 / τ := by field_simp; ring
  rw [e] at hpack
  exact_mod_cast hpack.trans hν

end single
end GeneralMultibrot.UnboundedA2
