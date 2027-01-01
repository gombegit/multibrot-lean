/- Adapted degree-neutral part of Kaarel Kurik, mandelbrot-mlc, MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedCuspTheory
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.ProperExterior
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane

namespace GeneralMultibrot.SatelliteTwoCoords

/-! ## Conformal parametrizations by the half-plane, and the hyperbolic metric -/

/-- The upper half-plane as a set. -/
def Hp : Set ℂ := {z | 0 < z.im}

lemma isOpen_Hp : IsOpen Hp := isOpen_lt continuous_const continuous_im
lemma convex_Hp : Convex ℝ Hp := convex_halfSpace_im_gt 0
lemma coe_mem (a : ℍ) : (a : ℂ) ∈ Hp := a.im_pos
lemma I_mem : (I : ℂ) ∈ Hp := by simp [Hp]

/-- `φ` is a conformal map of the half-plane onto `V`. A domain `V` has such a `φ` exactly if it is simply connected
and not the whole plane (Riemann). -/
structure Conf (φ : ℂ → ℂ) (V : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ φ Hp
  inj : InjOn φ Hp
  img : φ '' Hp = V

/-- The hyperbolic distance of a simply connected domain `V`, transported from the half-plane by a Riemann map
(curvature `-1`, density `2/(1-|z|²)` in the disk, as in the paper). `Conf.hypDist_eq` shows that it does not depend
on the Riemann map. -/
noncomputable def hypDist (V : Set ℂ) (z w : ℂ) : ℝ :=
  sInf {d | ∃ (φ : ℂ → ℂ) (a b : ℍ), Conf φ V ∧ φ a = z ∧ φ b = w ∧ d = dist a b}

/-- The Cayley map from the disk to the half-plane. -/
noncomputable def cay (w : ℂ) : ℂ := I * (1 + w) / (1 - w)
/-- Its inverse. -/
noncomputable def chi (z : ℂ) : ℂ := (z - I) / (z + I)

lemma one_sub_ne {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  simp [this] at hw

lemma add_I_ne {z : ℂ} (hz : z ∈ Hp) : z + I ≠ 0 := by
  intro h
  have := congrArg im h
  simp only [add_im, I_im, zero_im] at this
  have h2 : 0 < z.im := hz
  linarith

lemma cay_im (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : (cay w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h := one_sub_ne hw
  have h2 : normSq (1 - w) ≠ 0 := by simpa using h
  rw [cay, div_im, Complex.sq_norm, Complex.sq_norm]
  field_simp
  simp [normSq_apply]; ring

lemma cay_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : cay w ∈ Hp := by
  have h := norm_pos_iff.2 (one_sub_ne hw)
  have h1 : ‖w‖ < 1 := by simpa using hw
  change 0 < (cay w).im
  rw [cay_im w hw]
  exact div_pos (by nlinarith [norm_nonneg w]) (by positivity)

lemma chi_cay {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : chi (cay w) = w := by
  have h := one_sub_ne hw
  have h2 := add_I_ne (cay_mem hw)
  rw [chi, div_eq_iff h2, cay]; field_simp; ring

lemma chi_norm (a : ℍ) : ‖chi a‖ = Real.tanh (dist a UpperHalfPlane.I / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, chi, norm_div, dist_eq_norm, dist_eq_norm]
  simp

lemma chi_mem {z : ℂ} (hz : z ∈ Hp) : chi z ∈ ball (0 : ℂ) 1 := by
  have := chi_norm ⟨z, hz⟩
  rw [mem_ball_zero_iff]
  exact this ▸ Real.tanh_lt_one _

lemma cay_chi {z : ℂ} (hz : z ∈ Hp) : cay (chi z) = z := by
  have h := one_sub_ne (chi_mem hz)
  have h2 := add_I_ne hz
  have h3 : 1 - chi z = 2 * I / (z + I) := by rw [chi]; field_simp; ring
  rw [cay, h3, chi]; field_simp; ring_nf

lemma cay_diff : DifferentiableOn ℂ cay (ball 0 1) := fun w hw => by
  have := one_sub_ne hw
  unfold cay; fun_prop (disch := assumption)

lemma chi_diff : DifferentiableOn ℂ chi Hp := fun w hw => by
  have := add_I_ne hw
  unfold chi; fun_prop (disch := assumption)

lemma cay_inj : InjOn cay (ball 0 1) := fun a ha b hb h => by rw [← chi_cay ha, h, chi_cay hb]
lemma chi_inj : InjOn chi Hp := fun a ha b hb h => by rw [← cay_chi ha, h, cay_chi hb]
lemma cay_zero : cay 0 = I := by simp [cay]
lemma chi_I : chi I = 0 := by simp [chi]

/-- The distance to `i` in the disk coordinate. -/
lemma dist_I (a : ℍ) : dist a UpperHalfPlane.I = Real.log ((1 + ‖chi a‖) / (1 - ‖chi a‖)) := by
  rw [chi_norm, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set d := dist a UpperHalfPlane.I
  have h1 := Real.exp_pos (d / 2)
  have h2 := Real.exp_pos (-(d / 2))
  have : (1 + (Real.exp (d / 2) - Real.exp (-(d / 2))) / 2 / ((Real.exp (d / 2) + Real.exp (-(d / 2))) / 2)) /
      (1 - (Real.exp (d / 2) - Real.exp (-(d / 2))) / 2 / ((Real.exp (d / 2) + Real.exp (-(d / 2))) / 2))
      = Real.exp (d / 2) / Real.exp (-(d / 2)) := by field_simp; ring
  rw [this, ← Real.exp_sub, Real.log_exp]; ring

lemma dist_I_mono {a b : ℍ} (h : ‖chi a‖ ≤ ‖chi b‖) : dist a UpperHalfPlane.I ≤ dist b UpperHalfPlane.I := by
  have hb : ‖chi b‖ < 1 := by simpa using chi_mem (coe_mem b)
  rw [dist_I, dist_I]
  refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The affine map of the half-plane that sends `i` to `p`. -/
noncomputable def aff (p : ℍ) (z : ℂ) : ℂ := p.re + p.im * z

lemma aff_mem (p : ℍ) {z : ℂ} (hz : z ∈ Hp) : aff p z ∈ Hp := by
  change 0 < (aff p z).im
  have : (aff p z).im = p.im * z.im := by simp [aff]
  rw [this]; exact mul_pos p.im_pos hz

lemma aff_I (p : ℍ) : aff p I = p := by
  apply Complex.ext <;> simp [aff]

/-- `aff p` as a map of `ℍ`. -/
noncomputable def affH (p a : ℍ) : ℍ := ⟨aff p a, aff_mem p (coe_mem a)⟩

lemma coe_affH (p a : ℍ) : (affH p a : ℂ) = aff p a := rfl

lemma affH_dist (p a b : ℍ) : dist (affH p a) (affH p b) = dist a b := by
  have h : ∀ a : ℍ, affH p a = p.re +ᵥ ((⟨p.im, p.im_pos⟩ : {x : ℝ // 0 < x}) • a) := fun a => by
    apply UpperHalfPlane.ext
    rw [coe_affH, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul, aff]
    simp
  rw [h, h, (UpperHalfPlane.isometry_real_vadd _).dist_eq, (UpperHalfPlane.isometry_pos_mul _).dist_eq]

lemma affH_I (p : ℍ) : affH p UpperHalfPlane.I = p := UpperHalfPlane.ext (by rw [coe_affH, UpperHalfPlane.coe_I, aff_I])

/-- The inverse of `aff p`. -/
noncomputable def affi (p : ℍ) (z : ℂ) : ℂ := (z - p.re) / p.im

lemma im_ne (p : ℍ) : (p.im : ℂ) ≠ 0 := by exact_mod_cast p.im_pos.ne'

lemma aff_affi (p : ℍ) (z : ℂ) : aff p (affi p z) = z := by
  have := im_ne p
  rw [aff, affi]; field_simp; ring

lemma affi_mem (p : ℍ) {z : ℂ} (hz : z ∈ Hp) : affi p z ∈ Hp := by
  have h1 : (aff p (affi p z)).im = p.im * (affi p z).im := by simp [aff]
  rw [aff_affi] at h1
  have h2 : 0 < z.im := hz
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 p.im_pos.le

lemma aff_diff (p : ℍ) : Differentiable ℂ (aff p) := by unfold aff; fun_prop
lemma affi_diff (p : ℍ) : Differentiable ℂ (affi p) := by unfold affi; fun_prop

lemma aff_image (p : ℍ) : aff p '' Hp = Hp := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact aff_mem p hw
  · intro hz; exact ⟨affi p z, affi_mem p hz, aff_affi p z⟩

lemma aff_inj (p : ℍ) : Function.Injective (aff p) := fun a b h => by
  have := im_ne p
  simp only [aff] at h
  exact mul_left_cancel₀ this (add_left_cancel h)

/-- **Schwarz-Pick** in the half-plane. -/
theorem schwarz_pick {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q Hp) (hm : MapsTo q Hp Hp) (a b : ℍ) :
    dist (⟨q a, hm (coe_mem a)⟩ : ℍ) ⟨q b, hm (coe_mem b)⟩ ≤ dist a b := by
  -- recenter `b` and `q b` at `i`
  set p : ℍ := ⟨q b, hm (coe_mem b)⟩ with hp
  set F : ℂ → ℂ := fun w => chi (affi p (q (aff b (cay w))))
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    refine chi_diff.comp ((affi_diff p).comp_differentiableOn (hq.comp ((aff_diff b).comp_differentiableOn cay_diff)
      fun w hw => aff_mem b (cay_mem hw))) fun w hw => ?_
    exact affi_mem p (hm (aff_mem b (cay_mem hw)))
  have hFm : MapsTo F (ball 0 1) (closedBall 0 1) := fun w hw =>
    ball_subset_closedBall (chi_mem (affi_mem p (hm (aff_mem b (cay_mem hw)))))
  have hbI : affi p (q b) = I := aff_inj p (by rw [aff_affi, aff_I])
  have hF0 : F 0 = 0 := by
    change chi (affi p (q (aff b (cay 0)))) = 0
    rw [cay_zero, aff_I, hbI, chi_I]
  -- the point
  set a' : ℍ := ⟨affi b a, affi_mem b (coe_mem a)⟩ with ha'
  have haa : affH b a' = a := UpperHalfPlane.ext (by rw [coe_affH]; exact aff_affi b a)
  set qa : ℍ := ⟨affi p (q a), affi_mem p (hm (coe_mem a))⟩
  have hqa : affH p qa = ⟨q a, hm (coe_mem a)⟩ := UpperHalfPlane.ext (by rw [coe_affH]; exact aff_affi p _)
  have h1 := Complex.norm_le_norm_of_mapsTo_ball hF hFm hF0 (z := chi a') (by simpa using chi_mem (coe_mem a'))
  have h2 : F (chi a') = chi qa := by
    change chi (affi p (q (aff b (cay (chi a'))))) = _
    rw [cay_chi (coe_mem a')]
    have : aff b a' = a := aff_affi b a
    rw [this]
  rw [h2] at h1
  have h3 := dist_I_mono (a := qa) (b := a') h1
  have h4 : dist (⟨q a, hm (coe_mem a)⟩ : ℍ) p = dist qa UpperHalfPlane.I := by
    have := affH_dist p qa UpperHalfPlane.I
    rwa [affH_I, hqa] at this
  have h5 : dist a b = dist a' UpperHalfPlane.I := by
    have := affH_dist b a' UpperHalfPlane.I
    rwa [affH_I, haa] at this
  rw [h4, h5]; exact h3

namespace Conf
variable {φ ψ : ℂ → ℂ} {V W : Set ℂ}

lemma isOpen (h : Conf φ V) : IsOpen V := by
  rw [← h.img, isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_Hp h.diff h.inj hz
  have h2 := (h.diff.analyticOnNhd isOpen_Hp z hz).hasStrictDerivAt.map_nhds_eq h1
  rw [← h2]; exact image_mem_map (isOpen_Hp.mem_nhds hz)

lemma mem (h : Conf φ V) {z : ℂ} (hz : z ∈ Hp) : φ z ∈ V := h.img ▸ mem_image_of_mem φ hz

lemma isPreconnected (h : Conf φ V) : IsPreconnected V := by
  rw [← h.img]; exact convex_Hp.isPreconnected.image _ h.diff.continuousOn

/-- The inverse map. -/
noncomputable def inv (φ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn φ Hp

lemma inv_mem (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : inv φ z ∈ Hp :=
  Function.invFunOn_mem (by rw [← h.img] at hz; exact hz)

lemma map_inv (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : φ (inv φ z) = z :=
  Function.invFunOn_eq (by rw [← h.img] at hz; exact hz)

lemma inv_map (h : Conf φ V) {z : ℂ} (hz : z ∈ Hp) : inv φ (φ z) = z :=
  h.inj (h.inv_mem (h.mem hz)) hz (h.map_inv (h.mem hz))

lemma inv_hasDerivAt (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : HasDerivAt (inv φ) (deriv φ (inv φ z))⁻¹ z := by
  have hm := h.inv_mem hz
  have h1 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_Hp h.diff h.inj hm
  have h2 := (h.diff.analyticOnNhd isOpen_Hp _ hm).hasStrictDerivAt
  refine HasDerivAt.of_local_left_inverse ?_ h2.hasDerivAt h1 ?_
  · -- continuity: `φ` is open
    rw [ContinuousAt, tendsto_def]
    intro s hs
    have h3 : φ '' (s ∩ Hp) ∈ 𝓝 z := by
      have h4 := h2.map_nhds_eq h1
      rw [h.map_inv hz] at h4
      rw [← h4]; exact image_mem_map (inter_mem hs (isOpen_Hp.mem_nhds hm))
    filter_upwards [h3] with y hy
    obtain ⟨x, ⟨hx, hxH⟩, rfl⟩ := hy
    rw [mem_preimage, h.inv_map hxH]; exact hx
  · filter_upwards [h.isOpen.mem_nhds hz] with y hy using h.map_inv hy

lemma inv_diff (h : Conf φ V) : DifferentiableOn ℂ (inv φ) V := fun _ hz =>
  (h.inv_hasDerivAt hz).differentiableAt.differentiableWithinAt

/-- Two Riemann maps give the same distances. -/
lemma dist_eq (h : Conf φ V) (h' : Conf ψ V) {a b a' b' : ℍ} (ha : φ a = ψ a') (hb : φ b = ψ b') :
    dist a b = dist a' b' := by
  have key : ∀ {φ ψ : ℂ → ℂ}, Conf φ V → Conf ψ V → ∀ {a b a' b' : ℍ}, φ a = ψ a' → φ b = ψ b' →
      dist a' b' ≤ dist a b := by
    intro φ ψ h h' a b a' b' ha hb
    have hq : DifferentiableOn ℂ (inv ψ ∘ φ) Hp := h'.inv_diff.comp h.diff fun z hz => h.mem hz
    have hm : MapsTo (inv ψ ∘ φ) Hp Hp := fun z hz => h'.inv_mem (h.mem hz)
    have := schwarz_pick hq hm a b
    have e1 : (⟨(inv ψ ∘ φ) a, hm (coe_mem a)⟩ : ℍ) = a' :=
      UpperHalfPlane.ext (by change inv ψ (φ a) = a'; rw [ha, h'.inv_map (coe_mem a')])
    have e2 : (⟨(inv ψ ∘ φ) b, hm (coe_mem b)⟩ : ℍ) = b' :=
      UpperHalfPlane.ext (by change inv ψ (φ b) = b'; rw [hb, h'.inv_map (coe_mem b')])
    rwa [e1, e2] at this
  exact le_antisymm (key h' h ha.symm hb.symm) (key h h' ha hb)

theorem hypDist_eq (h : Conf φ V) (a b : ℍ) : hypDist V (φ a) (φ b) = dist a b := by
  have : {d | ∃ (ψ : ℂ → ℂ) (a' b' : ℍ), Conf ψ V ∧ ψ a' = φ a ∧ ψ b' = φ b ∧ d = dist a' b'} = {dist a b} := by
    ext d; constructor
    · rintro ⟨ψ, a', b', hψ, ha, hb, rfl⟩; exact hψ.dist_eq h ha hb
    · rintro rfl; exact ⟨φ, a, b, h, rfl, rfl, rfl⟩
  rw [hypDist, this, csInf_singleton]

/-- Recentering. -/
lemma aff (h : Conf φ V) (p : ℍ) : Conf (φ ∘ aff p) V where
  diff := h.diff.comp (aff_diff p).differentiableOn fun _ hz => aff_mem p hz
  inj := fun a ha b hb hab => aff_inj p (h.inj (aff_mem p ha) (aff_mem p hb) hab)
  img := by rw [image_comp, aff_image, h.img]

lemma exists_center (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : ∃ ψ, Conf ψ V ∧ ψ I = z :=
  ⟨_, h.aff ⟨inv φ z, h.inv_mem hz⟩, by rw [Function.comp, aff_I]; exact h.map_inv hz⟩

/-- A univalent function on `V` transports the parametrization. -/
lemma image (h : Conf φ V) (hd : DifferentiableOn ℂ ψ V) (hi : InjOn ψ V) : Conf (ψ ∘ φ) (ψ '' V) where
  diff := hd.comp h.diff fun _ hz => h.mem hz
  inj := hi.comp h.inj fun _ hz => h.mem hz
  img := by rw [image_comp, h.img]

end Conf

/-- A univalent map of the disk gives a parametrization. -/
lemma conf_of_disk {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1)) :
    Conf (ψ ∘ chi) (ψ '' ball 0 1) where
  diff := hd.comp chi_diff fun _ hz => chi_mem hz
  inj := hi.comp chi_inj fun _ hz => chi_mem hz
  img := by
    rw [image_comp]; congr 1
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact chi_mem hz
    · intro hw; exact ⟨cay w, cay_mem hw, chi_cay hw⟩

/-! ## Pulling back a Riemann map by a polynomial (covering theory and Riemann-Hurwitz) -/

lemma fiber_finite (P : Polynomial ℂ) (hP : P.natDegree ≠ 0) (y : ℂ) : ({z : ℂ | P.eval z = y}).Finite := by
  have h2 : P - Polynomial.C y ≠ 0 := fun h => hP (by rw [sub_eq_zero.1 h, Polynomial.natDegree_C])
  refine ((P - Polynomial.C y).roots.toFinset.finite_toSet).subset fun z hz => ?_
  have hz' : P.eval z = y := hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots h2, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hz', sub_self]

/-- A closed map with finite fibers restricts to a covering map on a component of the preimage of an open set, if it is
a local homeomorphism there. -/
lemma comp_covering {F : ℂ → ℂ} (hFc : Continuous F) (hcl : IsClosedMap F) (hfin : ∀ y, ({z | F z = y}).Finite)
    {V' : Set ℂ} (hV' : IsOpen V') {p : ℂ} (hp : F p ∈ V')
    (hloc : IsLocalHomeomorphOn F (connectedComponentIn (F ⁻¹' V') p)) :
    IsCoveringMap (fun x : connectedComponentIn (F ⁻¹' V') p =>
      (⟨F x, connectedComponentIn_subset (F ⁻¹' V') p x.2⟩ : V')) := by
  set V := connectedComponentIn (F ⁻¹' V') p with hV
  have hVo : IsOpen V := (hV'.preimage hFc).connectedComponentIn
  have hVs : V ⊆ F ⁻¹' V' := connectedComponentIn_subset _ _
  set q : V → V' := fun x => ⟨F x, hVs x.2⟩ with hq
  have hqc : Continuous q := (hFc.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap q := by
    have h1 : IsClosedMap (V'.restrictPreimage F) := hcl.restrictPreimage V'
    have h2 : IsClosedMap (inclusion hVs) := by
      refine (IsClosedEmbedding.mk (IsEmbedding.inclusion hVs) ?_).isClosedMap
      rw [range_inclusion]
      have : {x : (F ⁻¹' V' : Set ℂ) | (x : ℂ) ∈ V} = connectedComponent ⟨p, hp⟩ := by
        ext x
        rw [hV, connectedComponentIn_eq_image (show p ∈ F ⁻¹' V' from hp)]
        simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
      rw [this]; exact isClosed_connectedComponent
    exact h1.comp h2
  have hf : ∀ x ∈ (univ : Set V'), (q ⁻¹' {x}).Finite := fun x _ =>
    ((hfin x).preimage (f := ((↑) : V → ℂ)) Subtype.val_injective.injOn).subset fun z hz => congrArg Subtype.val hz
  have hl : IsLocalHomeomorph q := by
    refine IsLocalHomeomorph.of_comp (g := ((↑) : V' → ℂ)) ?_ hV'.isOpenEmbedding_subtypeVal.isLocalHomeomorph hqc
    have h2 := hloc.comp (f := ((↑) : V → ℂ)) (s := univ)
      hVo.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => x.2)
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 h2
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hf (by
      rw [preimage_univ]; exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hl))

/-- The component of a preimage, over a domain with a Riemann map, that contains no critical point: the Riemann map
lifts. -/
theorem lift_component (P : Polynomial ℂ) (hP : P.natDegree ≠ 0) {φ : ℂ → ℂ} {V' : Set ℂ} (hφ : Conf φ V') {p : ℂ}
    (hp : P.eval p ∈ V') (hne : ∀ x ∈ connectedComponentIn (P.eval ⁻¹' V') p, P.derivative.eval x ≠ 0) :
    ∃ ψ, Conf ψ (connectedComponentIn (P.eval ⁻¹' V') p) ∧ (∀ w ∈ Hp, P.eval (ψ w) = φ w) ∧
      ψ (Conf.inv φ (P.eval p)) = p := by
  classical
  set V := connectedComponentIn (P.eval ⁻¹' V') p with hV
  have hPc : Continuous fun x => P.eval x := P.continuous
  have hpre : IsOpen (P.eval ⁻¹' V') := hφ.isOpen.preimage hPc
  have hVo : IsOpen V := hpre.connectedComponentIn
  have hVs : V ⊆ P.eval ⁻¹' V' := connectedComponentIn_subset _ _
  have hpV : p ∈ V := mem_connectedComponentIn hp
  let q : V → V' := fun x => ⟨P.eval x, hVs x.2⟩
  have hcov : IsCoveringMap q := comp_covering hPc P.isClosedMap_eval (fiber_finite P hP) hφ.isOpen hp fun x hx =>
    ⟨((P.hasStrictDerivAt x).hasStrictFDerivAt_equiv (hne x hx)).toOpenPartialHomeomorph _,
      ((P.hasStrictDerivAt x).hasStrictFDerivAt_equiv (hne x hx)).mem_toOpenPartialHomeomorph_source, by rfl⟩
  -- the lift
  have : ContractibleSpace Hp := convex_Hp.contractibleSpace ⟨I, I_mem⟩
  have : LocallyPathConnectedSpace Hp := isOpen_Hp.locallyPathConnectedSpace
  let g : C(Hp, V') := ⟨fun w => ⟨φ w, hφ.mem w.2⟩, (continuousOn_iff_continuous_domRestrict.1
    hφ.diff.continuousOn).subtype_mk _⟩
  have ha : Conf.inv φ (P.eval p) ∈ Hp := hφ.inv_mem hp
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts g ⟨_, ha⟩ ⟨p, hpV⟩
    (Subtype.ext (hφ.map_inv hp).symm)
  let ψ : ℂ → ℂ := fun w => if h : w ∈ Hp then (Λ ⟨w, h⟩ : ℂ) else 0
  have hψ : ∀ w (h : w ∈ Hp), ψ w = Λ ⟨w, h⟩ := fun w h => dite_eq_left h
  have hψV : ∀ w ∈ Hp, ψ w ∈ V := fun w h => by rw [hψ w h]; exact (Λ ⟨w, h⟩).2
  have hPψ : ∀ w ∈ Hp, P.eval (ψ w) = φ w := fun w h => by
    rw [hψ w h]; exact congrArg Subtype.val (congrFun hΛ ⟨w, h⟩)
  have hψc : ContinuousOn ψ Hp := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp Λ.continuous).congr fun y => ?_
    rw [domRestrict_apply, hψ _ y.2]; rfl
  have hψi : InjOn ψ Hp := fun a ha b hb h => hφ.inj ha hb (by rw [← hPψ a ha, h, hPψ b hb])
  have hψd : DifferentiableOn ℂ ψ Hp := fun w hw => by
    -- `P ∘ ψ = φ` with `P' ≠ 0`
    have h0 := hne _ (hψV w hw)
    have hs := (P.hasStrictDerivAt (ψ w)).hasStrictFDerivAt_equiv h0
    set R := hs.localInverse P.eval _ _
    have hR : HasStrictDerivAt R (P.derivative.eval (ψ w))⁻¹ (P.eval (ψ w)) :=
      (P.hasStrictDerivAt (ψ w)).to_localInverse h0
    have h1 : ∀ᶠ x in 𝓝 (ψ w), R (P.eval x) = x := hs.eventually_left_inverse
    have h2 : ∀ᶠ y in 𝓝 w, R (φ y) = ψ y := by
      filter_upwards [(hψc.continuousAt (isOpen_Hp.mem_nhds hw)).eventually h1, isOpen_Hp.mem_nhds hw] with y hy hyH
      rw [← hPψ y hyH]; exact hy
    have h3 : DifferentiableAt ℂ (fun y => R (φ y)) w := by
      refine DifferentiableAt.comp (g := R) w ?_ (hφ.diff.differentiableAt (isOpen_Hp.mem_nhds hw))
      rw [← hPψ w hw]; exact hR.hasDerivAt.differentiableAt
    exact (h3.congr_of_eventuallyEq (h2.mono fun y hy => hy.symm)).differentiableWithinAt
  refine ⟨ψ, ⟨hψd, hψi, ?_⟩, hPψ, by rw [hψ _ ha, hΛ0]⟩
  -- surjectivity
  have hUo : IsOpen (ψ '' Hp) := (Conf.mk hψd hψi rfl).isOpen
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hψV w hw) ?_
  set θ : ℂ → ℂ := fun z => ψ (Conf.inv φ (P.eval z)) - z with hθ
  have hθc : ContinuousOn θ V := by
    refine ContinuousOn.sub (hψc.comp (hφ.inv_diff.continuousOn.comp hPc.continuousOn fun z hz => hVs hz) fun z hz =>
      hφ.inv_mem (hVs hz)) continuousOn_id
  have hO : IsOpen (V ∩ θ ⁻¹' {0}ᶜ) := hθc.isOpen_inter_preimage hVo isOpen_compl_singleton
  refine (isPreconnected_connectedComponentIn (F := P.eval ⁻¹' V') (x := p)).subset_left_of_subset_union hUo hO ?_ ?_ ?_
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨-, h⟩
    refine h ?_
    change ψ (Conf.inv φ (P.eval (ψ w))) - ψ w = 0
    rw [hPψ w hw, hφ.inv_map hw, sub_self]
  · intro z hz
    by_cases h : θ z = 0
    · exact Or.inl ⟨_, hφ.inv_mem (hVs hz), sub_eq_zero.1 h⟩
    · exact Or.inr ⟨hz, h⟩
  · exact ⟨p, hpV, _, ha, by rw [hψ _ ha, hΛ0]⟩

end GeneralMultibrot.SatelliteTwoCoords
