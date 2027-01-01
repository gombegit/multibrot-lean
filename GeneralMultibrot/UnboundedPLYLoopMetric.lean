/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/AnnulC.lean & ArmLoop.lean.
The actual finite marked loop controls the width of the cyclic cover. -/
module
public import GeneralMultibrot.UnboundedPLYStripHarnack
public import GeneralMultibrot.UnboundedCuspUnseen
public import GeneralMultibrot.UnboundedPunctureCharts

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate
noncomputable section
namespace GeneralMultibrot.UnboundedPLYLoopMetric
open UnboundedCuspTheory UnboundedPunctureCharts
open GeneralMultibrot.CanonicalDeckStrip (mem_ball1)
open GeneralMultibrot.BoundedUniversalCoverCore
set_option maxHeartbeats 1000000

/-- Ambient curve has finitely many smooth pieces on the actual physical plane. -/
def PwSmooth (J:ℝ→ℂ):Prop:=ContinuousOn J (Icc 0 1) ∧
  ∃ T:Finset ℝ,∀ a b:ℝ,0≤a→a<b→b≤1→Disjoint (Ioo a b) (T:Set ℝ)→
    ContDiffOn ℝ 1 J (Icc a b)

/-- Actual hyperbolic length in the given plane domain. -/
def len (Y:Set ℂ) (γ:ℝ→ℂ):ℝ≥0∞:=∫⁻ t in Icc (0:ℝ) 1,ENNReal.ofReal (lam Y (γ t)*‖deriv γ t‖)

/-- Continuous homotopy lift over an actual convex compact or open source. -/
theorem lift_continuous_convex {Y:Set ℂ} {P:ℂ→ℂ} (hP:Univ Y P) (hY:IsOpen Y)
    {Ω:Set ℂ} (hC:Convex ℝ Ω) {g:ℂ→ℂ} (hg:ContinuousOn g Ω) (hm:MapsTo g Ω Y)
    {a b:ℂ} (ha:a∈Ω) (hb:‖b‖<1) (he:P b=g a) :
    ∃ δ:ℂ→ℂ,ContinuousOn δ Ω ∧ (∀ z∈Ω,‖δ z‖<1) ∧ (∀ z∈Ω,P (δ z)=g z) ∧ δ a=b := by
  classical
  letI : ContractibleSpace Ω:=hC.contractibleSpace ⟨a,ha⟩
  letI : LocallyPathConnectedSpace Ω:=hC.locallyPathConnectedSpace
  let G:C(Ω,Y):=⟨fun z=>⟨g z,hm z.2⟩,(continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _⟩
  obtain ⟨F,⟨hF0,hF⟩,_⟩:=(hP.toDCov.isCov isOpen_ball hY).existsUnique_continuousMap_lifts G
    ⟨a,ha⟩ ⟨b,mem_ball_zero_iff.mpr hb⟩ (Subtype.ext he)
  let δ:ℂ→ℂ:=fun z=>if hz:z∈Ω then (F ⟨z,hz⟩:ℂ) else b
  have hδ (z:ℂ) (hz:z∈Ω):δ z=(F ⟨z,hz⟩:ℂ):=dif_pos hz
  refine ⟨δ,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict];exact (continuous_subtype_val.comp F.continuous).congr (fun z=>(hδ _ z.2).symm)
  · intro z hz;rw [hδ z hz];exact mem_ball_zero_iff.mp (F ⟨z,hz⟩).2
  · intro z hz;rw [hδ z hz];exact congrArg Subtype.val (congrFun hF ⟨z,hz⟩)
  · rw [hδ a ha,hF0]

/-- `f' ≤ g` off finitely many points -/
lemma sub_le_lintegral {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg0 : ∀ t, 0 ≤ g t) (T : Finset ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Disjoint (Ioo a b) (T : Set ℝ) → ContinuousOn g (Ioo a b) ∧
      ∀ t ∈ Ioo a b, ∃ f', HasDerivAt f f' t ∧ f' ≤ g t) :
    ENNReal.ofReal (f 1 - f 0) ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
  classical
  have key : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (T.filter (· ∈ Ioo a b)).card ≤ n →
      ENNReal.ofReal (f b - f a) ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hb hn
      have hd : Disjoint (Ioo a b) (T : Set ℝ) := by
        rw [Set.disjoint_left]; intro t ht htT
        have : t ∈ T.filter (· ∈ Ioo a b) := Finset.mem_filter.2 ⟨htT, ht⟩
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this; simp at this
      obtain ⟨h1, h2⟩ := h a b ha hab hb hd
      by_cases htop : ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) = ⊤
      · rw [htop]; exact le_top
      have hm : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := by
        rw [← restrict_Ioo_eq_restrict_Ioc]; exact h1.aestronglyMeasurable measurableSet_Ioo
      have hi : IntegrableOn g (Ioc a b) := ⟨hm, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]; exact lt_top_iff_ne_top.2 htop⟩
      choose! f' hf' hf'g using h2
      have h3 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab.le (hf.mono (Icc_subset_Icc ha hb))
        (fun t ht => (hf' t ht).hasDerivWithinAt) ((integrableOn_Icc_iff_integrableOn_Ioc).2 hi) hf'g
      rw [intervalIntegral.integral_of_le hab.le] at h3
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg0)]
      exact ENNReal.ofReal_le_ofReal h3
    | succ n ih =>
      intro a b ha hab hb hn
      rcases (T.filter (· ∈ Ioo a b)).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
      · exact ih a b ha hab hb (by rw [h0]; simp)
      obtain ⟨hcT, hc⟩ := Finset.mem_filter.1 hc
      have hcard : ∀ a' b', Ioo a' b' ⊆ Ioo a b → c ∉ Ioo a' b' → (T.filter (· ∈ Ioo a' b')).card ≤ n := fun a' b' hs hcn => by
        have : T.filter (· ∈ Ioo a' b') ⊂ T.filter (· ∈ Ioo a b) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun he => ?_⟩
          · rw [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, hs ht.2⟩
          · have : c ∈ T.filter (· ∈ Ioo a' b') := he ▸ Finset.mem_filter.2 ⟨hcT, hc⟩
            exact hcn (Finset.mem_filter.1 this).2
        have := Finset.card_lt_card this; omega
      have h1 := ih a c ha hc.1 (hc.2.le.trans hb) (hcard _ _ (Ioo_subset_Ioo_right hc.2.le) fun h => lt_irrefl _ h.2)
      have h2 := ih c b (ha.trans hc.1.le) hc.2 hb (hcard _ _ (Ioo_subset_Ioo_left hc.1.le) fun h => lt_irrefl _ h.1)
      rw [← Ioc_union_Ioc_eq_Ioc hc.1.le hc.2.le, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      calc _ = ENNReal.ofReal ((f c - f a) + (f b - f c)) := by congr 1; ring
        _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add h1 h2)
  refine (key _ 0 1 le_rfl one_pos le_rfl le_rfl).trans (lintegral_mono_set Ioc_subset_Icc_self)

/-- `γ₀` and `γ₁` are freely homotopic in `Y`, as closed curves on `[0, 1]`. -/
def FreeHtpy (Y : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) : Prop := ∃ H : ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1) ∧ MapsTo H (Icc 0 1 ×ℂ Icc 0 1) Y ∧
  (∀ t ∈ Icc (0 : ℝ) 1, H (t * I) = γ₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (1 + t * I) = γ₁ t) ∧ ∀ s ∈ Icc (0 : ℝ) 1, H (s + I) = H s

lemma FreeHtpy.symm {Y : Set ℂ} {γ₀ γ₁ : ℝ → ℂ} (h : FreeHtpy Y γ₀ γ₁) : FreeHtpy Y γ₁ γ₀ := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun z : ℂ => 1 - conj z) (Icc 0 1 ×ℂ Icc 0 1) (Icc 0 1 ×ℂ Icc 0 1) := fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> assumption
  refine ⟨fun z => H (1 - conj z), h1.comp (by fun_prop) hm, h2.comp hm, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · rw [← h4 t ht]; simp
  · rw [← h3 t ht]; simp
  · have := h5 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    push_cast at this
    simp only [map_add, conj_ofReal, conj_I]
    rw [← this]; congr 1; ring

/-- A deck transformation of a lift is carried along a free homotopy. -/
lemma FreeHtpy.deck {Y : Set ℂ} {P : ℂ→ℂ} (hP : Univ Y P) (hY : IsOpen Y) {R : ℂ → ℂ} (hR : ContinuousOn R (ball 0 1)) (hRm : MapsTo R (ball 0 1) (ball 0 1))
    (hRP : ∀ z ∈ ball (0 : ℂ) 1, P (R z) = P z) {γ₀ γ₁ δ₀ : ℝ → ℂ} (h : FreeHtpy Y γ₀ γ₁) (hc : ContinuousOn δ₀ (Icc 0 1))
    (hδ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ₀ t‖ < 1) (hδ : ∀ t ∈ Icc (0 : ℝ) 1, P (δ₀ t) = γ₀ t) (he : δ₀ 1 = R (δ₀ 0)) :
    ∃ δ₁ : ℝ → ℂ, ContinuousOn δ₁ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖δ₁ t‖ < 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, P (δ₁ t) = γ₁ t) ∧ δ₁ 1 = R (δ₁ 0) := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (s + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs t ht => ⟨by simpa using hs, by simpa using ht⟩
  have hconv : Convex ℝ (Icc 0 1 ×ℂ Icc 0 1 : Set ℂ) :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  have m0 : (0 : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := by simpa using mem 0 z0 0 z0
  obtain ⟨G, k1, k2, k3, k4⟩ := lift_continuous_convex hP hY hconv h1 h2 m0 (hδ1 0 z0) (by rw [hδ 0 z0, ← h3 0 z0]; simp)
  have e1 : ∀ t ∈ Icc (0 : ℝ) 1, G (t * I) = δ₀ t := lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (q := P)
    (k1.comp (by fun_prop) fun t ht => by simpa using mem 0 z0 t ht) hc (fun t ht => hP.inj_near (k2 _ (by simpa using mem 0 z0 t ht)))
    (fun t ht => by rw [k3 _ (by simpa using mem 0 z0 t ht), h3 t ht, hδ t ht]) z0 (by simpa using k4)
  have ms : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by simpa using mem s hs 0 z0
  have ms' : ∀ s ∈ Icc (0 : ℝ) 1, (s + I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by simpa using mem s hs 1 z1
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, G (s + I) = R (G s) := lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (q := P)
    (k1.comp (by fun_prop) ms') (hR.comp (k1.comp (by fun_prop) ms) fun s hs => mem_ball1.2 (k2 _ (ms s hs)))
    (fun s hs => hP.inj_near (k2 _ (ms' s hs)))
    (fun s hs => by rw [k3 _ (ms' s hs), hRP _ (mem_ball1.2 (k2 _ (ms s hs))), k3 _ (ms s hs), h5 s hs]) z0 (by
      have a1 := e1 1 z1
      have a2 := e1 0 z0
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at a1 a2
      simp only [ofReal_zero, zero_add]
      rw [a1, a2, he])
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by simpa using mem 1 z1 t ht
  refine ⟨fun t => G (1 + t * I), k1.comp (by fun_prop) m1, fun t ht => k2 _ (m1 t ht), fun t ht => by rw [k3 _ (m1 t ht), h4 t ht], ?_⟩
  have := e2 1 z1
  simpa using this


/-- A finite-width logarithmic strip coordinate has derivative at most
2B times the disk hyperbolic density. The universal-cover local
isometry below therefore gives a lower actual loop length bound. -/
lemma strip_derivative_le {ξ:ℂ→ℂ} {B:ℝ} (hB:0<B)
    (hξ:DifferentiableOn ℂ ξ (ball (0:ℂ) 1))
    (hm:∀ z∈ball (0:ℂ) 1,0<(ξ z).re ∧ (ξ z).re<B)
    {z:ℂ} (hz:z∈ball (0:ℂ) 1) :
    ‖deriv ξ z‖≤2*B*(2/(1-‖z‖^2)) := by
  have hn:=mem_ball_zero_iff.mp hz
  let r:=1-‖z‖
  have hr:0<r:=sub_pos.mpr hn
  have hsub : ball z r⊆ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    have h := norm_add_le (w-z) z
    rw [sub_add_cancel] at h
    have hh := mem_ball_iff_norm.mp hw
    dsimp [r] at hh
    linarith
  have h:=UnboundedPLYHarnack.norm_deriv_le hr (hξ.mono hsub) (fun w hw=>(hm w (hsub hw)).1)
  have h1 : ‖deriv ξ z‖≤2*B/r:=h.trans (by gcongr;exact (hm z hz).2.le)
  have hpos:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  apply h1.trans
  have he : 1-‖z‖^2=r*(1+‖z‖):=by unfold r;ring
  rw [he]
  apply (div_le_iff₀ hr).2
  have hpos':0<1+‖z‖:=by positivity
  have hq:1+‖z‖≤2:=by linarith
  calc 2*B≤4*B/(1+‖z‖):=(le_div_iff₀ hpos').2 (by nlinarith [mul_le_mul_of_nonneg_left hq hB.le])
    _=2*B*(2/(r*(1+‖z‖)))*r:=by field_simp;norm_num

/-- A physical piecewise smooth loop with one positive marked deck turn
forces strip width at least π/L. The curvature convention is −1; the
factor 2 is harmless and avoids relying on an exact strip density theorem. -/
theorem strip_width_of_marked_lift {Y:Set ℂ} {P ξ:ℂ→ℂ} (hP:Univ Y P) (hY:IsOpen Y)
    {B L:ℝ} (hB:0<B) (hL:0<L)
    (hξ:DifferentiableOn ℂ ξ (ball (0:ℂ) 1))
    (hm:∀ z∈ball (0:ℂ) 1,0<(ξ z).re ∧ (ξ z).re<B)
    {γ δ:ℝ→ℂ} (hγ:PwSmooth γ) (hδc:ContinuousOn δ (Icc 0 1))
    (hδm:∀ t∈Icc (0:ℝ) 1,‖δ t‖<1) (hδ:∀ t∈Icc (0:ℝ) 1,P (δ t)=γ t)
    (hTurn:ξ (δ 1)=ξ (δ 0)+2*π*I)
    (hLen:len Y γ≤ENNReal.ofReal L) : π/L≤B := by
  have hφ:ContinuousOn (fun t=>(ξ (δ t)).im) (Icc 0 1) :=
    continuous_im.comp_continuousOn (hξ.continuousOn.comp hδc fun t ht=>mem_ball_zero_iff.mpr (hδm t ht))
  obtain ⟨hγc,T,hT⟩ := hγ
  have hI := sub_le_lintegral hφ (g:=fun t=>2*B*(lam Y (γ t)*‖deriv γ t‖))
    (fun t=>by positivity [lam_nonneg Y (γ t)]) T (fun a b ha hab hb hd=>by
      have k1:ContDiffOn ℝ 1 γ (Ioo a b):=(hT a b ha hab hb hd).mono Ioo_subset_Icc_self
      have hsub:Ioo a b⊆Icc 0 1:=fun t ht=>⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
      refine ⟨?_,fun t ht=>?_⟩
      · have e1:ContinuousOn (fun t=>lam Y (γ t)) (Ioo a b):=fun t ht=>by
          have h4:ContinuousAt (lam Y) (P (δ t)):=(hP.lam_cont hY (mem_ball_zero_iff.mpr (hδm t (hsub ht)))).1
          rw [hδ t (hsub ht)] at h4
          exact (ContinuousAt.comp (g:=lam Y) h4 (k1.continuousOn.continuousAt (Ioo_mem_nhds ht.1 ht.2))).continuousWithinAt
        exact continuousOn_const.mul (e1.mul (k1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm)
      · have ht':=hsub ht
        have hdt:=mem_ball_zero_iff.mpr (hδm t ht')
        have g1:HasDerivAt γ (deriv γ t) t:=((k1.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
        have g2:=(hP.diff.analyticAt (isOpen_ball.mem_nhds hdt)).hasStrictDerivAt
        have g0:=hP.deriv_ne _ hdt
        have g3:=(g2.to_localInverse g0).hasDerivAt
        rw [hδ t ht'] at g3
        have hδat : ContinuousAt δ t := (hδc.mono hsub).continuousAt (Ioo_mem_nhds ht.1 ht.2)
        have hδder:HasDerivAt δ ((deriv P (δ t))⁻¹*deriv γ t) t:=by
          refine (HasDerivAt.comp t g3 g1).congr_of_eventuallyEq ?_
          filter_upwards [hδat.eventually (g2.hasStrictFDerivAt_equiv g0).eventually_left_inverse,Ioo_mem_nhds ht.1 ht.2] with s hs hs'
          rw [hδ s (hsub hs')] at hs
          exact hs.symm
        let w':= (deriv P (δ t))⁻¹*deriv γ t
        have hξder:HasDerivAt (fun s=>ξ (δ s)) (deriv ξ (δ t)*w') t:=
          ((hξ.differentiableAt (isOpen_ball.mem_nhds hdt)).hasDerivAt).comp t hδder
        refine ⟨_,imCLM.hasFDerivAt.comp_hasDerivAt t hξder,?_⟩
        have h8:=hP.lam_mul hY hdt
        rw [hδ t ht'] at h8
        have h9:lam Y (γ t)*‖deriv γ t‖=2/(1-‖δ t‖^2)*‖w'‖:=by
          rw [←h8,norm_mul,norm_inv]
          have hnorm:=norm_ne_zero_iff.2 g0
          field_simp
        rw [h9]
        calc (deriv ξ (δ t)*w').im≤‖deriv ξ (δ t)*w'‖:=im_le_norm _
          _=‖deriv ξ (δ t)‖*‖w'‖:=norm_mul _ _
          _≤(2*B*(2/(1-‖δ t‖^2)))*‖w'‖:=mul_le_mul_of_nonneg_right (strip_derivative_le hB hξ hm hdt) (norm_nonneg _)
          _=2*B*(2/(1-‖δ t‖^2)*‖w'‖):=by ring)
  have hΔ : (ξ (δ 1)).im-(ξ (δ 0)).im=2*π:=by rw [hTurn];simp
  rw [hΔ] at hI
  have hJ : ∫⁻ t in Icc (0:ℝ) 1,ENNReal.ofReal (2*B*(lam Y (γ t)*‖deriv γ t‖))=
      ENNReal.ofReal (2*B)*len Y γ:=by
    simp_rw [ENNReal.ofReal_mul (show 0≤2*B by positivity)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hJ] at hI
  have h := hI.trans (show ENNReal.ofReal (2*B)*len Y γ ≤ ENNReal.ofReal (2*B)*ENNReal.ofReal L by gcongr)
  rw [←ENNReal.ofReal_mul (show 0≤2*B by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  apply (div_le_iff₀ hL).2
  linarith

end GeneralMultibrot.UnboundedPLYLoopMetric
