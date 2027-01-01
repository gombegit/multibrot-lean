/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/Annulus.lean sections 11-16.
Full-continuum exterior chart constructed independently, and true d preimage count. -/
module
public import GeneralMultibrot.UnboundedPLYReturn
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYHarnack
open GeneralMultibrot.CanonicalFullContinuum (ExteriorPair)
open GeneralMultibrot.CanonicalDeckStrip (Eqv ToLeft add_int_mem exp_add_int_I mean_shift exists_shift vstrip_mono)

/-- Actual full-continuum exterior chart, with the source notation. -/
structure Ext (K:Set ℂ) (φ Θ:ℂ→ℂ) : Prop extends ExteriorPair K φ Θ

namespace Ext
variable {K:Set ℂ} {φ Θ:ℂ→ℂ} (X:Ext K φ Θ)
include X
lemma φ_diff : DifferentiableOn ℂ φ {w|1<‖w‖}:=X.toExteriorPair.phi_diff
lemma φ_notMem (w:ℂ) (hw:1<‖w‖) : φ w∉K := X.toExteriorPair.phi_maps hw
lemma Θ_norm (u:ℂ) (hu:u∉K) : 1<‖Θ u‖:=X.toExteriorPair.theta_maps hu
lemma Θ_φ (w:ℂ) (hw:1<‖w‖) : Θ (φ w)=w := X.toExteriorPair.left w hw
lemma φ_Θ (u:ℂ) (hu:u∉K) : φ (Θ u)=u := X.toExteriorPair.right u hu
lemma inj : InjOn φ {w|1<‖w‖}:=X.toExteriorPair.phi_inj
lemma Θ_diff (_hK:IsClosed K) : DifferentiableOn ℂ Θ Kᶜ:=X.toExteriorPair.theta_diff
lemma Θ_cont {u:ℂ} (hu:u∉K):ContinuousAt Θ u:=by
  have hE : φ '' {w:ℂ|1<‖w‖}=Kᶜ:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact X.φ_notMem w hw
    · intro hz;exact ⟨Θ z,X.Θ_norm z hz,X.φ_Θ z hz⟩
  have hO : IsOpen Kᶜ := hE ▸ TauCeti.isOpen_image_of_differentiableOn_of_injOn (isOpen_lt continuous_const continuous_norm) X.φ_diff X.inj
  exact (X.toExteriorPair.theta_diff.differentiableAt (hO.mem_nhds hu)).continuousAt
lemma near {x:ℂ} (hx:x∈K) {ε:ℝ} (hε:0<ε):∀ᶠ u in 𝓝 x,u∉K→‖Θ u‖<1+ε:=
  X.toExteriorPair.near hx (by linarith)
lemma far {O:Set ℂ} (hO:IsOpen O) (hKO:K⊆O):∃ ρ>0,∀ w:ℂ,1<‖w‖→‖w‖<Real.exp ρ→φ w∈O:=
  X.toExteriorPair.low hO hKO
end Ext

lemma one_lt_exp_of {ρ:ℝ} {ζ:ℂ} (h:ζ∈vstrip ρ):1<‖exp ζ‖:=by rw [Complex.norm_exp,Real.one_lt_exp_iff];exact h.1
lemma exp_lt_of {ρ:ℝ} {ζ:ℂ} (h:ζ∈vstrip ρ):‖exp ζ‖<Real.exp ρ:=by rw [Complex.norm_exp];exact Real.exp_lt_exp.2 h.2

/-! ## 11. The exterior map near `K` -/

/-- the collar of `K` of width `η` in the exterior coordinate -/
def Wn (K : Set ℂ) (Θ : ℂ → ℂ) (η : ℝ) : Set ℂ := {u | u ∉ K → ‖Θ u‖ < Real.exp η}

variable {K : Set ℂ} {φ Θ : ℂ → ℂ}

lemma sub_Wn (η : ℝ) : K ⊆ Wn K Θ η := fun _ hu h => absurd hu h

lemma Wn_mono {η η' : ℝ} (h : η ≤ η') : Wn K Θ η ⊆ Wn K Θ η' := fun _ hu hK => (hu hK).trans_le (Real.exp_le_exp.2 h)

lemma Ext.isOpen_Wn (X : Ext K φ Θ) {η : ℝ} (hη : 0 < η) : IsOpen (Wn K Θ η) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  by_cases h : u ∈ K
  · have h1 : 0 < Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    filter_upwards [X.near h h1] with v hv hvK
    have := hv hvK; linarith
  · filter_upwards [(X.Θ_cont h).norm.eventually (gt_mem_nhds (hu h))] with v hv _ using hv

lemma Ext.mem_Wn (X : Ext K φ Θ) {η : ℝ} {ζ : ℂ} (h : 0 < ζ.re) : φ (exp ζ) ∈ Wn K Θ η ↔ ζ.re < η := by
  have h1 : 1 < ‖exp ζ‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 h
  constructor
  · intro h2
    have := h2 (X.φ_notMem _ h1)
    rwa [X.Θ_φ _ h1, Complex.norm_exp, Real.exp_lt_exp] at this
  · intro h2 _
    rwa [X.Θ_φ _ h1, Complex.norm_exp, Real.exp_lt_exp]

/-- a point off `K` in the logarithmic coordinate -/
lemma Ext.exists_log_coord (X : Ext K φ Θ) {u : ℂ} (hu : u ∉ K) : ∃ ζ : ℂ, 0 < ζ.re ∧ φ (exp ζ) = u ∧ exp ζ = Θ u := by
  have h1 := X.Θ_norm u hu
  have h0 : Θ u ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  exact ⟨log (Θ u), by rw [log_re]; exact Real.log_pos h1, by rw [exp_log h0, X.φ_Θ u hu], exp_log h0⟩

lemma Ext.Wn_sub (X : Ext K φ Θ) {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) : ∃ η > 0, Wn K Θ η ⊆ O := by
  obtain ⟨η, h1, h2⟩ := X.far hO hKO
  refine ⟨η, h1, fun u hu => ?_⟩
  by_cases h : u ∈ K
  · exact hKO h
  · have := h2 (Θ u) (X.Θ_norm u h) (hu h)
    rwa [X.φ_Θ u h] at this

/-! ## 12. Maps of degree two near `K` -/

/-- `F : D' → D` is a proper map of degree two between open sets, `D' ⋐ D`, and `K` is the set of the points that never leave `D'`; `K` is a full continuum. -/
structure Dyn (deg : ℕ) (F : ℂ → ℂ) (K D D' : Set ℂ) : Prop where
  deg_pos : 0 < deg
  F_diff : Differentiable ℂ F
  D_open : IsOpen D
  D'_open : IsOpen D'
  cpt : IsCompact (closure D')
  sub : closure D' ⊆ D
  maps : ∀ z ∈ D', F z ∈ D
  proper : ∀ z ∈ closure D', F z ∈ D → z ∈ D'
  fiber : ∀ v ∈ D \ K, (D' ∩ F ⁻¹' {v}).ncard = deg
  filled : K = {z | ∀ n, F^[n] z ∈ D'}
  conn : IsConnected K
  full : IsPreconnected Kᶜ
  nontriv : K.Nontrivial

namespace Dyn
variable {deg : ℕ} {F : ℂ → ℂ} {D D' : Set ℂ} (Y : Dyn deg F K D D')
include Y

lemma K_sub : K ⊆ D' := fun z hz => by rw [Y.filled] at hz; exact hz 0

lemma K_inv : ∀ z ∈ K, F z ∈ K := fun z hz => by rw [Y.filled] at hz ⊢; exact fun n => hz (n + 1)

lemma K_back : ∀ z ∈ D', F z ∈ K → z ∈ K := fun z hz h => by
  rw [Y.filled] at h ⊢
  rintro (_ | n)
  · exact hz
  · exact h n

/-- the points that stay in `D'` for `k` steps -/
def _root_.GeneralMultibrot.UnboundedPLYExterior.stay (F : ℂ → ℂ) (D' : Set ℂ) (k : ℕ) : Set ℂ := {z | ∀ i < k, F^[i] z ∈ D'}

lemma cont_iter (n : ℕ) : Continuous F^[n] := Y.F_diff.continuous.iterate n

lemma isOpen_stay (k : ℕ) : IsOpen (stay F D' k) := by
  have : stay F D' k = ⋂ i ∈ Finset.range k, F^[i] ⁻¹' D' := by ext z; simp [stay]
  rw [this]; exact isOpen_biInter_finset fun i _ => Y.D'_open.preimage (Y.cont_iter i)

lemma K_sub_stay (k : ℕ) : K ⊆ stay F D' k := fun z hz i _ => by rw [Y.filled] at hz; exact hz i

/-- the points that stay for a long time are close to `K` -/
lemma stay_sub {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) : ∃ k₀ ≥ 1, ∀ k ≥ k₀, stay F D' k ⊆ O := by
  set C : ℕ → Set ℂ := fun k => {z | ∀ i ≤ k, F^[i] z ∈ closure D'} \ O with hC
  have hcl : ∀ k, IsClosed (C k) := fun k => by
    have : C k = (⋂ i ∈ Finset.range (k + 1), F^[i] ⁻¹' closure D') \ O := by ext z; simp [hC]
    rw [this]; exact (isClosed_biInter fun i _ => isClosed_closure.preimage (Y.cont_iter i)).sdiff hO
  obtain ⟨k, hk⟩ : ∃ k, C k = ∅ := by
    by_contra! hne
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun i z hz => ⟨fun j hj => hz.1 j (hj.trans i.le_succ), hz.2⟩) hne
      (Y.cpt.of_isClosed_subset (hcl 0) fun z hz => hz.1 0 le_rfl) hcl
    rw [mem_iInter] at hz
    refine (hz 0).2 (hKO ?_)
    rw [Y.filled]
    intro n
    refine Y.proper _ ((hz n).1 n le_rfl) ?_
    rw [← Function.iterate_succ_apply' F]; exact Y.sub ((hz (n + 1)).1 _ le_rfl)
  refine ⟨k + 1, by omega, fun j hj z hz => ?_⟩
  by_contra h
  have : z ∈ C k := ⟨fun i hi => subset_closure (hz i (by omega)), h⟩
  rw [hk] at this; exact this

lemma isCompact_K : IsCompact K := by
  have h : K = ⋂ n : ℕ, F^[n] ⁻¹' closure D' := by
    ext z
    rw [mem_iInter]
    constructor
    · intro hz n; rw [Y.filled] at hz; exact subset_closure (hz n)
    · intro hz; rw [Y.filled]; intro n
      refine Y.proper _ (hz n) ?_
      rw [← Function.iterate_succ_apply' F]; exact Y.sub (hz (n + 1))
  have hcl : IsClosed K := by rw [h]; exact isClosed_iInter fun n => isClosed_closure.preimage (Y.cont_iter n)
  exact Y.cpt.of_isClosed_subset hcl (Y.K_sub.trans subset_closure)

end Dyn

/-! ## 13. The lift `B` of the map in the exterior coordinate -/

/-- `B` is the map `F` in the coordinate `ζ`, `u = φ(e^ζ)`, on `0 < Re ζ < ρ`, extended by reflection to `|Re ζ| < ρ`; `d` is its degree. `A` is the circle map: `A(e^ζ) = e^{B(ζ)}`. -/
structure Circ (F : ℂ → ℂ) (K : Set ℂ) (φ Θ A B : ℂ → ℂ) (ρ c : ℝ) (d : ℕ) : Prop where
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  d_pos : 0 < d
  diff : ∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s
  axis : ∀ s : ℂ, s.re = 0 → (B s).re = 0
  per : ∀ s : ℂ, |s.re| < ρ → B (s + 2 * π * I) = B s + d * (2 * π * I)
  exp_B : ∀ ζ ∈ vstrip ρ, exp (B ζ) = Θ (F (φ (exp ζ)))
  low : ∀ s : ℂ, 0 ≤ s.re → s.re < ρ → c * s.re ≤ (B s).re
  inj : InjOn B {s | |s.re| < ρ}
  A_exp : ∀ s : ℂ, |s.re| < ρ → A (exp s) = exp (B s)

lemma vstrip_abs {ρ : ℝ} {s : ℂ} (h : s ∈ vstrip ρ) : |s.re| < ρ := by rw [abs_of_pos h.1]; exact h.2

/-- positive real part of the derivative on a convex set -/
lemma re_lower {B : ℂ → ℂ} {ρ c : ℝ} (hd : ∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s) (hc : ∀ s : ℂ, |s.re| < ρ → c ≤ (deriv B s).re)
    {a b : ℂ} (ha : |a.re| < ρ) (hb : |b.re| < ρ) (hab : a ≠ b) : c ≤ ((B b - B a) / (b - a)).re := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, |(a + t * (b - a)).re| < ρ := fun t ht => by
    have e : (a + t * (b - a)).re = (1 - t) * a.re + t * b.re := by simp; ring
    rw [e]
    have h1 := abs_lt.1 ha
    have h2 := abs_lt.1 hb
    rw [abs_lt]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; constructor <;> linarith
    · constructor <;> nlinarith [ht.2]
  set f : ℝ → ℝ := fun t => (B (a + t * (b - a)) / (b - a)).re with hf
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (deriv B (a + t * (b - a))).re t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
      have := (h0.mul_const (b - a)).const_add a
      rwa [one_mul] at this
    have h2 := (HasDerivAt.comp t (hd _ (hm t ht)).hasDerivAt h1).div_const (b - a)
    rw [mul_div_cancel_right₀ _ hba] at h2
    exact reCLM.hasFDerivAt.comp_hasDerivAt t h2
  have h3 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := f) (C := c)
    (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hfd t (interior_subset ht)).deriv]; exact hc _ (hm t (interior_subset ht)))
    0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hf, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_zero, mul_one, add_sub_cancel] at h3
  rw [sub_div, sub_re]; exact h3

/-- **The circle map** [Jas26b, Section 3.3]: "By the reflection principle". -/
theorem exists_circ {deg : ℕ} {F : ℂ → ℂ} {D D' : Set ℂ} (Y : Dyn deg F K D D') (X : Ext K φ Θ) :
    ∃ A B ρ c d, Circ F K φ Θ A B ρ c d ∧ Wn K Θ ρ ⊆ D' := by
  have hp := Real.two_pi_pos
  have hKc := Y.isCompact_K.isClosed
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := X.Wn_sub Y.D'_open Y.K_sub
  have hin : ∀ ζ ∈ vstrip ρ₀, φ (exp ζ) ∈ D' ∧ φ (exp ζ) ∉ K := fun ζ hζ =>
    ⟨hsub₀ ((X.mem_Wn hζ.1).2 hζ.2), X.φ_notMem _ (one_lt_exp_of hζ)⟩
  have hFK : ∀ ζ ∈ vstrip ρ₀, F (φ (exp ζ)) ∈ Kᶜ := fun ζ hζ h => (hin ζ hζ).2 (Y.K_back _ (hin ζ hζ).1 h)
  have hφe : DifferentiableOn ℂ (fun ζ => F (φ (exp ζ))) (vstrip ρ₀) :=
    Y.F_diff.comp_differentiableOn (X.φ_diff.comp differentiable_exp.differentiableOn fun ζ hζ => one_lt_exp_of hζ)
  have hgd : DifferentiableOn ℂ (fun ζ => Θ (F (φ (exp ζ)))) (vstrip ρ₀) := (X.Θ_diff hKc).comp hφe hFK
  have hg1 : ∀ ζ ∈ vstrip ρ₀, 1 < ‖Θ (F (φ (exp ζ)))‖ := fun ζ hζ => X.Θ_norm _ (hFK ζ hζ)
  have hsc : IsSimplyConnected (vstrip ρ₀) := by
    have : ContractibleSpace (vstrip ρ₀) := (convex_vstrip (h := ρ₀)).contractibleSpace ⟨((ρ₀ / 2 : ℝ) : ℂ), by
      change (((ρ₀ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ₀
      rw [ofReal_re]; constructor <;> linarith⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨B₀, hBc, hBe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_vstrip hgd.continuousOn (by
    rintro ⟨ζ, hζ, h⟩
    have := hg1 ζ hζ
    simp only at h; rw [h, norm_zero] at this; linarith)
  have hBe : ∀ ζ ∈ vstrip ρ₀, exp (B₀ ζ) = Θ (F (φ (exp ζ))) := fun ζ hζ => hBe hζ
  have hBd : DifferentiableOn ℂ B₀ (vstrip ρ₀) := differentiableOn_of_lift (p := exp) isOpen_vstrip hgd hBc hBe
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hBpos : ∀ ζ ∈ vstrip ρ₀, 0 < (B₀ ζ).re := fun ζ hζ => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hBe ζ hζ)]; exact hg1 ζ hζ
  have hadd : ∀ ζ ∈ vstrip ρ₀, ζ + 2 * π * I ∈ vstrip ρ₀ := fun ζ hζ => by
    have := add_int_mem hζ 1; rwa [Int.cast_one, one_mul] at this
  have hexp1 : ∀ s : ℂ, exp (s + 2 * π * I) = exp s := fun s => by
    have := exp_add_int_I s 1; rwa [Int.cast_one, one_mul] at this
  -- `Re B₀ → 0`
  have hvan : ∀ η > 0, ∃ δ > 0, ∀ ζ ∈ vstrip ρ₀, ζ.re < δ → (B₀ ζ).re ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := X.Wn_sub ((X.isOpen_Wn hη).preimage Y.F_diff.continuous) fun z hz => sub_Wn η (Y.K_inv z hz)
    refine ⟨δ, hδ, fun ζ hζ h1 => ?_⟩
    have h2 : F (φ (exp ζ)) ∈ Wn K Θ η := h ((X.mem_Wn hζ.1).2 h1)
    have h3 := h2 (hFK ζ hζ)
    rw [← hBe ζ hζ, Complex.norm_exp, Real.exp_lt_exp] at h3; exact h3.le
  -- the degree
  have hm : ((ρ₀ / 2 : ℝ) : ℂ) ∈ vstrip ρ₀ := by
    change (((ρ₀ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ₀
    rw [ofReal_re]; constructor <;> linarith
  have hE : ∀ ζ ∈ vstrip ρ₀, exp (B₀ (ζ + 2 * π * I) - B₀ ζ) = 1 := fun ζ hζ => by
    rw [exp_sub, hBe _ (hadd ζ hζ), hBe ζ hζ, hexp1, div_self]
    intro h; have := hg1 ζ hζ; rw [h, norm_zero] at this; linarith
  obtain ⟨d', hd'⟩ := Complex.exp_eq_one_iff.1 (hE _ hm)
  have hperZ : ∀ ζ ∈ vstrip ρ₀, B₀ (ζ + 2 * π * I) = B₀ ζ + d' * (2 * π * I) := fun ζ hζ => by
    have := const_of_exp_eq_one (f := fun ζ => B₀ (ζ + 2 * π * I) - B₀ ζ) convex_vstrip.isPreconnected
      ((hBc.comp (by fun_prop) hadd).sub hBc) hE hζ hm
    rw [hd'] at this; linear_combination this
  set M : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I)).re with hM
  have hline : ∀ x ∈ Ioo 0 ρ₀, ∀ y : ℝ, (x + y * I : ℂ) ∈ vstrip ρ₀ := fun x hx y => by
    change (x + y * I : ℂ).re ∈ Ioo 0 ρ₀
    simpa using hx
  have hlc : ∀ x ∈ Ioo 0 ρ₀, Continuous fun y : ℝ => (B₀ (x + y * I)).re := fun x hx =>
    continuous_re.comp (hBc.comp_continuous (by fun_prop) (hline x hx))
  have hMs : ∀ x ∈ Ioo 0 ρ₀, ∀ x' ∈ Ioo 0 ρ₀, M x - 2 * π * d' * x = M x' - 2 * π * d' * x' := fun x hx x' hx' => by
    have h := mean_shift (J := Ioo 0 ρ₀) (g := fun s => B₀ s - (d' - 1) * s) ordConnected_Ioo (hBd.sub (by fun_prop)) (fun s hs => by
      simp only [hperZ s hs]; ring) hx hx'
    have e : ∀ x ∈ Ioo 0 ρ₀, ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re = M x - 2 * π * ((d' - 1) * x) := fun x hx => by
      have e1 : ∀ y : ℝ, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re = (B₀ (x + y * I)).re - (d' - 1) * x := fun y => by
        rw [sub_re]; congr 1
        have : ((d' : ℂ) - 1) = ((d' - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, re_ofReal_mul]; simp
      simp only [e1]
      rw [intervalIntegral.integral_sub ((hlc x hx).intervalIntegrable _ _) intervalIntegrable_const]
      simp [hM]; ring
    rw [e x hx, e x' hx'] at h
    linarith
  have hMpos : ∀ x ∈ Ioo 0 ρ₀, 0 < M x := fun x hx =>
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hlc x hx).intervalIntegrable _ _) (fun y _ => hBpos _ (hline x hx y)) hp
  have hMsmall : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Ioo 0 ρ₀, x < δ → M x ≤ 2 * π * η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := hvan η hη
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume) hp.le ((hlc x hx).intervalIntegrable _ _)
      (intervalIntegrable_const (c := η)) fun y _ => h _ (hline x hx y) (by simpa using hxδ)
    simpa using this
  have hdpos : 0 < d' := by
    by_contra! hneg
    have hneg' : (d' : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hx₀ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h1 := hMpos _ hx₀
    obtain ⟨δ, hδ, h⟩ := hMsmall (M (ρ₀ / 2) / (4 * π)) (by positivity)
    set x := min δ (ρ₀ / 2) / 2 with hx
    have hm0 : 0 < min δ (ρ₀ / 2) := lt_min hδ (by positivity)
    have hx1 : x < δ := by have := min_le_left δ (ρ₀ / 2); linarith
    have hx2 : x < ρ₀ / 2 := by have := min_le_right δ (ρ₀ / 2); linarith
    have hx3 : x ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h2 := h x hx3 hx1
    have h3 := hMs x hx3 _ hx₀
    have h4 : 2 * π * (M (ρ₀ / 2) / (4 * π)) = M (ρ₀ / 2) / 2 := by field_simp; ring
    have h5 : 2 * π * d' * (ρ₀ / 2) ≤ 2 * π * d' * x := by
      have : 2 * π * d' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hneg'
      exact mul_le_mul_of_nonpos_left hx2.le this
    linarith
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, d' = d := ⟨d'.toNat, (Int.toNat_of_nonneg hdpos.le).symm⟩
  have hd0 : 0 < d := by exact_mod_cast hdpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hdiv : ∀ s, (B₀ s / d).re = (B₀ s).re / d := fun s => by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_ofReal_re]
  -- reflection
  have hH : Half (fun s => B₀ s / d) (ρ₀ / 2) (2 * π) := by
    have e : 2 * (ρ₀ / 2) = ρ₀ := by ring
    refine ⟨by positivity, hp, ?_, fun s h0 h1 => ?_, fun η hη => ?_, fun s h0 h1 => ?_⟩
    · rw [e]; exact hBd.div_const _
    · rw [e] at h1; rw [hdiv]; exact div_pos (hBpos s ⟨h0, h1⟩) hdR
    · obtain ⟨δ, h1, h2⟩ := hvan (η * d) (by positivity)
      refine ⟨δ, h1, fun s h3 h4 h5 => ?_⟩
      rw [e] at h5; rw [hdiv, div_le_iff₀ hdR]; exact h2 s ⟨h3, h5⟩ h4
    · rw [e] at h1
      have := hperZ s ⟨h0, h1⟩
      push_cast at this ⊢
      rw [this]; field_simp
  obtain ⟨G, hG, hGe⟩ := hH.exists_lift
  set B : ℂ → ℂ := fun s => d * G s with hB
  have hBB : ∀ s : ℂ, 0 < s.re → B s = B₀ s := fun s hs => by simp only [hB, hGe s hs]; field_simp
  have hre : ∀ s, (B s).re = d * (G s).re := fun s => by
    simp only [hB]; rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, re_ofReal_mul]
  have hGd : ∀ s : ℂ, |s.re| < ρ₀ / 2 → DifferentiableAt ℂ G s := fun s hs => hG.diffAt (abs_lt.1 hs).1 (by linarith [(abs_lt.1 hs).2])
  have hBdiff : ∀ s : ℂ, |s.re| < ρ₀ / 2 → DifferentiableAt ℂ B s := fun s hs => (hGd s hs).const_mul _
  have hBper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → B (s + 2 * π * I) = B s + d * (2 * π * I) := fun s hs => by
    have := hG.period s (abs_lt.1 hs).1 (by linarith [(abs_lt.1 hs).2])
    simp only [hB]
    rw [show s + 2 * π * I = s + (2 * π : ℝ) * I by push_cast; ring, this]; ring
  -- the derivative on the axis, and near it
  have hdax : ∀ y : ℝ, 0 < (deriv B (y * I)).re := fun y => by
    have h1 := (hG.deriv_bounds y).1
    have h2 : deriv B (y * I) = d * deriv G (y * I) := ((hG.diffAt_axis y).hasDerivAt.const_mul (d : ℂ)).deriv
    rw [h2, show (d : ℂ) = ((d : ℝ) : ℂ) by simp, re_ofReal_mul]
    exact mul_pos hdR (lt_of_lt_of_le (by positivity) h1)
  have hSo : IsOpen {s : ℂ | |s.re| < ρ₀ / 2} := isOpen_lt (by fun_prop) continuous_const
  have hdc : ContinuousOn (deriv B) {s : ℂ | |s.re| < ρ₀ / 2} :=
    ((show DifferentiableOn ℂ B {s : ℂ | |s.re| < ρ₀ / 2} from fun s hs => (hBdiff s hs).differentiableWithinAt).deriv hSo).continuousOn
  have hdper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → deriv B (s + 2 * π * I) = deriv B s := fun s hs => by
    have h1 : (fun s => B (s + 2 * π * I)) =ᶠ[𝓝 s] fun s => B s + d * (2 * π * I) := by
      filter_upwards [hSo.mem_nhds hs] with z hz using hBper z hz
    rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]
  obtain ⟨c, hc0, ρ₁, hρ₁, hρ₁', hlow⟩ : ∃ c > 0, ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ / 2 ∧ ∀ s : ℂ, |s.re| < ρ₁ → c ≤ (deriv B s).re := by
    set S : Set ℂ := Icc 0 0 ×ℂ Icc 0 (2 * π) with hS
    have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
    have hSsub : S ⊆ {s : ℂ | |s.re| < ρ₀ / 2} := fun s hs => by
      have : s.re = 0 := le_antisymm hs.1.2 hs.1.1
      change |s.re| < ρ₀ / 2; rw [this, abs_zero]; exact half_pos hρ₀
    obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn ⟨0, by simp [hS, mem_reProdIm, hp.le]⟩ (continuous_re.comp_continuousOn (hdc.mono hSsub))
    have hz' : z = z.im * I := by
      have : z.re = 0 := le_antisymm hz.1.2 hz.1.1
      apply Complex.ext <;> simp [this]
    have hz0 : 0 < (deriv B z).re := by rw [hz']; exact hdax _
    set U : Set ℂ := {s : ℂ | |s.re| < ρ₀ / 2} ∩ (fun s => (deriv B s).re) ⁻¹' Ioi ((deriv B z).re / 2) with hU
    have hUo : IsOpen U := (continuous_re.comp_continuousOn hdc).isOpen_inter_preimage hSo isOpen_Ioi
    have hSU : S ⊆ U := fun s hs => ⟨hSsub hs, by
      have : (deriv B z).re ≤ (deriv B s).re := hmin hs
      change (deriv B z).re / 2 < (deriv B s).re; linarith⟩
    obtain ⟨ε, hε, hthick⟩ := hSc.exists_thickening_subset_open hUo hSU
    refine ⟨_, half_pos hz0, min ε (ρ₀ / 2), lt_min hε (by positivity), min_le_right _ _, fun s hs => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift s
    have hs1 : ∀ n : ℤ, (s + n * (2 * π * I)).re = s.re := fun n => by simp
    have hper' : ∀ n : ℤ, deriv B (s + n * (2 * π * I)) = deriv B s := fun n => by
      have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ₀ / 2 := fun n => by rw [hs1]; exact hs.trans_le (min_le_right _ _)
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← hdper _ (hs2 n)]; congr 1; push_cast; ring
      | pred n ih =>
        rw [← ih, ← hdper _ (hs2 _)]; congr 1; push_cast; ring
    have h1 : s + n * (2 * π * I) ∈ U := hthick (by
      rw [mem_thickening_iff]
      refine ⟨((s + n * (2 * π * I)).im : ℂ) * I, ⟨by simp, by simpa using hn⟩, ?_⟩
      have : s + n * (2 * π * I) - ((s + n * (2 * π * I)).im : ℂ) * I = (s.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, this, norm_real]; exact hs.trans_le (min_le_left _ _))
    have h2 : (deriv B z).re / 2 < (deriv B (s + n * (2 * π * I))).re := h1.2
    rw [hper'] at h2; exact h2.le
  have hsm : ∀ s : ℂ, |s.re| < ρ₁ → |s.re| < ρ₀ / 2 := fun s hs => hs.trans_le hρ₁'
  have hv : vstrip ρ₁ ⊆ vstrip ρ₀ := vstrip_mono (by linarith)
  have hax : ∀ s : ℂ, s.re = 0 → (B s).re = 0 := fun s hs => by rw [hre, hG.re_zero s hs, mul_zero]
  refine ⟨fun w => exp (B (log w)), B, ρ₁, c, d, ⟨hρ₁, hc0, hd0, fun s hs => hBdiff s (hsm s hs), hax, fun s hs => hBper s (hsm s hs), fun ζ hζ => ?_, fun s h0 h1 => ?_,
    fun a ha b hb hab => ?_, fun s hs => ?_⟩, (Wn_mono (by linarith)).trans hsub₀⟩
  · rw [hBB ζ hζ.1, hBe ζ (hv hζ)]
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, mul_zero, hax s h.symm]
    · have h2 := re_lower (fun s hs => hBdiff s (hsm s hs)) hlow (a := s.im * I) (b := s) (by simpa using hρ₁) (by rwa [abs_of_pos h]) (fun h3 => by
        have := congrArg Complex.re h3; simp at this; linarith)
      have h3 : s - s.im * I = (s.re : ℂ) := by apply Complex.ext <;> simp
      rw [h3, div_ofReal_re, sub_re, hax (s.im * I) (by simp), sub_zero, le_div_iff₀ h] at h2
      exact h2
  · by_contra hne
    have h2 := re_lower (fun s hs => hBdiff s (hsm s hs)) hlow ha hb hne
    rw [hab, sub_self, zero_div, zero_re] at h2; linarith
  · -- the principal branch
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero s))
    have hpn : ∀ n : ℤ, B (s + n * (2 * π * I)) = B s + (d * n : ℤ) * (2 * π * I) := fun n => by
      have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ₀ / 2 := fun n => by
        have : (s + n * (2 * π * I)).re = s.re := by simp
        rw [this]; exact hsm s hs
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have := hBper _ (hs2 n)
        rw [ih] at this
        push_cast at this ⊢
        rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
      | pred n ih =>
        have := hBper _ (hs2 (-n - 1))
        push_cast at this ih ⊢
        rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
        linear_combination -this
    rw [hn, hpn, exp_add_int_I]

end GeneralMultibrot.UnboundedPLYExterior

namespace GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYHarnack
open GeneralMultibrot.CanonicalDeckStrip (Eqv ToLeft add_int_mem exp_add_int_I mean_shift exists_shift vstrip_mono)

variable {K D D' : Set ℂ} {F φ Θ A B : ℂ → ℂ} {ρ c : ℝ} {d deg : ℕ}

/-! ## 14. Preimages in the exterior coordinate -/

namespace Circ
variable (C : Circ F K φ Θ A B ρ c d)
include C

lemma diffOn : DifferentiableOn ℂ B (vstrip ρ) := fun s hs => (C.diff s (vstrip_abs hs)).differentiableWithinAt

lemma injOn : InjOn B (vstrip ρ) := C.inj.mono fun _ hs => vstrip_abs hs

lemma re_pos {s : ℂ} (hs : s ∈ vstrip ρ) : 0 < (B s).re := lt_of_lt_of_le (mul_pos C.c_pos hs.1) (C.low s hs.1.le hs.2)

lemma per_int {s : ℂ} (hs : |s.re| < ρ) (n : ℤ) : B (s + n * (2 * π * I)) = B s + (d * n : ℤ) * (2 * π * I) := by
  have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ := fun n => by
    have : (s + n * (2 * π * I)).re = s.re := by simp
    rw [this]; exact hs
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := C.per _ (hs2 n)
    rw [ih] at this
    push_cast at this ⊢
    rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
  | pred n ih =>
    have := C.per _ (hs2 (-n - 1))
    push_cast at this ih ⊢
    rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
    linear_combination -this

/-- `F` in the coordinate `ζ` -/
lemma conj (X : Ext K φ Θ) (Y : Dyn deg F K D D') (hs : Wn K Θ ρ ⊆ D') {ζ : ℂ} (hζ : ζ ∈ vstrip ρ) : F (φ (exp ζ)) ∉ K ∧ F (φ (exp ζ)) = φ (exp (B ζ)) := by
  have h1 : F (φ (exp ζ)) ∉ K := fun h => X.φ_notMem _ (one_lt_exp_of hζ) (Y.K_back _ (hs ((X.mem_Wn hζ.1).2 hζ.2)) h)
  exact ⟨h1, by rw [C.exp_B ζ hζ, X.φ_Θ _ h1]⟩

/-- the image of a thin strip under `B` contains a thin strip -/
lemma cover (X : Ext K φ Θ) (Y : Dyn deg F K D D') (hs : Wn K Θ ρ ⊆ D') : ∃ m > 0, ∀ s ∈ vstrip m, ∃ ζ ∈ vstrip ρ, B ζ = s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast C.d_pos
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast C.d_pos.ne'
  have hdiv : ∀ s, (B s / d).re = (B s).re / d := fun s => by rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_ofReal_re]
  have H : Eqv (Ioi 0) ρ (fun s => B s / d) := by
    refine ⟨C.ρ_pos, isOpen_Ioi, ordConnected_Ioi, C.diffOn.continuousOn.div_const _, fun ζ hζ => ?_, fun ζ hζ N hN => ?_, fun ζ hζ => ?_⟩
    · rw [mem_Ioi, hdiv]; exact div_pos (C.re_pos hζ) hd0
    · have h1 := ((C.diffOn.div_const (d : ℂ)).analyticAt (isOpen_vstrip.mem_nhds hζ)).hasStrictDerivAt
      have h2 := TauCeti.deriv_ne_zero_of_injOn (C.diffOn.div_const (d : ℂ)) isOpen_vstrip (fun a ha b hb hab => C.injOn ha hb (by
        simp only at hab; field_simp at hab; exact hab)) hζ
      rw [← h1.map_nhds_eq h2]; exact image_mem_map hN
    · simp only [C.per ζ (vstrip_abs hζ)]; field_simp
  have hl : ToLeft (Ioi 0) ρ (fun s => B s / d) := fun x hx => by
    have hx : 0 < x := hx
    have hη : 0 < x * d := by positivity
    obtain ⟨δ, hδ, h⟩ := X.Wn_sub ((X.isOpen_Wn hη).preimage Y.F_diff.continuous) fun z hz => sub_Wn _ (Y.K_inv z hz)
    refine ⟨δ, hδ, fun ζ hζ h1 => ?_⟩
    have h2 : F (φ (exp ζ)) ∈ Wn K Θ (x * d) := h ((X.mem_Wn hζ.1).2 h1)
    rw [(C.conj X Y hs hζ).2, X.mem_Wn (C.re_pos hζ)] at h2
    rw [hdiv, div_lt_iff₀ hd0]; exact h2
  obtain ⟨x₁, hx₁, h⟩ := H.cover hl C.ρ_pos
  have hx₁ : 0 < x₁ := hx₁
  refine ⟨x₁ * d, by positivity, fun s hs => ?_⟩
  have hsd : (s / d).re = s.re / d := by rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_ofReal_re]
  obtain ⟨ζ, hζ, he⟩ := h (s / d) (by rw [hsd]; exact div_pos hs.1 hd0) (by rw [hsd, div_lt_iff₀ hd0]; exact hs.2)
  exact ⟨ζ, hζ, by field_simp at he; exact he⟩

end Circ

/-- preimages of points near `K` are near `K` -/
lemma Dyn.pre_sub (Y : Dyn deg F K D D') (X : Ext K φ Θ) {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) : ∃ r > 0, ∀ z ∈ D', F z ∈ Wn K Θ r → z ∈ O := by
  have h1 : IsCompact (closure D' \ O) := Y.cpt.diff hO
  have h2 := h1.image Y.F_diff.continuous
  obtain ⟨r, hr, h⟩ := X.Wn_sub h2.isClosed.isOpen_compl fun z hz hh => by
    obtain ⟨y, hy, rfl⟩ := hh
    exact hy.2 (hKO (Y.K_back y (Y.proper y hy.1 (Y.sub (subset_closure (Y.K_sub hz)))) hz))
  refine ⟨r, hr, fun z hz hF => ?_⟩
  by_contra hzO
  exact h hF ⟨z, ⟨subset_closure hz, hzO⟩, rfl⟩

/-- **The degree is two.** -/
lemma Circ.degree_eq (C : Circ F K φ Θ A B ρ c d) (X : Ext K φ Θ) (Y : Dyn deg F K D D') (hs : Wn K Θ ρ ⊆ D') : d = deg := by
  obtain ⟨m, hm, hcov⟩ := C.cover X Y hs
  obtain ⟨r, hr, hpre⟩ := Y.pre_sub X (X.isOpen_Wn C.ρ_pos) (sub_Wn ρ)
  obtain ⟨r', hr', hD⟩ := X.Wn_sub Y.D_open (Y.K_sub.trans (subset_closure.trans Y.sub))
  set t := min m (min r r') / 2 with ht
  have hm0 : 0 < min m (min r r') := lt_min hm (lt_min hr hr')
  have ht0 : 0 < t := by positivity
  have ht1 : t < m := by have := min_le_left m (min r r'); linarith
  have ht2 : t < r := by have := (min_le_right m (min r r')).trans (min_le_left _ _); linarith
  have ht3 : t < r' := by have := (min_le_right m (min r r')).trans (min_le_right _ _); linarith
  have htn : 1 < ‖exp (t : ℂ)‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 (by simpa using ht0)
  have hvD : φ (exp (t : ℂ)) ∈ D \ K := ⟨hD ((X.mem_Wn (by simpa using ht0)).2 (by simpa using ht3)), X.φ_notMem _ htn⟩
  have hk : ∀ k : ℕ, ∃ ζ ∈ vstrip ρ, B ζ = t + k * (2 * π * I) := fun k => hcov _ (by
    change (t + k * (2 * π * I) : ℂ).re ∈ Ioo 0 m
    simpa using ⟨ht0, ht1⟩)
  choose ζ hζ hBζ using hk
  have hexpt : ∀ k : ℕ, exp (t + k * (2 * π * I)) = exp (t : ℂ) := fun k => by simpa using exp_add_int_I (t : ℂ) k
  have hset : D' ∩ F ⁻¹' {φ (exp (t : ℂ))} = (fun k => φ (exp (ζ k))) '' (Finset.range d : Set ℕ) := by
    ext z; constructor
    · rintro ⟨hz, hFz⟩
      have hFz : F z = φ (exp (t : ℂ)) := hFz
      have hzK : z ∉ K := fun h => hvD.2 (hFz ▸ Y.K_inv z h)
      obtain ⟨ξ, h1, rfl, -⟩ := X.exists_log_coord hzK
      have hξ : ξ ∈ vstrip ρ := ⟨h1, (X.mem_Wn h1).1 (hpre _ hz (by rw [hFz]; exact (X.mem_Wn (by simpa using ht0)).2 (by simpa using ht2)))⟩
      have h2 : exp (B ξ) = exp (t : ℂ) := by rw [C.exp_B ξ hξ, hFz, X.Θ_φ _ htn]
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
      have hd0 : (0 : ℤ) < d := by exact_mod_cast C.d_pos
      refine ⟨(n % d).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos n hd0
        have := Int.emod_nonneg n hd0.ne'
        simp only [Finset.coe_range, mem_Iio]; omega
      · have h3 : ((n % d).toNat : ℤ) = n % d := Int.toNat_of_nonneg (Int.emod_nonneg n hd0.ne')
        have h4 : (((n % d).toNat : ℕ) : ℂ) = n - d * (n / d : ℤ) := by
          have h5 : ((n % d).toNat : ℤ) = n - d * (n / d) := by rw [h3, Int.emod_def]
          exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h5
        have h6 : ζ (n % d).toNat = ξ + (-(n / d) : ℤ) * (2 * π * I) := C.injOn (hζ _) (add_int_mem hξ _) (by
          rw [hBζ, C.per_int (vstrip_abs hξ), hn, h4]; push_cast; ring)
        simp only [h6, exp_add_int_I]
    · rintro ⟨k, -, rfl⟩
      refine ⟨hs ((X.mem_Wn (hζ k).1).2 (hζ k).2), ?_⟩
      change F (φ (exp (ζ k))) = _
      rw [(C.conj X Y hs (hζ k)).2, hBζ, hexpt]
  have h2 := Y.fiber _ hvD
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range] at h2
  · exact h2
  · intro j hj k hk h
    simp only [Finset.coe_range, mem_Iio] at hj hk
    have h3 := X.inj (one_lt_exp_of (hζ j)) (one_lt_exp_of (hζ k)) h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h4 := congrArg B hn
    rw [C.per_int (vstrip_abs (hζ k)), hBζ, hBζ] at h4
    have h5 : ((j : ℂ) - k - (d * n : ℤ)) * (2 * π * I) = 0 := by linear_combination h4
    have h6 := (mul_eq_zero.1 h5).resolve_right two_pi_I_ne_zero
    have h7 : (j : ℤ) - k = d * n := by exact_mod_cast sub_eq_zero.1 h6
    have h8 : n = 0 := by
      by_contra hn0
      have h9 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      have h10 : (d : ℤ) ≤ |(j : ℤ) - k| := by rw [h7, abs_mul, Nat.abs_cast]; nlinarith
      have h11 : |(j : ℤ) - k| < d := by rw [abs_lt]; constructor <;> omega
      omega
    rw [h8] at h7; omega

/-! ## 15. `Return` -/

/-- **`Return` for a renormalization.** -/
theorem return_of_circ {P : Polynomial ℂ} {E : Set ℂ} (Y : Dyn deg (fun z => P.eval z) K D D') (X : Ext K φ Θ) (C : Circ (fun z => P.eval z) K φ Θ A B ρ c d)
    (hs : Wn K Θ ρ ⊆ D') (hcrit : ∀ c, P.derivative.eval c = 0 → P.eval c ∈ K ∪ E) :
    ∃ V V', IsOpen V ∧ K ⊆ V ∧ Return deg P K E V V' Θ A B ρ := by
  have hd := C.degree_eq X Y hs
  obtain ⟨r, hr, hpre⟩ := Y.pre_sub X (X.isOpen_Wn C.ρ_pos) (sub_Wn ρ)
  obtain ⟨r', hr', hD⟩ := X.Wn_sub Y.D_open (Y.K_sub.trans (subset_closure.trans Y.sub))
  have hm0 : 0 < min r r' := lt_min hr hr'
  have hVo := X.isOpen_Wn hm0
  have hV1 : Wn K Θ (min r r') ⊆ Wn K Θ r := Wn_mono (min_le_left _ _)
  have hV2 : Wn K Θ (min r r') ⊆ D := (Wn_mono (min_le_right _ _)).trans hD
  refine ⟨_, D' ∩ (fun z => P.eval z) ⁻¹' Wn K Θ (min r r'), hVo, sub_Wn _, ?_⟩
  have hcoord : ∀ z ∈ (D' ∩ (fun z => P.eval z) ⁻¹' Wn K Θ (min r r')) \ K, ∃ ζ ∈ vstrip ρ, φ (exp ζ) = z ∧ exp ζ = Θ z := fun z hz => by
    obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hz.2
    refine ⟨ζ, ⟨h1, ?_⟩, h2, h3⟩
    have := hpre z hz.1.1 (hV1 hz.1.2)
    rwa [← h2, X.mem_Wn h1] at this
  exact {
    degree_pos := Y.deg_pos
    K_closed := Y.isCompact_K.isClosed
    K_inv := Y.K_inv
    crit := hcrit
    V'_open := Y.D'_open.inter (hVo.preimage Y.F_diff.continuous)
    proper := fun z hz h => ⟨Y.proper z (closure_mono inter_subset_left hz) (hV2 h), h⟩
    surj := fun v hv => by
      have h1 := Y.fiber v ⟨hV2 hv.1, hv.2⟩
      obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (h1 ▸ Y.deg_pos.ne')
      have hz2 : P.eval z = v := hz.2
      exact ⟨z, ⟨hz.1, by rw [mem_preimage, hz2]; exact hv.1⟩, hz2⟩
    Θ_diff := X.Θ_diff Y.isCompact_K.isClosed
    Θ_norm := X.Θ_norm
    Θ_collar := fun z hz => by
      obtain ⟨ζ, h1, -, h3⟩ := hcoord z hz
      rw [← h3]; exact exp_lt_of h1
    conj := fun z hz _ => by
      obtain ⟨ζ, h1, h2, h3⟩ := hcoord z hz
      rw [← h3, C.A_exp ζ (vstrip_abs h1), C.exp_B ζ h1, h2]
    A_diff := fun w hw => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
      have h1 : |(log w).re| < ρ := by rw [log_re, hw, Real.log_one, abs_zero]; exact C.ρ_pos
      have h2 : DifferentiableAt ℂ (fun v => exp (B (log w + log (v / w)))) w := by
        have h3 : DifferentiableAt ℂ (fun v => log w + log (v / w)) w :=
          ((differentiableAt_id.div_const w).clog (by simp [hw0])).const_add _
        have h4 : DifferentiableAt ℂ B (log w + log (w / w)) := by rw [div_self hw0, log_one, add_zero]; exact C.diff _ h1
        exact (h4.comp w h3).cexp
      refine h2.congr_of_eventuallyEq ?_
      have h5 : ContinuousAt (fun v => log w + log (v / w)) w :=
        continuousAt_const.add ((continuousAt_id.div_const w).clog (by simp [hw0]))
      have h6 : {s : ℂ | |s.re| < ρ} ∈ 𝓝 (log w + log (w / w)) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
        rw [mem_ofPred_eq, div_self hw0, log_one, add_zero]; exact h1)
      filter_upwards [h5.eventually h6, isOpen_ne.mem_nhds hw0] with v hv hv0
      have h7 : exp (log w + log (v / w)) = v := by rw [exp_add, exp_log hw0, exp_log (div_ne_zero hv0 hw0)]; field_simp
      rw [← C.A_exp _ hv, h7]
    B_cont := C.diffOn.continuousOn
    B_inj := C.injOn
    B_exp := fun ζ hζ => (C.A_exp ζ (vstrip_abs hζ)).symm
    B_period := fun ζ hζ => by
      have := C.per ζ (vstrip_abs hζ)
      rw [hd] at this
      push_cast at this ⊢
      rw [this]; ring
    B_proper := fun η hη => ⟨c * η, mul_pos C.c_pos hη, fun ζ hζ h => by
      have := (C.low ζ hζ.1.le hζ.2).trans h
      exact le_of_mul_le_mul_left this C.c_pos⟩ }

/-! ## 16. The circle map expands -/

namespace Circ
variable (C : Circ F K φ Θ A B ρ c d)
include C

lemma A_diffAt {w : ℂ} (hw : ‖w‖ = 1) : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ A v := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
  set l : ℂ → ℂ := fun v => log w + log (v / w) with hl
  have h1 : |(log w).re| < ρ := by rw [log_re, hw, Real.log_one, abs_zero]; exact C.ρ_pos
  have hS : IsOpen {s : ℂ | |s.re| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h5 : ContinuousAt l w := continuousAt_const.add ((continuousAt_id.div_const w).clog (by simp [hw0]))
  have h6 : {s : ℂ | |s.re| < ρ} ∈ 𝓝 (l w) := hS.mem_nhds (by
    rw [hl]; simp only [mem_ofPred_eq]; rw [div_self hw0, log_one, add_zero]; exact h1)
  have h8 : ∀ᶠ v in 𝓝 w, v / w ∈ slitPlane := (continuousAt_id.div_const w).eventually (isOpen_slitPlane.mem_nhds (by simp [hw0]))
  have hev : ∀ᶠ v in 𝓝 w, |(l v).re| < ρ ∧ v ≠ 0 ∧ v / w ∈ slitPlane := (h5.eventually h6).and ((isOpen_ne.eventually_mem hw0).and h8)
  have hAe : ∀ᶠ v in 𝓝 w, A v = exp (B (l v)) := by
    filter_upwards [hev] with v hv
    have h7 : exp (l v) = v := by rw [hl]; simp only; rw [exp_add, exp_log hw0, exp_log (div_ne_zero hv.2.1 hw0)]; field_simp
    rw [← C.A_exp _ hv.1, h7]
  filter_upwards [hAe.eventually_nhds, hev] with v hv hv2
  have h3 : DifferentiableAt ℂ l v := ((differentiableAt_id.div_const w).clog hv2.2.2).const_add _
  exact ((C.diff _ hv2.1).comp v h3).cexp.congr_of_eventuallyEq hv

lemma A_an {w : ℂ} (hw : ‖w‖ = 1) : AnalyticAt ℂ A w := analyticAt_iff_eventually_differentiableAt.2 (C.A_diffAt hw)

lemma A_circle {w : ℂ} (hw : ‖w‖ = 1) : ‖A w‖ = 1 := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
  have h0 : (log w).re = 0 := by rw [log_re, hw, Real.log_one]
  rw [← exp_log hw0, C.A_exp _ (by rw [h0, abs_zero]; exact C.ρ_pos), Complex.norm_exp, C.axis _ h0, Real.exp_zero]

lemma iter_circle (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : ‖A^[n] w‖ = 1 ∧ DifferentiableAt ℂ A^[n] w := by
  induction n generalizing w with
  | zero => exact ⟨hw, differentiableAt_id⟩
  | succ n ih =>
    have h1 := ih (C.A_circle hw)
    rw [Function.iterate_succ]
    exact ⟨h1.1, h1.2.comp w (C.A_diffAt hw).self_of_nhds⟩

/-- the points whose first `n` iterates under `B` are defined -/
def _root_.GeneralMultibrot.UnboundedPLYExterior.Ob (B : ℂ → ℂ) (ρ : ℝ) : ℕ → Set ℂ
  | 0 => univ
  | n + 1 => vstrip ρ ∩ B ⁻¹' Ob B ρ n

lemma Ob_open (n : ℕ) : IsOpen (Ob B ρ n) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih => exact C.diffOn.continuousOn.isOpen_inter_preimage isOpen_vstrip ih

lemma Ob_diff (n : ℕ) : DifferentiableOn ℂ B^[n] (Ob B ρ n) := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp (C.diffOn.mono inter_subset_left) fun s hs => hs.2

lemma Ob_inj (n : ℕ) : InjOn B^[n] (Ob B ρ n) := by
  induction n with
  | zero => exact fun a _ b _ h => h
  | succ n ih =>
    intro a ha b hb h
    rw [Function.iterate_succ, Function.comp, Function.comp] at h
    exact C.injOn ha.1 hb.1 (ih ha.2 hb.2 h)

lemma Ob_per (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) (k : ℤ) : s + k * (2 * π * I) ∈ Ob B ρ n ∧ B^[n] (s + k * (2 * π * I)) = B^[n] s + (d ^ n * k : ℤ) * (2 * π * I) := by
  induction n generalizing s k with
  | zero => exact ⟨mem_univ _, by simp⟩
  | succ n ih =>
    have h1 := C.per_int (vstrip_abs hs.1) k
    obtain ⟨h2, h3⟩ := ih hs.2 (d * k)
    refine ⟨⟨add_int_mem hs.1 k, by rw [mem_preimage, h1]; exact h2⟩, ?_⟩
    rw [Function.iterate_succ, Function.comp, Function.comp, h1, h3]
    push_cast; ring

lemma Ob_exp (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) : A^[n] (exp s) = exp (B^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Function.comp, Function.iterate_succ, Function.comp, C.A_exp s (vstrip_abs hs.1), ih hs.2]

lemma Ob_low (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) : c ^ n * s.re ≤ (B^[n] s).re := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Function.comp]
    refine le_trans ?_ (ih hs.2)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.low s hs.1.1.le hs.1.2) (pow_nonneg C.c_pos.le _)

set_option maxHeartbeats 800000 in
/-- **Expansion** [Jas26b, Section 3.3]: "`A` expands the hyperbolic metric". An iterate of the circle map has derivative larger than `1` on the circle. The inverse branches `Bⁿ ↦ B⁻ⁿ` are defined on a fixed
strip and their real part tends uniformly to `0`, because the points that stay near `K` for a long time are close to `K`. -/
theorem expands (X : Ext K φ Θ) (Y : Dyn deg F K D D') (hs : Wn K Θ ρ ⊆ D') : ∃ N : ℕ, ∀ w : ℂ, ‖w‖ = 1 → 1 < ‖deriv A^[N] w‖ := by
  obtain ⟨m, hm, hcov⟩ := C.cover X Y hs
  obtain ⟨k, -, hk⟩ := Y.stay_sub (X.isOpen_Wn hm) (sub_Wn m)
  obtain ⟨m', hm', hsub'⟩ := X.Wn_sub (Y.isOpen_stay k) (Y.K_sub_stay k)
  -- inverse branches
  have hinv : ∀ n : ℕ, ∀ η ∈ vstrip m', ∃ ζ ∈ Ob B ρ n, B^[n] ζ = η ∧ 0 < ζ.re ∧ φ (exp ζ) ∈ stay F D' (k + n) := by
    intro n η hη
    induction n with
    | zero => exact ⟨η, mem_univ _, rfl, hη.1, hsub' ((X.mem_Wn hη.1).2 hη.2)⟩
    | succ n ih =>
      obtain ⟨ξ, h1, h2, h3, h4⟩ := ih
      have h5 : ξ ∈ vstrip m := ⟨h3, (X.mem_Wn h3).1 (hk k le_rfl fun i hi => h4 i (by omega))⟩
      obtain ⟨ζ, hζ, h6⟩ := hcov ξ h5
      refine ⟨ζ, ⟨hζ, by rw [mem_preimage, h6]; exact h1⟩, by rw [Function.iterate_succ, Function.comp, h6, h2], hζ.1, ?_⟩
      rintro (_ | i) hi
      · exact hs ((X.mem_Wn hζ.1).2 hζ.2)
      · rw [Function.iterate_succ, Function.comp, (C.conj X Y hs hζ).2, h6]; exact h4 i (by omega)
  set x₀ := m' / 2 with hx₀
  have hx0 : 0 < x₀ := by positivity
  have e2 : 2 * x₀ = m' := by rw [hx₀]; ring
  obtain ⟨n₀, -, hn₀⟩ := Y.stay_sub (X.isOpen_Wn (η := x₀ / 2) (by positivity)) (sub_Wn _)
  choose! H h1 h2 h3 h4 using hinv n₀
  have hHs : ∀ η ∈ vstrip m', (H η).re < x₀ / 2 := fun η hη => (X.mem_Wn (h3 η hη)).1 (hn₀ (k + n₀) (by omega) (h4 η hη))
  have hdH : DifferentiableOn ℂ H (vstrip m') := fun η hη => by
    have a1 := ((C.Ob_diff n₀).analyticAt ((C.Ob_open n₀).mem_nhds (h1 η hη))).hasStrictDerivAt
    have a2 := TauCeti.deriv_ne_zero_of_injOn (C.Ob_diff n₀) (C.Ob_open n₀) (C.Ob_inj n₀) (h1 η hη)
    have a3 := a1.to_localInverse a2
    rw [h2 η hη] at a3
    refine (a3.hasDerivAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    have a4 := (a1.hasStrictFDerivAt_equiv a2).eventually_right_inverse
    have a5 : a1.localInverse B^[n₀] _ (H η) a2 η = H η := by
      have := (a1.hasStrictFDerivAt_equiv a2).localInverse_apply_image
      rw [h2 η hη] at this; exact this
    have a6 : ∀ᶠ y in 𝓝 η, a1.localInverse B^[n₀] _ (H η) a2 y ∈ Ob B ρ n₀ :=
      a3.hasDerivAt.continuousAt.eventually ((C.Ob_open n₀).mem_nhds (by rw [a5]; exact h1 η hη))
    rw [h2 η hη] at a4
    filter_upwards [a4, a6, isOpen_vstrip.mem_nhds hη] with y b1 b2 b3
    exact C.Ob_inj n₀ (h1 y b3) b2 (by rw [h2 y b3]; exact b1.symm)
  have hcn : 0 < c ^ n₀ := pow_pos C.c_pos _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast C.d_pos
  have hH : Half H x₀ (d ^ n₀ * (2 * π)) := by
    refine ⟨hx0, by positivity, ?_, fun s a b => h3 s ⟨a, e2 ▸ b⟩, fun η hη => ⟨c ^ n₀ * η, by positivity, fun s a b b' => ?_⟩, fun s a b => ?_⟩
    · rw [e2]; exact hdH
    · have hs : s ∈ vstrip m' := ⟨a, e2 ▸ b'⟩
      have := C.Ob_low n₀ (h1 s hs)
      rw [h2 s hs] at this
      exact le_of_mul_le_mul_left (this.trans b.le) hcn
    · have hs : s ∈ vstrip m' := ⟨a, e2 ▸ b⟩
      obtain ⟨p1, p2⟩ := C.Ob_per n₀ (h1 s hs) 1
      have hs' : s + ((d ^ n₀ : ℤ) : ℂ) * (2 * π * I) ∈ vstrip m' := by exact_mod_cast add_int_mem hs (d ^ n₀ : ℤ)
      have e : s + ((d ^ n₀ * (2 * π) : ℝ) : ℂ) * I = s + ((d ^ n₀ : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [e]
      have := C.Ob_inj n₀ (h1 _ hs') p1 (by rw [h2 _ hs', p2, h2 s hs]; push_cast; ring)
      rw [this]; push_cast; ring
  obtain ⟨G, hG, hGe⟩ := hH.exists_lift
  refine ⟨n₀, fun w hw => ?_⟩
  obtain ⟨y, hy⟩ := hG.surj_circle hw
  -- the derivative of `G` on the axis is at most `1/2`
  have hline : ∀ y : ℝ, 1 * (G (x₀ + y * I)).re ≤ 1 / 2 * x₀ := fun y => by
    have hr : (x₀ + y * I : ℂ).re = x₀ := by simp
    rw [hGe _ (by rw [hr]; exact hx0), one_mul]
    have := hHs (x₀ + y * I) (by change (x₀ + y * I : ℂ).re ∈ Ioo 0 m'; rw [hr]; constructor <;> linarith)
    linarith
  have hGd := hG.diffAt_axis y
  have hle : (deriv G (y * I)).re ≤ 1 / 2 := by
    have t1 : HasDerivAt (fun t : ℝ => (G (y * I + t)).re) (deriv G (y * I)).re 0 := by
      have t0 : HasDerivAt (fun t : ℝ => (y * I + (t : ℂ))) 1 0 := (ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add _
      have t2 : HasDerivAt G (deriv G (y * I)) (y * I + ((0 : ℝ) : ℂ)) := by simpa using hGd.hasDerivAt
      have t3 := HasDerivAt.comp (0 : ℝ) t2 t0
      rw [mul_one] at t3
      exact reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) t3
    have t4 := t1.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at t4
    refine le_of_tendsto t4 ?_
    filter_upwards [Ioo_mem_nhdsGT hx0] with t ht
    have hr : (y * I + (t : ℂ)).re = t := by simp
    have t5 := hG.compare hline (s := y * I + t) (by rw [hr]; exact ht.1.le) (by rw [hr]; exact ht.2.le)
    rw [hr, one_mul] at t5
    rw [slope_def_field, sub_zero, ofReal_zero, add_zero, hG.re_zero (y * I) (by simp), sub_zero, div_le_iff₀ ht.1]
    exact t5
  -- the relation `Aⁿ (e^{G}) = e^s`
  have hAd := (C.iter_circle n₀ hw).2
  have hD : DifferentiableAt ℂ (fun s => A^[n₀] (exp (G s)) - exp s) (y * I) := by
    refine DifferentiableAt.sub ?_ differentiable_exp.differentiableAt
    exact DifferentiableAt.comp (g := A^[n₀]) (y * I) (by rw [hy]; exact hAd) hGd.cexp
  have hzero := (deriv_eq_zero_of_right hD (by
    filter_upwards [Ioo_mem_nhdsGT hm'] with t ht
    have hr : (y * I + (t : ℂ)).re = t := by simp
    have hmem : (y * I + t : ℂ) ∈ vstrip m' := by change (y * I + (t : ℂ)).re ∈ Ioo 0 m'; rw [hr]; exact ht
    rw [hGe _ (by rw [hr]; exact ht.1), C.Ob_exp n₀ (h1 _ hmem), h2 _ hmem, sub_self])).2
  have hAd' : HasDerivAt A^[n₀] (deriv A^[n₀] w) (exp (G (y * I))) := by rw [hy]; exact hAd.hasDerivAt
  have h5 := (HasDerivAt.comp (y * I : ℂ) hAd' hGd.hasDerivAt.cexp).sub (Complex.hasDerivAt_exp (y * I))
  have h6 := h5.deriv
  have h7 : deriv A^[n₀] w * (exp (G (y * I)) * deriv G (y * I)) = exp (y * I) := by
    refine sub_eq_zero.1 (h6.symm.trans ?_)
    exact hzero
  have h8 := congrArg norm h7
  rw [norm_mul, norm_mul, hy, hw, one_mul, Complex.norm_exp_ofReal_mul_I, hG.norm_deriv_eq] at h8
  have h9 : 0 ≤ ‖deriv A^[n₀] w‖ := norm_nonneg _
  by_contra! hcon
  nlinarith

end Circ
end GeneralMultibrot.UnboundedPLYExterior
