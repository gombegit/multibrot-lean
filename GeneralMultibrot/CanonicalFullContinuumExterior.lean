/-
Private general-degree Multibrot.
Ordinary inverse exterior conformal chart for every compact nontrivial
full continuum, including empty-interior non-LC continua. The normalized
Riemann map is taken on the proved simply-connected inverted domain;
no boundary values/extension of Riemann mapping theorem are assumed.
-/
module
public import GeneralMultibrot.CanonicalFullContinuumInversion
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.ExteriorWinding
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ExteriorWinding (exterior)

structure ExteriorPair (K : Set ℂ) (φ θ : ℂ → ℂ) : Prop where
  phi_diff : DifferentiableOn ℂ φ exterior
  theta_diff : DifferentiableOn ℂ θ Kᶜ
  phi_maps : MapsTo φ exterior Kᶜ
  theta_maps : MapsTo θ Kᶜ exterior
  left : ∀ w ∈ exterior, θ (φ w)=w
  right : ∀ z ∈ Kᶜ, φ (θ z)=z
  phi_far : Tendsto φ (cobounded ℂ) (cobounded ℂ)
  theta_far : Tendsto θ (cobounded ℂ) (cobounded ℂ)
  phi_norm : ∃ lam : ℂ, lam ≠ 0 ∧ Tendsto (fun z => φ z/z) (cobounded ℂ) (𝓝 lam)

/-- Near an interior zero of a holomorphic injection, convergence to
zero in the punctured neighborhood follows from its actual injectivity. -/
lemma punctured_zero {U : Set ℂ} (hU : IsOpen U) (h0 : (0:ℂ)∈U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) (hi : InjOn f U) (hF : f 0=0) :
    Tendsto f (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (f 0)) :=
      (hf.continuousAt (hU.mem_nhds h0)).mono_left nhdsWithin_le_nhds
    rwa [hF] at ht
  · filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℂ))) (hU.mem_nhds h0)] with w hw hwU
    intro h
    have e : w=0 := hi hwU h0 (h.trans hF.symm)
    exact hw (by simpa [e])

/-- A true normalized exterior pair, no local connectivity of K. -/
theorem exterior_pair_exists {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected K) (hfull : IsPreconnected Kᶜ)
    (hnt : K.Nontrivial) : ∃ φ θ, ExteriorPair K φ θ := by
  obtain ⟨p,hp⟩ := hnt.nonempty
  let Ω := invertedExterior K p
  have hΩo : IsOpen Ω := invertedExterior_open hK p
  have hΩ0 : (0:ℂ) ∈ Ω := zero_mem_invertedExterior K p
  obtain ⟨f,hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hΩo
    (inverted_simplyConnected hK hconn hfull hp) (inverted_proper hnt hp) hΩ0
  let g := invFunOn f Ω
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have e := DifferentiableOn.invFunOn hf.differentiableOn hΩo hf.injOn
    rw [hf.image_eq] at e
    exact e
  have hgb : BijOn g (ball 0 1) Ω := hf.bijOn.symm hf.bijOn.invOn_invFunOn.symm
  have hfg : InvOn f g (ball 0 1) Ω := hf.bijOn.invOn_invFunOn.symm
  have hg0 : g 0=0 := hf.injOn (hgb.mapsTo (mem_ball_self one_pos)) hΩ0
    (by rw [hf.map_base]; exact hf.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  have hnφ : ∀ w ∈ exterior, w⁻¹ ∈ ball (0:ℂ) 1 ∧ w⁻¹ ≠ 0 := fun w hw =>
    ⟨by rw [mem_ball_zero_iff,norm_inv]; exact inv_lt_one_of_one_lt₀ hw,
    inv_ne_zero (norm_pos_iff.mp (one_pos.trans hw))⟩
  have hgn (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) (hn : w ≠ 0) : g w ≠ 0 :=
    fun e => hn (hgb.injOn hw (mem_ball_self one_pos) (e.trans hg0.symm))
  have hpz (z : ℂ) (hz : z∈Kᶜ) : z-p ≠ 0 :=
    sub_ne_zero.mpr fun e => hz (e.symm ▸ hp)
  have hfmem (z : ℂ) (hz : z∈Kᶜ) : (z-p)⁻¹ ∈ Ω :=
    inversion_mem_inverted hp hz
  have hfn (z : ℂ) (hz : z∈Kᶜ) : f ((z-p)⁻¹) ≠ 0 := fun e =>
    inv_ne_zero (hpz z hz) (hf.injOn (hfmem z hz) hΩ0 (e.trans hf.map_base.symm))
  let φ : ℂ → ℂ := fun w => p+(g w⁻¹)⁻¹
  let θ : ℂ → ℂ := fun z => (f ((z-p)⁻¹))⁻¹
  have φm : MapsTo φ exterior Kᶜ := by
    intro w hw
    exact (inverted_mem_iff (hgn _ (hnφ w hw).1 (hnφ w hw).2)).mp
      (hgb.mapsTo (hnφ w hw).1)
  have θm : MapsTo θ Kᶜ exterior := by
    intro z hz
    have h := mem_ball_zero_iff.mp (hf.mapsTo (hfmem z hz))
    change 1 < ‖(f ((z-p)⁻¹))⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (hfn z hz))).mpr h
  have φd : DifferentiableOn ℂ φ exterior := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ => w⁻¹) exterior :=
      differentiableOn_id.inv fun w hw => norm_pos_iff.mp (one_pos.trans hw)
    exact (((hgd.comp h1 (fun w hw => (hnφ w hw).1)).inv fun w hw =>
      hgn _ (hnφ w hw).1 (hnφ w hw).2).const_add p)
  have θd : DifferentiableOn ℂ θ Kᶜ := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => (z-p)⁻¹) Kᶜ := (differentiableOn_id.sub_const p).inv hpz
    exact ((hf.differentiableOn.comp h1 hfmem).inv hfn)
  have hl : ∀ w ∈ exterior, θ (φ w)=w := fun w hw => by
    dsimp [θ,φ]
    rw [add_sub_cancel_left,inv_inv,hfg.1 (hnφ w hw).1,inv_inv]
  have hr : ∀ z ∈ Kᶜ, φ (θ z)=z := fun z hz => by
    dsimp [φ,θ]
    rw [inv_inv,hfg.2 (hfmem z hz),inv_inv,add_sub_cancel]
  have hgp := punctured_zero isOpen_ball (mem_ball_self one_pos) hgd.continuousOn hgb.injOn hg0
  have hfp := punctured_zero hΩo hΩ0 hf.differentiableOn.continuousOn hf.injOn hf.map_base
  have φfar : Tendsto φ (cobounded ℂ) (cobounded ℂ) := by
    have ht := (tendsto_add_const_cobounded p).comp
      (tendsto_inv₀_nhdsNE_zero.comp (hgp.comp tendsto_inv₀_cobounded'))
    exact ht.congr (fun w => by simp [φ,Function.comp_apply,add_comm])
  have θfar : Tendsto θ (cobounded ℂ) (cobounded ℂ) := by
    exact tendsto_inv₀_nhdsNE_zero.comp (hfp.comp
      (tendsto_inv₀_cobounded'.comp (tendsto_sub_const_cobounded p)))
  have hgDer := (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hgn0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hgd isOpen_ball hgb.injOn (mem_ball_self one_pos)
  have hslope : Tendsto (fun u : ℂ=>g u/u) (𝓝[≠]0) (𝓝 (deriv g 0)) := by
    have h := hgDer.tendsto_slope
    change Tendsto (fun u : ℂ => slope g 0 u) (𝓝[≠]0) (𝓝 (deriv g 0)) at h
    simpa only [slope_def_field,hg0,sub_zero] using h
  have hnorm : Tendsto (fun w : ℂ => (g w⁻¹/w⁻¹)⁻¹)
      (cobounded ℂ) (𝓝 (deriv g 0)⁻¹) :=
    (hslope.comp tendsto_inv₀_cobounded').inv₀ hgn0
  have hsmall : Tendsto (fun w : ℂ => p/w) (cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x:=p)).mul (tendsto_inv₀_cobounded (α:=ℂ))
  have hlim : Tendsto (fun w => φ w/w) (cobounded ℂ) (𝓝 (deriv g 0)⁻¹) := by
    have ht := hsmall.add hnorm
    rw [zero_add] at ht
    refine ht.congr fun w => ?_
    dsimp [φ]
    rw [add_div,inv_div,div_eq_mul_inv,div_eq_mul_inv]
    ring
  exact ⟨φ,θ,φd,θd,φm,θm,hl,hr,φfar,θfar,⟨_,inv_ne_zero hgn0,hlim⟩⟩

end GeneralMultibrot.CanonicalFullContinuum
