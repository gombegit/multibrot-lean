/- A genuine Jordan-hole exterior chart with full inverse ordinary
circle approach at every physical boundary point. Used only for
the Jordan disk produced by MRMT, never to assume local connectivity
of the original dynamical filled sets. Adapted from our verified
CanonicalFullContinuumExterior construction and checked Carathéodory. -/
module
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.PrimitiveHullExterior
public import GeneralMultibrot.ActualJordanAnnularOuterLift

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALJordanExteriorBoundary
set_option maxHeartbeats 2800000

theorem actual_jordan_exterior_pair_boundary {K:Set ℂ}(hK:IsCompact K)
    (hconn:IsPreconnected K)(hfull:IsPreconnected Kᶜ)(hnt:K.Nontrivial)
    {p:ℂ}(hpI:p∈interior K)(hJ:TauCeti.IsJordanCurve (frontier K)):
    ∃φ θ,ExteriorPair K φ θ∧∀ x∈frontier K,∃v:ℂ,‖v‖=1∧Tendsto θ (𝓝[Kᶜ] x) (𝓝 v):=by
  classical
  have hp : p∈K:=interior_subset hpI
  let Ω := invertedExterior K p
  have hΩo : IsOpen Ω := invertedExterior_open hK p
  have hΩ0 : (0:ℂ) ∈ Ω := zero_mem_invertedExterior K p
  have hΩb:=invertedExterior_bounded hpI
  have hΩj:TauCeti.IsJordanCurve (frontier Ω):=by
    rw[show frontier Ω= (fun z:ℂ=>(z-p)⁻¹) '' frontier K from frontier_invertedExterior hK hpI]
    exact hJ.image (frontier_inversion_continuous hpI) (fun z hz w hw he=>by have e:(z-p)=(w-p):=inv_injective he;linear_combination e)
  have hΩconn:IsConnected Ω:=(inverted_simplyConnected hK hconn hfull hp).isPathConnected.isConnected
  obtain ⟨g,hgc,hgd,hgb,hg0,E,hE⟩:=TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
    hΩo hΩconn hΩb hΩj hΩ0
  let f:=invFunOn g (ball (0:ℂ) 1)
  have hfg : InvOn f g (ball 0 1) Ω := hgb.invOn_invFunOn
  have hfb : BijOn f Ω (ball 0 1):=hgb.symm hfg.symm
  have hfd : DifferentiableOn ℂ f Ω:=by
    have e:=DifferentiableOn.invFunOn hgd isOpen_ball hgb.injOn
    rw[hgb.image_eq] at e
    exact e
  have hf0:f 0=0:=(congrArg f hg0).symm.trans (hfg.1 (mem_ball_self one_pos))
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
    inv_ne_zero (hpz z hz) (hfb.injOn (hfmem z hz) hΩ0 (e.trans hf0.symm))
  let φ : ℂ → ℂ := fun w => p+(g w⁻¹)⁻¹
  let θ : ℂ → ℂ := fun z => (f ((z-p)⁻¹))⁻¹
  have φm : MapsTo φ exterior Kᶜ := by
    intro w hw
    exact (inverted_mem_iff (hgn _ (hnφ w hw).1 (hnφ w hw).2)).mp
      (hgb.mapsTo (hnφ w hw).1)
  have θm : MapsTo θ Kᶜ exterior := by
    intro z hz
    have h := mem_ball_zero_iff.mp (hfb.mapsTo (hfmem z hz))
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
    exact ((hfd.comp h1 hfmem).inv hfn)
  have hl : ∀ w ∈ exterior, θ (φ w)=w := fun w hw => by
    dsimp [θ,φ]
    rw [add_sub_cancel_left,inv_inv,hfg.1 (hnφ w hw).1,inv_inv]
  have hr : ∀ z ∈ Kᶜ, φ (θ z)=z := fun z hz => by
    dsimp [φ,θ]
    rw [inv_inv,hfg.2 (hfmem z hz),inv_inv,add_sub_cancel]
  have hgp := punctured_zero isOpen_ball (mem_ball_self one_pos) hgd.continuousOn hgb.injOn hg0
  have hfp := punctured_zero hΩo hΩ0 hfd.continuousOn hfb.injOn hf0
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
  refine ⟨φ,θ,⟨φd,θd,φm,θm,hl,hr,φfar,θfar,⟨_,inv_ne_zero hgn0,hlim⟩⟩,?_⟩
  intro x hx
  have hxp:x-p≠0:=sub_ne_zero.mpr fun he=>hx.2 (he.symm ▸ hpI)
  let w:ℂ:=(x-p)⁻¹
  have hw: w∈frontier Ω:=by
    rw[show frontier Ω=(fun z:ℂ=>(z-p)⁻¹) '' frontier K from frontier_invertedExterior hK hpI]
    exact mem_image_of_mem _ hx
  let u:closedBall (0:ℂ) 1:=E.symm ⟨w,hw.1⟩
  have huE:(E u:ℂ)=w:=congrArg Subtype.val (E.apply_symm_apply ⟨w,hw.1⟩)
  have huN:‖(u:ℂ)‖=1:=by
    have huLe:=mem_closedBall_zero_iff.mp u.2
    apply le_antisymm huLe
    by_contra! hlt
    have huBall:(u:ℂ)∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr hlt
    have he:g u=w:=(hE u).symm.trans huE
    exact hw.2 (by rw[hΩo.interior_eq,←he];exact hgb.mapsTo huBall)
  let F:ℂ→ℂ:=fun v=>if hv:v∈closure Ω then (E.symm ⟨v,hv⟩:ℂ) else 0
  have hFc:ContinuousOn F (closure Ω):=by
    rw[continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp E.symm.continuous).congr ?_
    intro v
    simp[F,v.2]
  have hFf:EqOn F f Ω:=by
    intro z hz
    have hFz:F z=(E.symm ⟨z,subset_closure hz⟩:ℂ):=by simp[F,subset_closure hz]
    rw[hFz]
    obtain ⟨v,hv,hgv⟩:=hgb.surjOn hz
    have he:(E ⟨v,ball_subset_closedBall hv⟩:ℂ)=z:=(hE _).trans hgv
    have he':E.symm ⟨z,subset_closure hz⟩=⟨v,ball_subset_closedBall hv⟩:=by
      apply E.injective
      rw[E.apply_symm_apply];exact Subtype.ext he.symm
    rw[he',←hgv,hfg.1 hv]
  have hFw:F w=u:=by simp[F,u,hw.1]
  have hInv:Tendsto (fun z:ℂ=>(z-p)⁻¹) (𝓝[Kᶜ] x) (𝓝[closure Ω] w):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).continuousAt.inv₀ hxp).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure (hfmem z hz)
  have hT:Tendsto (fun z:ℂ=>F ((z-p)⁻¹)) (𝓝[Kᶜ] x) (𝓝 (u:ℂ)):=by
    rw[←hFw]
    exact (hFc w hw.1).tendsto.comp hInv
  refine ⟨(u:ℂ)⁻¹,by rw[norm_inv,huN,inv_one],?_⟩
  have hu0:(u:ℂ)≠0:=norm_ne_zero_iff.mp (huN.trans_ne one_ne_zero)
  apply (hT.inv₀ hu0).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (F ((z-p)⁻¹))⁻¹=θ z
  rw[hFf (hfmem z hz)]


end GeneralMultibrot.ActualALJordanExteriorBoundary
