/-
Private general-degree Multibrot AL8.1. The genuine untrimmed
canonical quadrilateral may project noninjectively, but every
actual embedded trim sheet has one complete analytic lift of
the full quadrilateral. A true projected smooth marked path whose
bottom coordinate is central necessarily lies in one of these
complete lifts, and spends at least unit physical metric length
in that SAME sheet, even after arbitrary exits/reentries.
-/
module
public import GeneralMultibrot.ActualFullLiftTrimMetric
public import GeneralMultibrot.ActualUntrimmedRectangleLift
public import GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualUntrimmedRectangleLift GeneralMultibrot.ActualFullLiftTrimMetric
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.ActualMarkedFullSheetGain
set_option maxHeartbeats 2200000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_complete_sheet_family_unit_gain
    {ι:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a)(hw:5<M.R.W)
    {F:ℂ→ℂ}(hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    {m:ℕ}(Q:Fin m→ℂ→ℂ)
    (hQ:let Z:=Ioo (1:ℝ) (M.R.W-1) ×ℂ Ioo 0 1
      ∀j,DifferentiableOn ℂ (Q j) Z∧MapsTo (Q j) Z X∧InjOn (Q j) Z∧
        ∀z∈Z,F (Q j z)=P a.e (M.R.Φ z))
    (hFull:let Z:=Ioo (1:ℝ) (M.R.W-1) ×ℂ Ioo 0 1
      (⋃j,Q j '' Z)=X∩F⁻¹'((P a.e∘M.R.Φ) '' Z)):
    ∃(L:Fin m→ℂ→ℂ)(ρ:Fin m→ℂ→ℝ≥0∞),
      (∀j,DifferentiableOn ℂ (L j) (Bx M.R.W)∧MapsTo (L j) (Bx M.R.W) X∧
        (∀z∈Bx M.R.W,F (L j z)=P a.e (M.R.Φ z))∧
        EqOn (L j) (Q j) (Ioo (1:ℝ) (M.R.W-1) ×ℂ Ioo 0 1)∧
        Measurable (ρ j)∧(∫⁻z,(ρ j z)^2)=ENNReal.ofReal (M.R.W-2)∧
        ∀z∉Q j '' (Ioo (1:ℝ) (M.R.W-1) ×ℂ Ioo 0 1),ρ j z=0)∧
      ∀{u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
        (um:MapsTo u Ipar (Bx M.R.W))(gm:MapsTo g Ipar X)
        (hRel:∀t∈Ipar,F (g t)=P a.e (M.R.Φ (u t)))
        {x y:ℝ}(hx:x∈Icc 2 (M.R.W-2))
        (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
        (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+I))),
      ∃j:Fin m,(∀t∈Ipar,g t=L j (u t))∧1≤length (smoothCurve g gd.continuousOn) (ρ j):=by
  classical
  let A:=Bx M.R.W
  let Z:=Ioo (1:ℝ) (M.R.W-1) ×ℂ Ioo 0 1
  let k:=P a.e∘M.R.Φ
  have hZA:Z⊆A:=fun z hz=>⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have hAc:Convex ℝ A:=((convex_Ioo 0 M.R.W).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  have hZc:Convex ℝ Z:=((convex_Ioo 1 (M.R.W-1)).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  have kd:DifferentiableOn ℂ k A:=(H.af a.e).diff.comp M.R.q.d M.R.q.m
  have km:MapsTo k A Y:=(H.af a.e).maps.comp M.R.q.m
  let z₀:ℂ:=(M.R.W/2:ℝ)+(1/2:ℝ)*I
  have hz₀:z₀∈Z:=by
    change z₀.re∈Ioo 1 (M.R.W-1)∧z₀.im∈Ioo 0 1
    constructor
    · simp only [z₀,Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      constructor <;> linarith
    · norm_num [z₀]
  -- Choose the genuine full analytic lift using an actual trim-sheet
  -- anchor, then verify equality on the entire true trim by cover uniqueness.
  have hEach(j:Fin m):∃L:ℂ→ℂ,DifferentiableOn ℂ L A∧MapsTo L A X∧
      (∀z∈A,F (L z)=k z)∧EqOn L (Q j) Z:=by
    obtain ⟨L,Ld,Lm,Le,L0⟩:=actual_full_analytic_cover_lift (isOpen_Bx _) hAc hX Fd Fn Fm Fc kd km
      (hZA hz₀) ((hQ j).2.1 hz₀) ((hQ j).2.2.2 z₀ hz₀)
    exact ⟨L,Ld,Lm,Le,actual_cover_lifts_eq_on_preconnected hZc.isPreconnected Fm Fc
      (Ld.continuousOn.mono hZA) (hQ j).1.continuousOn (Lm.mono_left hZA) (hQ j).2.1
      (fun z hz=>Le z (hZA hz)) (hQ j).2.2.2 hz₀ L0⟩
  choose L Ld Lm Le LZ using hEach
  have hLi(j:Fin m):InjOn (L j) Z:=by
    intro z hz w hw he
    exact (hQ j).2.2.1 hz hw (by rw [←LZ j hz,←LZ j hw,he])
  have hMet(j:Fin m):∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)=ENNReal.ofReal (M.R.W-2)∧
      (∀z∉L j '' Z,ρ z=0)∧
      ∀ {u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
      (um:MapsTo u Ipar A)(hRel:∀t∈Ipar,g t=L j (u t))
      (hbot:∀t>0,∃y∈Ipar,(u y).im<t)(htop:∀t<1,∃y∈Ipar,t<(u y).im)
      (hLend:∀t<2,∃y∈Ipar,t<(u y).re)(hRend:∀t>M.R.W-2,∃y∈Ipar,(u y).re<t),
      1≤length (smoothCurve g gd.continuousOn) ρ:=actual_full_lift_central_unit hw (Ld j) (hLi j)
  choose ρ hρ hArea hSupp hLen using hMet
  refine ⟨L,ρ,fun j=>⟨Ld j,Lm j,Le j,LZ j,hρ j,hArea j,?_⟩,?_⟩
  · intro z hz
    exact hSupp j z (fun he=>hz (by rwa [(LZ j).image_eq] at he))
  · intro u g ud gd um gm hRel x y hx h0 h1
    have hnear:∀ᶠt in 𝓝[>] (0:ℝ),u t∈Z:=by
      have hR:Tendsto (fun t=>(u t).re) (𝓝[>] (0:ℝ)) (𝓝 x):=by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp h0
      filter_upwards [Ioo_mem_nhdsGT one_pos,hR.eventually (isOpen_Ioo.mem_nhds (show x∈Ioo 1 (M.R.W-1) from ⟨by linarith [hx.1],by linarith [hx.2]⟩))] with t ht hR
      exact ⟨hR,(um ht).2⟩
    have hIpar:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ipar:=Ioo_mem_nhdsGT one_pos
    obtain ⟨t₀,ht₀,huz⟩:=(hIpar.and hnear).exists
    have hgF:g t₀∈X∩F⁻¹'(k '' Z):=⟨gm ht₀,⟨u t₀,huz,(hRel t₀ ht₀).symm⟩⟩
    obtain ⟨j,z,hz,he⟩:=mem_iUnion.mp (hFull.symm ▸ hgF)
    have hkI:InjOn k Z:=by
      intro z hz w hw he
      exact meet_self H M.R (hZA hz) (hZA hw) hz.1 hw.1 he
    have hzEq:z=u t₀:=hkI hz huz (((hQ j).2.2.2 z hz).symm.trans ((congrArg F he).trans (hRel t₀ ht₀)))
    have hBase:g t₀=L j (u t₀):=by rw [LZ j huz,←hzEq];exact he.symm
    have hPath:∀t∈Ipar,g t=L j (u t):=by
      letI:PreconnectedSpace Ipar:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      let l:Ipar→X:=gm.restrict
      let r:Ipar→X:=((Lm j).comp um).restrict
      have hl:Continuous l:=(continuousOn_iff_continuous_domRestrict.mp gd.continuousOn).subtype_mk _
      have hr:Continuous r:=(continuousOn_iff_continuous_domRestrict.mp ((Ld j).continuousOn.comp ud.continuousOn um)).subtype_mk _
      have hComp:Fm.restrict∘l=Fm.restrict∘r:=funext fun t=>Subtype.ext ((hRel t t.2).trans (Le j (u t) (um t.2)).symm)
      have hEq:=Fc.eq_of_comp_eq hl hr hComp ⟨t₀,ht₀⟩ (Subtype.ext hBase)
      intro t ht
      exact congrArg (fun z:X=>z.1) (congrFun hEq ⟨t,ht⟩)
    have hbot:∀t>0,∃z∈Ipar,(u z).im<t:=(ev_lo (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp h0)).1
    have htop:∀t<1,∃z∈Ipar,t<(u z).im:=(ev_hi (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp h1)).2
    have hR0:Tendsto (fun t=>(u t).re) (𝓝[>] (0:ℝ)) (𝓝 x):=by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp h0
    have hLend:∀t<2,∃z∈Ipar,t<(u z).re:=fun t ht=>(ev_lo hR0).2 t (ht.trans_le hx.1)
    have hRend:∀t>M.R.W-2,∃z∈Ipar,(u z).re<t:=fun t ht=>(ev_lo hR0).1 t (hx.2.trans_lt ht)
    exact ⟨j,hPath,hLen j ud gd um hPath hbot htop hLend hRend⟩

end GeneralMultibrot.ActualMarkedFullSheetGain
