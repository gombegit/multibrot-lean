/- Actual S3/S4 star registration on a PRESCRIBED physical trim
atlas. Match an existing analytic sheet enumeration to the
actual proper reference by physical covering uniqueness, and
keep the original metric ρ and original full lift L. No independent
metric family is selected for the tested literal gap. Source only. -/
module
public import GeneralMultibrot.ActualDLH4LiteralMixedStarRegistry
public import GeneralMultibrot.ActualALMixedProperRectangleSlide
public import GeneralMultibrot.ActualMarkedFullSheetGain
public import GeneralMultibrot.ActualUntrimmedRectangleLift
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory unitInterval
open scoped ENNReal Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualProperMarkedCoverHomotopy
open GeneralMultibrot.ActualALMixedProperRectangleSlide GeneralMultibrot.ActualDLH4LiteralMixedStarRegistry
open GeneralMultibrot.ActualALFullRectangleProperSlide
open GeneralMultibrot.ActualMarkedFullSheetGain GeneralMultibrot.ActualUntrimmedRectangleLift
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLH4LiteralPrescribedMetricRegistry
set_option maxHeartbeats 3600000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_prescribed_metric_star_registry_literal
    {ι:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (hAvoidEnds:∀B:Set ℂ,IsCompact B→B⊆Y→Bᶜ∈N a.e∧Bᶜ∈N a.f)(hw:5<M.M.R.W)
    {F:ℂ→ℂ}(hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    {m:ℕ}(hCard:∀w∈Y,{z:ℂ|z∈X∧F z=w}.Finite∧{z:ℂ|z∈X∧F z=w}.ncard=m)
    {B:Set ℂ}{q₁:ℂ→ℂ}(hBo:IsOpen B)(hBc:Convex ℝ B)
    (q₁d:DifferentiableOn ℂ q₁ B)(q₁m:MapsTo q₁ B Y)(q₁i:InjOn q₁ B)
    {z₁:ℂ}(hz₁:z₁∈B)
    (ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (v:J→B)(vc:Continuous v)(hRef:∀t:J,q₁ (v t)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩))
    (Q L:Fin m→ℂ→ℂ)(ρ:Fin m→ℂ→ℝ≥0∞)
    (hQ:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      ∀j,DifferentiableOn ℂ (Q j) Z∧MapsTo (Q j) Z X∧InjOn (Q j) Z∧∀w∈Z,F (Q j w)=P a.e (M.M.R.Φ w))
    (hDis:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      ∀i j,i≠j→Disjoint (Q i '' Z) (Q j '' Z))
    (hFull:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      (⋃j,Q j '' Z)=X∩F⁻¹'((P a.e∘M.M.R.Φ) '' Z))
    (hL:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      ∀j,DifferentiableOn ℂ (L j) (Bx M.M.R.W)∧MapsTo (L j) (Bx M.M.R.W) X∧
      (∀w∈Bx M.M.R.W,F (L j w)=P a.e (M.M.R.Φ w))∧EqOn (L j) (Q j) Z)
    (hGain:∀{u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
        (um:MapsTo u Ipar (Bx M.M.R.W))(gm:MapsTo g Ipar X)
        (hRel:∀t∈Ipar,F (g t)=P a.e (M.M.R.Φ (u t)))
        {x y:ℝ}(hx:x∈Icc 2 (M.M.R.W-2))
        (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
        (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))),
        ∃j:Fin m,(∀t∈Ipar,g t=L j (u t))∧1≤length (smoothCurve g gd.continuousOn) (ρ j)):
    let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
    let k:=P a.e∘M.M.R.Φ
    ∃ uζ:C(I,ℂ),(∀t∈Ioo (0:I) 1,uζ t∈Bx M.M.R.W)∧
      (∀t∈Ioo (0:I) 1,M.M.R.Φ (uζ t)=ζ.path t)∧
    ∃W:Fin m→Set ℂ,∃z:Fin m→ℂ,∃βstar:Fin m→J→X,
      (∀j,z j∈W j∧F (z j)=q₁ z₁∧W j=connectedComponentIn (X∩F⁻¹'(q₁ '' B)) (z j)∧
        ∀w∈W j,F w=q₁ z₁→w=z j)∧
      (∀w∈X∩F⁻¹'(q₁ '' B),∃!j:Fin m,w∈W j)∧
      (∀j,Continuous (βstar j)∧(∀t:J,(βstar j t:ℂ)∈W j)∧
        (∀t:J,F (βstar j t)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
        ∃D:I×J→X,IsProperMap D∧
          (∀s:I,∀t:J,F (D (s,t))=k ((1-(s:ℝ)) • ((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I)+(s:ℝ) • uζ ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
          (∀t:J,(D (0,t):ℂ)=Q j ((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I))∧
          ∀t:J,D (1,t)=βstar j t)∧
      (∀{u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
        (um:MapsTo u Ipar (Bx M.M.R.W))(gm:MapsTo g Ipar X)
        (hRel:∀t∈Ipar,F (g t)=k (u t))
        {x y:ℝ}(hx:x∈Icc 2 (M.M.R.W-2))(hy:y∈Ioo 0 M.M.R.W)
        (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
        (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))),
        ∃j:Fin m,(∀t∈Ipar,g t=L j (u t))∧1≤length (smoothCurve g gd.continuousOn) (ρ j)∧
        ∃D:I×J→X,IsProperMap D∧(∀t:J,(D (0,t):ℂ)=g t)∧
          ∀t:J,(D (1,t):ℂ)=Q j ((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I)):=by
  classical
  let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
  let k:=P a.e∘M.M.R.Φ
  obtain ⟨uζ,huζ,hζ,Q',W,z,β,hβ,hQ',hDis',hFull',hW,hWfull,hRefj⟩:=actual_AL_mixed_star_sheet_registry_literal
    M hAvoidEnds (by linarith) hX Fd Fn Fm Fc hCard hBo hBc q₁d q₁m q₁i hz₁ ζ v vc hRef
  have hZA:Z⊆Bx M.M.R.W:=fun w hw'=>⟨⟨by linarith[hw'.1.1],by linarith[hw'.1.2]⟩,hw'.2⟩
  have hZc:Convex ℝ Z:=((convex_Ioo 1 (M.M.R.W-1)).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  let z₀:ℂ:=(M.M.R.W/2:ℝ)+(1/2:ℝ)*Complex.I
  have hz₀:z₀∈Z:=by
    change z₀.re∈Ioo 1 (M.M.R.W-1)∧z₀.im∈Ioo 0 1
    constructor
    · simp only[z₀,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      constructor <;> linarith
    · norm_num[z₀]
  have hk:InjOn k Z:=fun w hw' u hu he=>meet_self H M.M.R (hZA hw') (hZA hu) hw'.1 hu.1 he
  have hMatch(j:Fin m):∃i:Fin m,EqOn (Q j) (Q' i) Z:=
    actual_full_lift_selected_trim_sheet (A:=Z) Subset.rfl hZc.isPreconnected ⟨z₀,hz₀⟩ Fm Fc
      (hQ j).1.continuousOn (hQ j).2.1 (hQ j).2.2.2 hk Q'
      (fun i=>⟨(hQ' i).1.continuousOn,(hQ' i).2.1,(hQ' i).2.2.2⟩) hFull'
  choose f hf using hMatch
  have hfi:Injective f:=by
    intro i j he
    by_contra hn
    have hh:Q i z₀=Q j z₀:=by rw[hf i hz₀,hf j hz₀,he]
    exact disjoint_left.1 (hDis i j hn) (mem_image_of_mem _ hz₀) ⟨z₀,hz₀,hh.symm⟩
  have hfs:Surjective f:=Finite.surjective_of_injective hfi
  choose βstar hβc hβW hβProj D₂ hD₂ hD₂Rel hD₂0 hD₂1 using hRefj
  have hMid (t:J):((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I)∈Z:=by
    have hHalf:M.M.R.W/2∈Ioo 1 (M.M.R.W-1):=⟨by linarith,by linarith⟩
    let z:ℂ:=(M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I
    change z.re∈Ioo 1 (M.M.R.W-1)∧z.im∈Ioo (0:ℝ) 1
    simp only [z,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
      zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one]
    exact ⟨hHalf,t.2⟩
  refine ⟨uζ,huζ,hζ,W∘f,z∘f,βstar∘f,fun j=>hW (f j),?_,?_,?_⟩
  · intro w hw'
    obtain ⟨i,hi,hu⟩:=hWfull w hw'
    obtain ⟨j,hj⟩:=hfs i
    refine ⟨j,by simpa[Function.comp_def,hj] using hi,?_⟩
    intro k hk'
    exact hfi ((hu (f k) hk').trans hj.symm)
  · intro j
    refine ⟨hβc _,hβW _,hβProj _,D₂ (f j),hD₂ _,hD₂Rel _,?_,hD₂1 _⟩
    intro t
    rw[hD₂0]
    symm
    exact hf j (hMid t)
  intro u g ud gd um gm hRel x y hx hy h0 h1
  obtain ⟨j,hPath,hLen⟩:=hGain ud gd um gm hRel hx h0 h1
  refine ⟨j,hPath,hLen,?_⟩
  obtain ⟨U,hU0,hU1,hU⟩:=actual_complete_strip_path (h:=1) (e:=0) (f:=1) ud.continuousOn
    (fun t ht=>(um ht).2) h0 h1 (by simp) (by simp)
  let c₀:C(I,ℂ):=⟨fun t=>(M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I,by fun_prop⟩
  have hHalf:M.M.R.W/2∈Ioo 1 (M.M.R.W-1):=⟨by linarith,by linarith⟩
  have hZ(t:J):c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩∈Z:=hMid t
  have hZA:Z⊆Bx M.M.R.W:=fun w hw=>⟨⟨by linarith[hw.1.1],by linarith[hw.1.2]⟩,hw.2⟩
  have hUa:∀t∈Ioo (0:I) 1,U.path t∈Bx M.M.R.W:=fun t ht=>(hU t ht).symm ▸ um ht
  have hC₀:∀t∈Ioo (0:I) 1,c₀ t∈Bx M.M.R.W:=fun t ht=>hZA (hZ ⟨t.1,ht⟩)
  have hx':x∈Ioo 0 M.M.R.W:=⟨by linarith[hx.1],by linarith[hx.2]⟩
  have hHalf':M.M.R.W/2∈Ioo 0 M.M.R.W:=⟨by linarith[hHalf.1],by linarith[hHalf.2]⟩
  obtain ⟨D,hD,hDrel⟩:=actual_AL_mixed_rectangle_proper_slide_literal M hAvoidEnds U.path c₀ hUa hC₀
    (by rw[hU0];simpa using hx') (by simpa[c₀] using hHalf')
    (by rw[hU1];simpa using hy) (by simpa[c₀] using hHalf')
  let C:I×J→ℂ:=fun z=>(1-(z.1:ℝ)) • U.path ⟨z.2.1,z.2.2.1.le,z.2.2.2.le⟩+
      (z.1:ℝ) • c₀ ⟨z.2.1,z.2.2.1.le,z.2.2.2.le⟩
  have hCa(z:I×J):C z∈Bx M.M.R.W:=
    (((convex_Ioo 0 M.M.R.W).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm))
      (hUa _ z.2.2) (hC₀ _ z.2.2) (one_sub_nonneg z.1) (nonneg z.1) (sub_add_cancel _ _)
  have hCc:Continuous C:=by unfold C;fun_prop
  let D₁:I×J→X:=fun z=>⟨L j (C z),(hL j).2.1 (hCa z)⟩
  have hD₁c:Continuous D₁:=(((hL j).1.continuousOn.comp_continuous hCc hCa).subtype_mk _)
  have hSq(z:I×J):(Set.MapsTo.restrict F X Y Fm) (D₁ z)=D z:=by
    apply Subtype.ext
    exact ((hL j).2.2.1 _ (hCa z)).trans (hDrel z.1 z.2).symm
  have hProp:IsProperMap D₁:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hD₁c,?_⟩
    intro U hU'
    have hK:IsCompact (D⁻¹'((Set.MapsTo.restrict F X Y Fm) '' U)):=hD.isCompact_preimage (hU'.image Fc.continuous)
    exact hK.of_isClosed_subset (hU'.isClosed.preimage hD₁c) (fun z hz=>⟨D₁ z,hz,hSq z⟩)
  refine ⟨D₁,hProp,?_,?_⟩
  · intro t
    have he:C (0,t)=u t:=by
      simp [C]
      exact hU ⟨t.1,t.2.1.le,t.2.2.le⟩ t.2
    change L j (C (0,t))=g t
    rw[he,←hPath _ t.2]
  · intro t
    have he:C (1,t)=c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩:=by simp [C]
    change L j (C (1,t))=_
    rw[he]
    exact (hL j).2.2.2 (hZ t)


end GeneralMultibrot.ActualDLH4LiteralPrescribedMetricRegistry
