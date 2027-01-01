/- Same-index actual geometric sheet registry with the full
untrimmed analytic lift, its embedded trim metric and both
genuine proper slides: literal tested gap→central sheet→marked
star reference. No selected metric may be assigned to a
different physical star component. Recovery source pending check. -/
module
public import GeneralMultibrot.ActualALPhysicalSheetSelectionCohort
public import GeneralMultibrot.ActualALFullRectangleLiteralSlide

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory unitInterval
open scoped ENNReal Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualProperMarkedCoverHomotopy
open GeneralMultibrot.ActualALFullRectangleProperSlide GeneralMultibrot.ActualALPhysicalSheetSelectionCohort
open GeneralMultibrot.ActualMarkedFullSheetGain GeneralMultibrot.ActualUntrimmedRectangleLift
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- True complete full-sheet registry, using the SAME trim index
for the length unit, the two proper slides and the regular
marked center of the actual inverse star. -/
theorem actual_AL_metric_star_registry
    {ι:Type*}{X Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y (fun i=>𝓝ˢ (K i)) P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (hKY:∀i,Disjoint (K i) Y)(hw:5<M.M.R.W)
    {F:ℂ→ℂ}(hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    {m:ℕ}(hCard:∀w∈Y,{z:ℂ|z∈X∧F z=w}.Finite∧{z:ℂ|z∈X∧F z=w}.ncard=m)
    {B:Set ℂ}{q₁:ℂ→ℂ}(hBo:IsOpen B)(hBc:Convex ℝ B)
    (q₁d:DifferentiableOn ℂ q₁ B)(q₁m:MapsTo q₁ B Y)(q₁i:InjOn q₁ B)
    {z₁:ℂ}(hz₁:z₁∈B)
    (ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (v:J→B)(vc:Continuous v)(hRef:∀t:J,q₁ (v t)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩)):
    let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
    let k:=P a.e∘M.M.R.Φ
    ∃ Q L:Fin m→ℂ→ℂ,∃ρ:Fin m→ℂ→ℝ≥0∞,∃W:Fin m→Set ℂ,∃z:Fin m→ℂ,∃βstar:Fin m→J→X,
      (∀j,DifferentiableOn ℂ (Q j) Z∧MapsTo (Q j) Z X∧InjOn (Q j) Z∧∀w∈Z,F (Q j w)=k w)∧
      (∀i j,i≠j→Disjoint (Q i '' Z) (Q j '' Z))∧
      (⋃j,Q j '' Z)=X∩F⁻¹'(k '' Z)∧
      (∀j,DifferentiableOn ℂ (L j) (Bx M.M.R.W)∧MapsTo (L j) (Bx M.M.R.W) X∧
        (∀w∈Bx M.M.R.W,F (L j w)=k w)∧EqOn (L j) (Q j) Z∧
        Measurable (ρ j)∧(∫⁻w,(ρ j w)^2)=ENNReal.ofReal (M.M.R.W-2)∧
        ∀w∉Q j '' Z,ρ j w=0)∧
      (∀j,z j∈W j∧F (z j)=q₁ z₁∧W j=connectedComponentIn (X∩F⁻¹'(q₁ '' B)) (z j)∧
        ∀w∈W j,F w=q₁ z₁→w=z j)∧
      (∀w∈X∩F⁻¹'(q₁ '' B),∃!j:Fin m,w∈W j)∧
      (∀j,Continuous (βstar j)∧(∀t:J,(βstar j t:ℂ)∈W j)∧
        (∀t:J,F (βstar j t)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
        ∃D:I×J→X,IsProperMap D∧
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
  obtain ⟨Q,W,z,β,hβ,hQ,hDis,hFull,hW,hWfull,hRefj⟩:=actual_AL_coherent_star_sheet_registry
    M hKY (by linarith) hX Fd Fn Fm Fc hCard hBo hBc q₁d q₁m q₁i hz₁ ζ v vc hRef
  choose βstar hβc hβW hβProj D₂ hD₂ hD₂0 hD₂1 using hRefj
  obtain ⟨L,ρ,hL,hGain⟩:=actual_complete_sheet_family_unit_gain M.M hw hX Fd Fn Fm Fc Q hQ hFull
  refine ⟨Q,L,ρ,W,z,βstar,hQ,hDis,hFull,hL,hW,hWfull,
    fun j=>⟨hβc j,hβW j,hβProj j,D₂ j,hD₂ j,hD₂0 j,hD₂1 j⟩,?_⟩
  intro u g ud gd um gm hRel x y hx hy h0 h1
  obtain ⟨j,hPath,hLen⟩:=hGain ud gd um gm hRel hx h0 h1
  refine ⟨j,hPath,hLen,?_⟩
  obtain ⟨U,hU0,hU1,hU⟩:=actual_complete_strip_path (h:=1) (e:=0) (f:=1) ud.continuousOn
    (fun t ht=>(um ht).2) h0 h1 (by simp) (by simp)
  let c₀:C(I,ℂ):=⟨fun t=>(M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I,by fun_prop⟩
  have hHalf:M.M.R.W/2∈Ioo 1 (M.M.R.W-1):=⟨by linarith,by linarith⟩
  have hZ(t:J):c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩∈Z:=by
    change (c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩).re∈Ioo 1 (M.M.R.W-1)∧
      (c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩).im∈Ioo (0:ℝ) 1
    constructor
    · simpa [c₀] using hHalf
    · simpa [c₀] using (show (t.1:ℝ)∈Ioo 0 1 from t.2)
  have hZA:Z⊆Bx M.M.R.W:=fun w hw=>⟨⟨by linarith[hw.1.1],by linarith[hw.1.2]⟩,hw.2⟩
  have hUa:∀t∈Ioo (0:I) 1,U.path t∈Bx M.M.R.W:=fun t ht=>(hU t ht).symm ▸ um ht
  have hC₀:∀t∈Ioo (0:I) 1,c₀ t∈Bx M.M.R.W:=fun t ht=>hZA (hZ ⟨t.1,ht⟩)
  have hx':x∈Ioo 0 M.M.R.W:=⟨by linarith[hx.1],by linarith[hx.2]⟩
  have hHalf':M.M.R.W/2∈Ioo 0 M.M.R.W:=⟨by linarith[hHalf.1],by linarith[hHalf.2]⟩
  obtain ⟨D,hD,hDrel⟩:=actual_AL_full_rectangle_proper_slide_literal M hKY U.path c₀ hUa hC₀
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
  have hSq(z:I×J):MapsTo.restrict F X Y Fm (D₁ z)=D z:=by
    apply Subtype.ext
    exact ((hL j).2.2.1 _ (hCa z)).trans (hDrel z.1 z.2).symm
  have hProp:IsProperMap D₁:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hD₁c,?_⟩
    intro U hU'
    have hK:IsCompact (D⁻¹'(Fm.restrict '' U)):=hD.isCompact_preimage (hU'.image Fc.continuous)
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
    rw[he,(hL j).2.2.2.1 (hZ t)]
    rfl

end GeneralMultibrot.ActualALMeasuredSelection
