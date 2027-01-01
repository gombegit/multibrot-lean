/- Reconstructed actual sheet selection cohort following the cloud rollback.
The central rectangle and inverse star are actual sets, and all maps/lifts
are chosen by the same genuine physical cover. Pending fresh kernel check. -/
module
public import GeneralMultibrot.ActualALMixedProperRectangleSlide
public import GeneralMultibrot.ActualRectangleStarCorrespondence
public import GeneralMultibrot.ActualMarkedFullSheetGain
public import GeneralMultibrot.ActualALProperApproachTransfer
public import GeneralMultibrot.ActualALMarkedReturnCompletion

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory unitInterval
open scoped Real ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALFullRectangleProperSlide GeneralMultibrot.ActualALMixedProperRectangleSlide
open GeneralMultibrot.ActualRectangleStarCorrespondence GeneralMultibrot.ActualProperMarkedCoverHomotopy
open GeneralMultibrot.ActualUntrimmedRectangleLift GeneralMultibrot.ActualFullLiftTrimMetric
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.ActualDLH4LiteralMixedStarRegistry
set_option maxHeartbeats 2500000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- Same genuine trimmed sheet list and actual inverse star components
with the full coherent proper slide. `q₁` is a genuine chart of the
chosen physical star. `v` is the literal proper marked reference,
expressed in that chart, not a symbolic star route. -/
theorem actual_AL_mixed_star_sheet_registry_literal
    {ι:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (hAvoidEnds:∀B:Set ℂ,IsCompact B→B⊆Y→Bᶜ∈N a.e ∧ Bᶜ∈N a.f)(hw:2<M.M.R.W)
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
    ∃ u:C(I,ℂ),(∀t∈Ioo (0:I) 1,u t∈Bx M.M.R.W)∧
      (∀t∈Ioo (0:I) 1,M.M.R.Φ (u t)=ζ.path t)∧
    ∃ Q:Fin m→ℂ→ℂ,∃W:Fin m→Set ℂ,∃z:Fin m→ℂ,∃β:J→B, -- same actual reference, retained explicitly
      β=v∧
      (∀j,DifferentiableOn ℂ (Q j) Z∧MapsTo (Q j) Z X∧InjOn (Q j) Z∧∀w∈Z,F (Q j w)=k w)∧
      (∀i j,i≠j→Disjoint (Q i '' Z) (Q j '' Z))∧
      (⋃j,Q j '' Z)=X∩F⁻¹'(k '' Z)∧
      (∀j,z j∈W j∧F (z j)=q₁ z₁∧W j=connectedComponentIn (X∩F⁻¹'(q₁ '' B)) (z j)∧
        ∀w∈W j,F w=q₁ z₁→w=z j)∧
      (∀w∈X∩F⁻¹'(q₁ '' B),∃!j:Fin m,w∈W j)∧
      ∀j,∃γ:J→X,Continuous γ∧(∀t:J,(γ t:ℂ)∈W j)∧
        (∀t:J,F (γ t)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
        ∃L:I×J→X,IsProperMap L∧
          (∀s:I,∀t:J,F (L (s,t))=k ((1-(s:ℝ)) • ((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I)+(s:ℝ) • u ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
          (∀t:J,(L (0,t):ℂ)=Q j ((M.M.R.W/2:ℝ)+(t.1:ℂ)*Complex.I))∧
          ∀t:J,L (1,t)=γ t:=by
  classical
  let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
  let k:=P a.e∘M.M.R.Φ
  let r:=M.M.R.W/2
  have hr:r∈Ioo 1 (M.M.R.W-1):=⟨by dsimp [r];linarith,by dsimp [r];linarith⟩
  have hZ:Z⊆Bx M.M.R.W:=fun w hw=>⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,hw.2⟩
  have hZo:IsOpen Z:=(isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hZc:Convex ℝ Z:=((convex_Ioo 1 (M.M.R.W-1)).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  have kd:DifferentiableOn ℂ k (Bx M.M.R.W):=(H.af a.e).diff.comp M.M.R.q.d M.M.R.q.m
  have km:MapsTo k (Bx M.M.R.W) Y:=(H.af a.e).maps.comp M.M.R.q.m
  have ki:InjOn k Z:=fun z hz w hw he=>meet_self H M.M.R (hZ hz) (hZ hw) hz.1 hw.1 he
  let u₀:C(I,ℂ):=⟨fun t=>(r:ℂ)+(t.1:ℂ)*Complex.I,by fun_prop⟩
  have hu₀(t:I)(ht:t∈Ioo (0:I) 1):u₀ t∈Z:=by
    dsimp [u₀,Z]
    change (((r:ℂ)+(t.1:ℂ)*Complex.I).re∈Ioo 1 (M.M.R.W-1))∧(((r:ℂ)+(t.1:ℂ)*Complex.I).im∈Ioo 0 1)
    simpa using ⟨hr,show (t:ℝ)∈Ioo 0 1 from ht⟩
  obtain ⟨u,hu,hum,hu0a,hu0b,hu1a,hu1b⟩:=actual_AL_literal_proper_full_coordinate M ζ
  have hr':r∈Ioo 0 M.M.R.W:=⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨H₀,hHp,hHL⟩:=actual_AL_mixed_rectangle_proper_slide_literal M hAvoidEnds u₀ u
    (fun t ht=>hZ (hu₀ t ht)) hum (by simpa [u₀] using hr')
    ⟨hu0a,hu0b⟩ (by simpa [u₀] using hr') ⟨hu1a,hu1b⟩
  let u':J→Z:=fun t=>⟨u₀ ⟨t.1,t.2.1.le,t.2.2.le⟩,hu₀ _ t.2⟩
  have uc:Continuous u':=(u₀.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  have hH0(t:J):(H₀ (0,t):ℂ)=k (u' t):=by
    simpa [u',k] using hHL (0:I) t
  have hH1(t:J):(H₀ (1,t):ℂ)=k (u ⟨t.1,t.2.1.le,t.2.2.le⟩):=by
    simpa [k] using hHL (1:I) t
  have huζ(t:I)(ht:t∈Ioo (0:I) 1):M.M.R.Φ (u t)=ζ.path t:=by
    rw [hu t ht,M.M.R.q.r _ (ζ.interior _ ht)]
  have hH1'(t:J):(H₀ (1,t):ℂ)=q₁ (v t):=by
    rw [hH1 t,show k (u ⟨t.1,t.2.1.le,t.2.2.le⟩)=P a.e (ζ.path ⟨t.1,t.2.1.le,t.2.2.le⟩) by exact congrArg (P a.e) (huζ _ t.2),hRef t]
  let z₀:Z:=u' ⟨1/2,by norm_num,by norm_num⟩
  obtain ⟨Q,L,hQ,hD,hFull,hL,hComp,hC,E,hE⟩:=actual_rectangle_star_sheet_correspondence
    hZo hZc hBo hBc hX Fd Fn Fm Fc (kd.mono hZ) (km.mono_left hZ) ki q₁d q₁m q₁i
    z₀.2 hz₁ hCard u' v uc vc H₀ hHp hH0 hH1'
  let W:Fin m→Set ℂ:=fun j=>L (E j) '' B
  let z:Fin m→ℂ:=fun j=>L (E j) z₁
  refine ⟨u,hum,huζ,Q,W,z,v,rfl,hQ,hD,hFull,?_,?_,?_⟩
  · intro j
    exact ⟨mem_image_of_mem _ hz₁,(hL (E j)).2.2.2 _ hz₁,(hComp (E j)).1,(hComp (E j)).2⟩
  · intro w hw
    obtain ⟨j,hj,hj'⟩:=hC w hw
    refine ⟨E.symm j,by simpa [W] using hj,?_⟩
    intro i hi
    exact E.injective ((hj' (E i) hi).trans (E.apply_symm_apply j).symm)
  · intro j
    let γ:J→X:=fun t=>⟨L (E j) (v t),(hL (E j)).2.1 (v t).2⟩
    have γc:Continuous γ:=((hL (E j)).1.continuousOn.comp_continuous (continuous_subtypeVal.comp vc) (fun t=>(v t).2)).subtype_mk _
    obtain ⟨T,hT,hTr,hT0,hT1⟩:=hE j
    refine ⟨γ,γc,fun t=>mem_image_of_mem _ (v t).2,
      fun t=>((hL (E j)).2.2.2 _ (v t).2).trans (hRef t),
      T,hT,?_,hT0,fun t=>Subtype.ext (hT1 t)⟩
    intro s t
    rw [hTr]
    simpa [u₀,r,k] using hHL s t

end GeneralMultibrot.ActualDLH4LiteralMixedStarRegistry
