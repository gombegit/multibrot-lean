/- Direct instantiation of atomless physical buffer quantiles with the
genuine marked boundary angular coordinate of each true harmonic route.
All three selected families omit the actual angular seam. -/
module
public import GeneralMultibrot.ActualHarmonicQuantileBuffers
public import GeneralMultibrot.ActualRouteFlanks

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarMeasuredRouteCells GeneralMultibrot.ActualHarmonicQuantileBuffers
open GeneralMultibrot.ActualRimRouteClassMeasurable GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ParametricWidth
namespace GeneralMultibrot.ActualSelectedRouteBuffers
set_option maxHeartbeats 7000000

variable {Isl:Type} {A:Arch ℂ Isl}

/-- True boundary coordinate is injective, since the full harmonic
leaf family is genuinely embedded including its starting endpoints. -/
theorem actual_start_coord_embedding (Z:Sys A Λ) (B:Rim A) {R:Isl} (κ:B.Cir R)
    (hRing:∀x,Z.st x∈range (B.ring R κ).c) (hDom:∀x,Z.c x 0∈Z.dom x):
    Injective (Z.coord B)∧MapsTo (Z.coord B) univ (Ico (0:ℝ) 1):=by
  have H(x:Λ):∃s∈Ico (0:ℝ) 1,Z.st x=(B.ring R κ).c s:=(B.ring R κ).fract (hRing x)
  constructor
  · intro x y he
    obtain ⟨s,hs,hx⟩:=H x
    obtain ⟨t,ht,hy⟩:=H y
    have hS:Z.coord B x=s:=Z.coord_eq B hs hx
    have hT:Z.coord B y=t:=Z.coord_eq B ht hy
    have e:s=t:=hS.symm.trans (he.trans hT)
    have hXY:Z.γ x (Z.c x 0)=Z.γ y (Z.c y 0):=hx.trans (e ▸ hy.symm)
    exact congrArg Prod.fst (Z.inj (show (x,Z.c x 0)∈{z|z.2∈Z.dom z.1} from hDom x)
      (show (y,Z.c y 0)∈{z|z.2∈Z.dom z.1} from hDom y) hXY)
  · intro x hx
    obtain ⟨s,hs,hx'⟩:=H x
    rw [Z.coord_eq B hs hx'];exact hs

/-- Pulling a real measurable selection in (0,1) back to its actual
angular subtype does not change the literal physical angles. -/
theorem actual_physicalAngles_preimage {S:Set ℝ} (hS:S⊆Ioo 0 1):
    physicalAngles ((Subtype.val:Λ→ℝ) ⁻¹' S)=S:=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact hy.1
  · intro hx
    exact ⟨⟨x,⟨(hS hx).1.le,(hS hx).2⟩⟩,⟨hx,(hS hx).1⟩,rfl⟩

/-- Exact width-5 side buffers in any wide actual selected route;
any choice of one true leaf from each buffer flanks the entire core. -/
theorem actual_selected_route_buffers (Z:Sys A Λ) (B:Rim A) {R:Isl} (κ:B.Cir R)
    (hSt:Measurable Z.st) (hRing:∀x,Z.st x∈range (B.ring R κ).c)
    (hDom:∀x,Z.c x 0∈Z.dom x) {V K:Set ℂ} (C:RingCoordinates V K)
    (S:Set Λ) (hSm:MeasurableSet S)
    (hWide:12<(width volume (measuredLeaves C (physicalAngles S))).toReal):
    ∃L T F:Set Λ,MeasurableSet L∧MeasurableSet T∧MeasurableSet F∧
      L⊆S∧T⊆S∧F⊆S∧(∀x∈L,0<(x:ℝ))∧(∀x∈T,0<(x:ℝ))∧(∀x∈F,0<(x:ℝ))∧Disjoint L T∧
      width volume (measuredLeaves C (physicalAngles L))=5∧
      width volume (measuredLeaves C (physicalAngles T))=5∧
      width volume (measuredLeaves C (physicalAngles (L∪T)))=10∧
      (width volume (measuredLeaves C (physicalAngles F))).toReal=
        (width volume (measuredLeaves C (physicalAngles S))).toReal-12∧
      ∀l∈L,∀r∈T,∀f∈F,Z.coord B l<Z.coord B f∧Z.coord B f<Z.coord B r:=by
  let q:ℝ→ℝ:=Function.extend (Subtype.val:Λ→ℝ) (Z.coord B) (fun _=>0)
  have hQ:∀x:Λ,q x=Z.coord B x:=fun x=>Subtype.val_injective.extend_apply _ _ x
  have hqm:Measurable q:=(MeasurableEmbedding.subtype_coe measurableSet_Ico).measurable_extend
    (actual_measurable_start_coordinate Z B κ hSt hRing) measurable_const
  obtain ⟨hInj,hMap⟩:=actual_start_coord_embedding Z B κ hRing hDom
  have hqi:InjOn q (physicalAngles S):=by
    rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩ he
    exact congrArg Subtype.val (hInj ((hQ u).symm.trans (he.trans (hQ v))))
  have hqMap:MapsTo q (physicalAngles S) (Ico 0 1):=by
    rintro _ ⟨x,hx,rfl⟩
    rw [hQ];exact hMap (mem_univ x)
  obtain ⟨L,T,F,hLm,hTm,hFm,hLS,hTS,hFS,hD,hL5,hT5,h10,hCore,l,hl,r,hr,_,hL,hT,hF⟩:=
    actual_wide_harmonic_quantile_buffers C (physicalAngles S) (physicalAngles_open S) (physicalAngles_measurable S hSm) q hqm hqi hqMap hWide
  let L':Set Λ:=Subtype.val ⁻¹' L
  let T':Set Λ:=Subtype.val ⁻¹' T
  let F':Set Λ:=Subtype.val ⁻¹' F
  have hSub(S0:Set ℝ)(h0:S0⊆physicalAngles S){x:Λ}(hx:(x:ℝ)∈S0):x∈S∧0<(x:ℝ):=by
    obtain ⟨y,hy,he⟩:=h0 hx
    have e:y=x:=Subtype.ext he
    exact e ▸ hy
  have hLA:physicalAngles L'=L:=actual_physicalAngles_preimage (hLS.trans (physicalAngles_open S))
  have hTA:physicalAngles T'=T:=actual_physicalAngles_preimage (hTS.trans (physicalAngles_open S))
  have hFA:physicalAngles F'=F:=actual_physicalAngles_preimage (hFS.trans (physicalAngles_open S))
  have hUA:physicalAngles (L'∪T')=L∪T:=actual_physicalAngles_preimage ((union_subset hLS hTS).trans (physicalAngles_open S))
  refine ⟨L',T',F',hLm.preimage measurable_subtype_coe,hTm.preimage measurable_subtype_coe,hFm.preimage measurable_subtype_coe,
    (fun x hx=>(hSub L hLS hx).1),(fun x hx=>(hSub T hTS hx).1),(fun x hx=>(hSub F hFS hx).1),
    (fun x hx=>(hSub L hLS hx).2),(fun x hx=>(hSub T hTS hx).2),(fun x hx=>(hSub F hFS hx).2),
    hD.preimage _,by rw [hLA];exact hL5,by rw [hTA];exact hT5,by rw [hUA];exact h10,by rw [hFA];exact hCore,?_⟩
  intro a ha b hb x hx
  have hAx:Z.coord B a<Z.coord B x:=(hQ a) ▸ (hQ x) ▸ ((hL a ha).trans (hF x hx).1)
  have hXb:Z.coord B x<Z.coord B b:=(hQ x) ▸ (hQ b) ▸ ((hF x hx).2.trans (hT b hb))
  exact ⟨hAx,hXb⟩

end GeneralMultibrot.ActualSelectedRouteBuffers
