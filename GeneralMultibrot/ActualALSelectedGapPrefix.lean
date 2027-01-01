/- Actual AL6.3 essential first gap: selected literal inverse
with its true marked near/far intervals, complete old physical
ray census, and actual far nonperiodic island/fan material
certificate yield the whole original coarse endpoint replacement.
No separately supplied new projected arc or terminal collar. -/
module
public import GeneralMultibrot.ActualALSelectedEssentialGap
public import GeneralMultibrot.ActualALSelectedEssentialPrefix
public import GeneralMultibrot.ActualALInvariantInternalAllCases
public import GeneralMultibrot.ActualALOldFineMarkSeparation

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALSelectedEssentialGap GeneralMultibrot.ActualALSelectedEssentialPrefix
open GeneralMultibrot.ActualALInvariantInternalAllCases GeneralMultibrot.ActualALPeriodicEndCase
open GeneralMultibrot.ActualALOldFineMarkSeparation GeneralMultibrot.ActualALClosedRayFamily
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback
noncomputable section
namespace GeneralMultibrot.ActualALSelectedGapPrefix
set_option maxHeartbeats 2600000

theorem actual_AL_selected_essential_gap_prefix {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z Periodic K O M:Set ℂ}
    {A N W:ι→Set ℂ}{φ₀ θ₀:ℂ→ℂ}{ψ ξ:ι→ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {Q:ℂ→ℂ}{k:ℝ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)
    (F:∀i,UniversalEnd Z (𝓝ˢ (A i)) (ξ i) (P i) (h i))
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (EF:∀i,ExteriorPair (A i) (ψ i) (ξ i))
    (hA:∀i,IsCompact (A i))(hAF:∀i,A i⊆filledJuliaSet d c)(hZA:∀i,Z⊆(A i)ᶜ)
    (g δ:C(I,ℂ))(D:Selection P h (fun i=>actualRealRayMarks hd c (N i) (RF i)) (criticalIter d c) g δ)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKF:K⊆filledJuliaSet d c)(hKA:K⊆A D.near)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:Bornology.IsBounded O)(hAO:A D.near⊆O)
    (hYK:Y⊆Kᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\(A D.near)⊆Z)
    (EC:ExteriorPair K φ₀ θ₀)(C:UniversalEnd Y (𝓝ˢ K) θ₀ Q k)(RC:ReflectedOrdinaryEnd θ₀ Q k)
    (hMK:M⊆K)(hMM:M⊆N D.near)
    (hFin:(actualRayLandingPairs hd c M).Finite)(hN:(actualRayLandingPairs hd c M).Nonempty)
    (hTwo:∀p∈M,∀a b:ℝ,a<b → b<a+1 →
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p) →
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p) →
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
    {a b x:ℝ}(hC:a∈actualRealRayMarks hd c M RC∧b∈actualRealRayMarks hd c M RC∧Disjoint (actualRealRayMarks hd c M RC) (Ioo a b))
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {p:ℂ}{cEnd:S k}(old:Path p (Q cEnd))(coarse:Path (x:ℂ) (cEnd:ℂ))
    (hp:p∈K){η₀:ℝ→ℂ}(hCase:ActualPeriodicEndCase hd c K (A D.near) (N D.near) (W D.near) η₀
      (ψ:=ψ D.near) (RF D.near) p)
    (hOld:∀v:I,old v=g v)(hCoarse':∀v:I,0 < v → coarse v∈S k)
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (coarse v)=old v)
    (hEndNo:Q cEnd∉Periodic)
    {Davo Bad:Set ℂ}(hDo:IsOpen Davo)
    {η:ℝ→ℂ}(hGeo:ActualIslandContactGeometry hd c (A D.far) (N D.far) (W D.far) Davo Periodic η
      (φ:=ψ D.far) (RF D.far))
    {Mtar Ntar:Set ℂ}(hMtar:MapsTo (criticalIter d c) (N D.near) Mtar)(hNtar:MapsTo (criticalIter d c) (N D.far) Ntar)
    (hδ₀:δ 0∉Mtar)(hδ₁:δ 1∉Ntar)
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)(hAvoid:∀v∈Ioo (0:I) 1,δ v∉Bad):
    ∃y∈Ioo a b,∃ζ:Path (y:ℂ) (cEnd:ℂ),∀v:I,0 < v → ζ v∈S k∧Q (ζ v)∈Davo:=by
  have hOldFine(v:I)(hv:v∈Ioo (0:I) 1):old v=P D.near (D.α.path v):=(hOld v).trans (D.physicalOrig v hv).symm
  have hEndA:Q cEnd∈A D.far:=by
    have hT:∀v∈Ioo (0:I) 1,P D.far (D.T (D.α.path v))=g v:=
      fun v hv=>(D.lift.c _ (D.α.interior v hv)).trans (D.physicalOrig v hv)
    let γ:Path (g 0) (g 1):=⟨g,rfl,rfl⟩
    have hP:Tendsto (P D.far∘D.T∘(actualProperPath D.α).extend) (𝓝[<] (1:ℝ)) (𝓝 (g 1)):=by
      have hp:=γ.continuous_extend.continuousAt.tendsto (x:=(1:ℝ))
      rw [Path.extend_one] at hp
      refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Function.comp_apply,Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hT _ ht).symm
    have hEnd:=actual_completed_low_limit_mem_island (hA D.far) (HS.af D.far) (by simp) D.αfar hP
    rw [←old.target,hOld]
    exact hEnd
  have hFarContact:=actual_island_material_contact hd (RF D.far) hGeo hEndA hEndNo
  have hNewAvoid:∀v∈Ioo (0:I) 1,P D.near (D.β.path v)∈Davo:=by
    intro v hv
    by_contra he
    exact hAvoid v hv ((D.physicalNew v hv) ▸ hSafe ⟨(HS.af D.near).maps (D.β.interior v hv),he⟩)
  exact actual_AL_selected_essential_prefix hd hc hK hKn (hA _) hKF (hAF _) hKA hO hOs hOb hAO hYK (hZA _) hZY hOY hOZ
    EC (EF _) C (F _) RC (RF _) hMK hMM hFin hN
    (actual_AL_old_rays_separate_in_fine hd hc (hA _) (hAF _) hMK hKA (EF _) hTwo)
    ⟨D.nearMarked.1,D.nearMarked.2.1,D.nearMarked.2.2.symm⟩ hC D.α D.β D.αnear D.βnear hab hb1 hx old coarse hp hCase
    hOldFine hCoarse' hOldCoarse (hA _) (hAF _) (hZA _) (EF _) (HS.af _) (RF _) D.lift
    D.farMarked.2.2.symm D.xFar D.yFar D.αfar D.βfar hDo hFarContact hMtar hNtar δ D.physicalNew hδ₀ hδ₁ hNewAvoid

end GeneralMultibrot.ActualALSelectedGapPrefix
