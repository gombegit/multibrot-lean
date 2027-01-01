/-
Private general-degree Multibrot AL6.3. Original global no-contact
side relation with the complete ACTUAL landed ray census, no
abstract phase-set input. The required ray-access separation is
exactly the true geometric occupied-side property already proved
for old periodic bushes; all rays, phases and first exits are
then constructed by ActualALClosedRayFamily.
-/
module
public import GeneralMultibrot.ActualALCompletedEssentialPrefix
public import GeneralMultibrot.ActualALPeriodicEndCase
public import GeneralMultibrot.CanonicalActualALAlignedInverseCompletion

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualALClosedRayFamily GeneralMultibrot.ActualALEssentialPrefixRayCensus
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPeriodicEndCase GeneralMultibrot.ActualALCompletedEssentialPrefix
noncomputable section
namespace GeneralMultibrot.ActualALSelectedEssentialPrefix
set_option maxHeartbeats 1900000

/-- Complete selected actual inverse prefix. The given proper inverse
strip path is obtained by exact marked inverse alignment. This theorem
derives its physical completion, actual old periodic endpoint, cusp
exclusion, original coarse marked side, and terminal contact splice.
No independently supplied replacement physical arc. -/
theorem actual_AL_selected_essential_prefix {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A O Y Z M M':Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)
    (hKF:K⊆filledJuliaSet d c)(hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k e:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hMK:M⊆K)(hMM:M⊆M')(hFin:(actualRayLandingPairs hd c M).Finite)
    (hN:(actualRayLandingPairs hd c M).Nonempty)
    (hSeparate:∀v∈actualRayLandingPairs hd c M,∀w∈actualRayLandingPairs hd c M,v≠w→
      ∀q:ℂ,Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)→
        ¬Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c w.1) (𝓝[>] (0:ℝ)) (𝓝 q))
    {l u a b x:ℝ}
    (hS:l∈actualRealRayMarks hd c M' RF∧u∈actualRealRayMarks hd c M' RF∧
      Disjoint (actualRealRayMarks hd c M' RF) (Ioo l u))
    (hC:a∈actualRealRayMarks hd c M RC∧b∈actualRealRayMarks hd c M RC∧
      Disjoint (actualRealRayMarks hd c M RC) (Ioo a b))
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 e J' L')
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u)
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {p:ℂ}{cEnd:S k}(old:Path p (Q cEnd))(oldCoarse:Path (x:ℂ) (cEnd:ℂ))
    (hp:p∈K){W:Set ℂ}{η:ℝ→ℂ}(hCase:ActualPeriodicEndCase hd c K A M' W η (ψ:=ψ) RF p)
    (hOldFine:∀v∈Ioo (0:I) 1,old v=P (α.path v))
    (hCoarse':∀v:I,0<v → oldCoarse v∈S k)
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (oldCoarse v)=old v)
    {K' M'':Set ℂ}(hK':IsCompact K')(hK'F:K'⊆filledJuliaSet d c)(hZK':Z⊆K'ᶜ)
    {φ' θ' P' T T':ℂ→ℂ}{j:ℝ}(EF':ExteriorPair K' φ' θ')
    (F':AF Z (𝓝ˢ K') P' j)(RF':ReflectedOrdinaryEnd θ' P' j)
    (S₀:Lift P P' h j T T')
    {l' u' v w:ℝ}(hFree':Disjoint (actualRealRayMarks hd c M'' RF') (Ioo l' u'))
    (hv:v∈Ioo l' u')(hw:w∈Ioo l' u')
    (hαEnd:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (v:ℂ)))
    (hβEnd:Tendsto (T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (w:ℂ)))
    {D:Set ℂ}(hD:IsOpen D)(hContact:ActualEssentialContactNeighborhood hd c K' M'' D (φ:=φ') RF' (Q cEnd))
    {Mtar Ntar:Set ℂ}(hMtar:MapsTo (criticalIter d c) M' Mtar)(hNtar:MapsTo (criticalIter d c) M'' Ntar)
    (g:C(I,ℂ))(hg:∀t∈Ioo (0:I) 1,criticalIter d c (P (β.path t))=g t)
    (hG0:g 0∉Mtar)(hG1:g 1∉Ntar)
    (hNewAvoid:∀t∈Ioo (0:I) 1,P (β.path t)∈D):
    ∃y∈Ioo a b,∃γ:Path (y:ℂ) (cEnd:ℂ),∀t:I,0<t→γ t∈S k∧Q (γ t)∈D:=by
  obtain ⟨p',hp',q',hq',new,hpNo,hqNo,hNewFine,_⟩:=
    actual_AL_completed_aligned_inverse hd c hA hK' F.af F' S₀ β hβEnd g hg hMtar hNtar hG0 hG1
  have hpK:=actual_periodic_replacement_endpoint EF F.af hZA α β old new hOldFine hNewFine hp hp' hCase hS.2.2 hα hβ
  exact actual_AL_completed_essential_prefix hd hc hK hKn hA hKF hAF hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
    EC EF C F RC RF hMK hMM hFin hN hSeparate hS hC α β hα hβ hab hb1 hx old new oldCoarse hpK
    (fun he=>hpNo (hMM he)) hOldFine (fun v hv=>(hNewFine v hv)) hCoarse' hOldCoarse
    hK'F hZK' EF' F' RF' S₀ hFree' hv hw hαEnd hβEnd hD hContact hNewAvoid

end GeneralMultibrot.ActualALSelectedEssentialPrefix
