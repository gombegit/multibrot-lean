/- The complete actual AL6.3 one-step invariant class lemma:
both arbitrary compact extra-contact and no-contact regimes
are handled with the same true marked registry choices, without
any artificial case count or global return-degree factor.
This is the actual proper avoidance statement, with the next
accessible completed geodesic re-picking handled separately. -/
module
public import GeneralMultibrot.ActualALAllContactSplice
public import GeneralMultibrot.ActualALNoContactSplice

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALAllContactSplice GeneralMultibrot.ActualALNoContactSplice
open GeneralMultibrot.ActualALInvariantInternalAllCases GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.ActualALContactGapTiming GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
namespace GeneralMultibrot.ActualALInvariantClassAvoidanceOnce
set_option maxHeartbeats 3600000

theorem actual_AL_invariant_class_avoidance_once {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z Periodic G Obst Davo Bad Cusp Cusp':Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ P:ι→ℂ→ℂ}{h:ι→ℝ}{η:ι→ℝ→ℂ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)
    (F:∀i,UniversalEnd Z (𝓝ˢ (A i)) (ξ i) (P i) (h i))
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (EF:∀i,ExteriorPair (A i) (ψ i) (ξ i))
    (hA:∀i,IsCompact (A i))(hDis:Pairwise (Disjoint on A))
    (hAF:∀i,A i⊆filledJuliaSet d c)(hZA:∀i,Z⊆(A i)ᶜ)
    {bs:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))(hp:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (RF i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    (hDo:IsOpen Davo)(hY:IsOpen Y)
    (hGeo:∀i,¬A i⊆Periodic→ActualIslandContactGeometry hd c (A i) (M i) (W i) Davo Periodic (η i) (φ:=ψ i) (RF i))
    (hMsub:∀i,M i⊆Cusp)(hMtar:∀i,MapsTo (criticalIter d c) (M i) Cusp')
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)
    {Q Q' T U:ℂ→ℂ}{k l e f:ℝ}{i j:ι}
    (E₀:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF i Q k)
    (E₁:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF j Q' l)
    (L:Lift Q Q' k l T U)
    {J K J' K':Set ℝ}(hJ:Convex ℝ J)(hK:Convex ℝ K)
    (α:ProperIdealPath k 0 e J K)(β:ProperIdealPath l 0 f J' K')
    (hβ:∀s∈Ioo (0:I) 1,T (α.path s)=β.path (unitInterval.symm s))
    (h₀:(α.path 0).re∈Ioo E₀.lo E₀.hi)(h₁:(β.path 0).re∈Ioo E₁.lo E₁.hi)
    (hNearSet:Ioo E₀.lo E₀.hi⊆J)
    (hFarSet:∀y∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=e∧Tendsto U (𝓝[S l] (y:ℂ)) (𝓝 z))
    {p q:ℂ}(γ:Path p q)(hPhys:∀t∈Ioo (0:I) 1,Q (α.path t)=γ t)
    (hpK:p∈E₀.E.K)(hqK:q∈E₁.E.K)
    (hOut:∀t∈Ioo (0:I) 1,γ t∉Periodic)(hNo:∀t:I,γ t∉Cusp)
    (hObst:Obst=Periodic∪G)(hCG:Periodic∩G⊆Cusp)
    (hG:IsClosed G)(hGD:G∩Y⊆Davo)
    (hTrace:A i∩Periodic⊆E₀.E.K)
    (hSame:e=0→actualRealRayMarks hd c E₁.E.M E₁.E.RC=actualRealRayMarks hd c E₀.E.M E₀.E.RC)
    (hKind:e=0→T=id)
    (hEssential:e=0→¬((E₀.lo=E₁.lo∧E₀.hi=E₁.hi)∨E₀.hi=E₁.lo∨E₁.hi=E₀.lo))
    (hChoice:∀st∈actualContactGaps (γ.toContinuousMap ⁻¹'Obst),
      ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo num r) (paddedHi num r)
        (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) (literalGap γ.toContinuousMap st) Bad Cusp'):
    ∃δ:ProperIdealPath k 0 e J K,(∀t∈Ioo (0:I) 1,Q (δ.path t)∈Davo)∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=α.path t)∧(∀t,H (1,t)=δ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S k)∧(∀s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀s,(H (s,1)).re∈K∧(H (s,1)).im=e :=by
  by_cases hContact:∃v:I,γ v∈G
  · exact actual_AL_all_contact_splice hd hc HS F RF EF hA hDis hAF hZA num r hr hp hMarks hDo hY hGeo hMsub hMtar hSafe
      E₀ E₁ L hJ hK α β hβ h₀ h₁ hNearSet hFarSet γ hPhys hpK hqK hOut hNo hObst hCG hG hGD hContact hChoice
  · have hpC:p∈Periodic:=E₀.periodic hpK
    have hqC:q∈Periodic:=E₁.periodic hqK
    have hTimes:=actual_AL_augmented_contact_gaps hObst hCG γ.toContinuousMap
      (by change γ 0∈Periodic;rw[γ.source];exact hpC)
      (by change γ 1∈Periodic;rw[γ.target];exact hqC) hOut hNo
    have hGap:=hTimes.2.2.2 (fun v hv=>hContact ⟨v,hv⟩)
    have ch:=hChoice (0,1) hGap
    have hEq:literalGap γ.toContinuousMap (0,1)=γ.toContinuousMap:=by
      ext t
      change γ (Icc.convexComb (0:I) (1:I) t)=γ t
      congr 1
      apply Subtype.ext
      rw[Icc.coe_convexComb]
      change (1-(t:ℝ))*0+(t:ℝ)*1=(t:ℝ)
      ring
    rw[hEq] at ch
    exact actual_AL_no_contact_splice hd hc HS RF hA hDis num r hr hp hMarks hMsub hMtar hSafe E₀ E₁
      hTrace hSame hKind hEssential L hJ hK α β hβ h₀ h₁ hNearSet hFarSet γ hPhys hpK hqK hNo ch

end GeneralMultibrot.ActualALInvariantClassAvoidanceOnce
