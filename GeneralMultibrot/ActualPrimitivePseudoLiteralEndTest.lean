/- Literal corrected source omitted physical Seg length on the very same genuine quotient projection and normalized real metric. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoOmittedGapTest
public import GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial
public import GeneralMultibrot.ActualPrimitivePseudoSelectedSegMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitivePseudoOmittedGapTest GeneralMultibrot.ActualPrimitiveTrimmedGapTails
open GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests GeneralMultibrot.ActualPrimitivePseudoSelectedSegMetric
open GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitivePseudoLiteralEndTest
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "I"=>unitInterval
theorem actual_pseudo_literal_omitted_segment_length {d n:ℕ}{c:ℂ}{φ:ℂ≃ₜℂ}(hd:2≤d){β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)(hφ0:φ 0=0)
    (hFd:ContDiff ℝ 1 ((criticalIter d c∘φ)^[n]))
    {p:ℕ}{U:Set ℂ}{K:Fin p→ Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
    (haSmall:∀i,a i<Lsmall.k i)(hZero:a none=0)(hPos:∀i,0<a (some i))
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (hY:IsOpen (physicalDomain U K))
    (hCompact:∀C:Set ℂ,IsCompact C→ C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
    (hV:trimmed H L a⊆(actualPseudoValues (criticalIter d c∘φ) n)ᶜ)
    {D A:Type}{Ns:Option D→ Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
    (Hs:Sys (pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) (trimmed H L a)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→ Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))(J₀:Finset A)
    {X O:Set ℂ}{P₀ T R:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)
    (hX:IsOpen X)(e f:Option (Fin p))(Td:ContinuousOn T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=(criticalIter d c∘φ)^[n] (P₀ z))
    (l r:J₀→ℝ)(hBE:∀i:J₀,(b i.val).e=e)(hJ:∀i:J₀,Icc (l i) (r i)⊆(b i.val).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)(hε:0<ε)
    (hFar:∀i:J₀,∀w∈S (h (b i.val).e),w.re∈Icc (l i) (r i)→ h (b i.val).e-δ<w.im→(b i.val).T w∈S (L.k (b i.val).f))
    (hMiddle:∀i j z w,z∈S (h i)→ w∈S (Lsmall.k j)→ P i z=P j w→ z.im<δ∨h i-δ<z.im)
    {ρ:ℂ→ℝ≥0∞}
    (hMetric:QRTargetLiftMetricControl P₀ R (h e) ε ((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)) ρ)
    (hOo:IsOpen O)(hSeeds:∀z∈O∩X,∃u∈S h₀,P₀ u=z∧T u∈S (min (ε*h e) (L.k e)))
    (s:GenuineSegment Hs Ls)
    (hOmit:∀α∈J₀,proj Hs Ls H L (pseudo_q H L a (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd)
        (pseudo_q_proper H L a (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd) b hneq hY (mk Hs Ls s)≠some α)
    (γ:C(I,ℂ))(hγ0:γ 0∈O)(hγ:∀t:J,γ (toClosed t)∈X)
    (hPath:∀t:J,(s.path t:ℂ)=γ (toClosed t))
    (hEnd0:AtEnd (U:=U) (P:=P) a ((criticalIter d c∘φ)^[n] (γ 0)) e)
    (hEnd1:AtEnd (U:=U) (P:=P) a ((criticalIter d c∘φ)^[n] (γ 1)) f)
    {g v:ℝ→ℂ}(hg:∀t:J,g t=γ (toClosed t))
    (hD:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1)):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  let β:J→ trimmed H L a:=pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) (trimmed H L a)∘s.path
  have hβ:Continuous β:=(actual_pseudo_projection_proper (d:=d) (c:=c) (φ:=φ) (n:=n) hd (trimmed H L a)).continuous.comp s.proper.continuous
  have hProj(t:J):((criticalIter d c∘φ)^[n]) (γ (toClosed t))=(β t:ℂ):=by
    change ((criticalIter d c∘φ)^[n]) (γ (toClosed t))=((criticalIter d c∘φ)^[n]) (s.path t:ℂ)
    rw [hPath]
  have hEq:pulledPath H L a (E:=E) β=pseudo_q H L a (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd∘s.path:=by
    funext t;exact Subtype.ext rfl
  have hNon:¬PTriv (pulledPath H L a (E:=E) β):=by
    rw[hEq]
    exact actual_pseudo_projected_marked_nontrivial hd hQC hφ0 (trimmed H L a) hV
      (originalTrimHomeomorph H L a (E:=E)) s.path s.proper.continuous s.nontriv
  have hSel:∀α:J₀,¬∃B:MarkedPath (Y:=physicalDomain U K) (b α.val),B.path=pulledPath H L a (E:=E) β:=by
    intro α hB
    obtain ⟨B,hPath⟩:=hB
    have hSelect:=actual_marked_projected_path_selects Hs Ls H L (pseudo_q H L a (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd)
      (pseudo_q_proper H L a (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd) b hneq hY s α.val B (hPath.trans hEq)
    exact hOmit α.val α.property hSelect
  exact actual_pseudo_completed_omitted_gap_length H L Lsmall a ha haSmall hZero hPos hEi Ex hY hCompact A₀ hX
    hFd e f Td Tm hRT hT
    (fun i:J₀=>b i.val) l r hBE hJ hδ hδL hδE hε hFar hMiddle hMetric hOo hSeeds γ hγ0 hγ β hβ hProj hEnd0 hEnd1
    hNon hSel hg hD hVc


end GeneralMultibrot.ActualPrimitivePseudoLiteralEndTest
