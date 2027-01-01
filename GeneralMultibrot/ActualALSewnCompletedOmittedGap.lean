/- Recovery reconstruction: actual relative holomorphic sewn
omitted-gap unit length. Generalizes the restored true completed
gap proof to the actual positive outer contour and actual
holomorphicity only in the source open region. -/
module
public import GeneralMultibrot.ActualALPositiveTrimGapTails
public import GeneralMultibrot.ActualALSewnOmittedGapMetric
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedGapTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveOmittedGapTest
open GeneralMultibrot.ActualPrimitiveSourceLowSeeds GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate
open GeneralMultibrot.ActualALSewnOmittedGapMetric GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.ActualPrimitiveMarkedGapLength (TargetLiftMetricControl)
namespace GeneralMultibrot.ActualALSewnCompletedOmittedGap
set_option maxHeartbeats 3600000
theorem actual_sewn_completed_omitted_gap_length {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
    (haSmall:∀i,a i<Lsmall.k i)(hPos:∀i,0<a i)
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (hY:IsOpen (physicalDomain U K))
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
    {X O W:Set ℂ}{P₀ T R F:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)
    (hX:IsOpen X)(hWo:IsOpen W)(hFd:DifferentiableOn ℂ F W)
    (e f:Option (Fin p))(Td:DifferentiableOn ℂ T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=F (P₀ z))
    {κ:Type}[Fintype κ](b:κ→Arc P h)(l r:κ→ℝ)(hBE:∀i,(b i).e=e)(hJ:∀i,Icc (l i) (r i)⊆(b i).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)(hε:0<ε)
    (hFar:∀i,∀w∈S (h (b i).e),w.re∈Icc (l i) (r i)→h (b i).e-δ<w.im→(b i).T w∈S (L.k (b i).f))
    (hMiddle:∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im)
    {ρ:ℂ→ℝ≥0∞}
    (hMetric:TargetLiftMetricControl P₀ R (h e) ε ((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)) ρ)
    (hOo:IsOpen O)(hSeeds:∀z∈O∩X,∃u∈S h₀,P₀ u=z∧T u∈S (min (ε*h e) (L.k e)))
    (γ:C(I,ℂ))(hγW:∀t:I,γ t∈W)(hγ0:γ 0∈O)(hγ:∀t:J,γ (toClosed t)∈X)
    (β:J→trimmed H L a)(hβ:Continuous β)(hProj:∀t,F (γ (toClosed t))=(β t:ℂ))
    (hEnd0:AtPositiveEnd (P:=P) a (F (γ 0)) e)(hEnd1:AtPositiveEnd (P:=P) a (F (γ 1)) f)
    (hNon:¬PTriv (pulledPath H L a (E:=E) β))
    (hNoSel:∀i,¬∃B:MarkedPath (Y:=physicalDomain U K) (b i),B.path=pulledPath H L a (E:=E) β)
    {g v:ℝ→ℂ}(hg:∀t:J,g t=γ (toClosed t))
    (hV:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1)):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  let η:C(I,ℂ):=⟨F∘γ,hFd.continuousOn.comp_continuous γ.continuous hγW⟩
  have hη(t:J):η (toClosed t)=(β t:ℂ):=hProj t
  obtain ⟨hStart,hStartSmall,hStartPull⟩:=actual_positive_trimmed_endpoint_neighborhood H L Lsmall a ha haSmall hPos hEi e hEnd0
  obtain ⟨hFinish,hFinishSmall,hFinishPull⟩:=actual_positive_trimmed_endpoint_neighborhood H L Lsmall a ha haSmall hPos hEi f hEnd1
  obtain ⟨O₁,hO₁,hη₀,hR₁⟩:=hStart
  obtain ⟨s,hs,hσ⟩:=actual_gap_start_near (g:=η) hO₁ hη₀
  have hST:∀t:J,(t:ℝ)<s→(β t:ℂ)∈P e '' S (L.k e):=fun t ht=>hR₁ _ ((hη t) ▸ hσ t ht)
  have hSP:∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε:=by
    intro ε hε
    obtain ⟨W,hWo,hη₀,hW⟩:=hStartPull ε hε
    obtain ⟨u,hu,hU⟩:=actual_gap_start_near (g:=η) hWo hη₀
    exact ⟨u,hu,fun t ht=>hW _ ((hη t) ▸ hU t ht)⟩
  obtain ⟨O₂,hO₂,hη₁,hR₂⟩:=hFinish
  obtain ⟨s₂,hs₂,hσ₂⟩:=actual_gap_finish_near (g:=η) hO₂ hη₁
  have hFT:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (L.k f):=
    ⟨s₂,hs₂,fun t ht=>hR₂ _ ((hη t) ▸ hσ₂ t ht)⟩
  obtain ⟨O₃,hO₃,hη₁',hR₃⟩:=hFinishSmall
  obtain ⟨s₃,hs₃,hσ₃⟩:=actual_gap_finish_near (g:=η) hO₃ hη₁'
  have hFS:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (Lsmall.k f):=
    ⟨s₃,hs₃,fun t ht=>hR₃ _ ((hη t) ▸ hσ₃ t ht)⟩
  have hFP:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε:=by
    intro ε hε
    obtain ⟨W,hWo,hη₁,hW⟩:=hFinishPull ε hε
    obtain ⟨u,hu,hU⟩:=actual_gap_finish_near (g:=η) hWo hη₁
    exact ⟨u,hu,fun t ht=>hW _ ((hη t) ▸ hU t ht)⟩
  obtain ⟨t₀,ht₀,ht₀',u,hu,hPu,hTu⟩:=actual_source_gap_low_seed hOo hSeeds γ hγ0 hγ hs
  let w:C(J,ℂ):=⟨fun t=>γ (toClosed t),γ.continuous.comp toClosed_cont⟩
  obtain ⟨z,t₁,ht₁,hZ,hZP,hZR,hZ0,hZ1,hC⟩:=
    GeneralMultibrot.ActualPrimitiveSourceMarkedGapLift.actual_source_based_gap_ends H L Lsmall a ha hEi hY hCompact A₀ hX e f Td Tm hRT hT
      b l r hBE hJ hδ hδL hδE hFar hMiddle w hγ β hβ hProj hNon hNoSel hs hST hSP
      t₀ ht₀ ht₀' u hu hPu (S_mono (min_le_right _ _) hTu) (hTu.2.trans_le (min_le_left _ _)).le
      hFT hFS hFP
  have hPath(t:J):P e (z t)=F (g t):=by rw [hZP,hg,hProj]
  have hPhys(t:J):g t=P₀ (R (z t)):=by rw [hg];exact hZR t
  have hFarC:-(z t₁).re/h e∈((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)):=
    ⟨-(z t₁).re,hC,rfl⟩
  have hGW:MapsTo g (Ioo (0:ℝ) 1) W:=fun t ht=>(hg ⟨t,ht⟩).symm ▸ hγW (toClosed ⟨t,ht⟩)
  exact actual_sewn_source_based_gap_unit_length (H.af e) hWo hFd hε.le hMetric hV hVc hGW z t₀ t₁ ht₁ hZ hPath hPhys hZ0 hZ1 hFarC


end GeneralMultibrot.ActualALSewnCompletedOmittedGap
