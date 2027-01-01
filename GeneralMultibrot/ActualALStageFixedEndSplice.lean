/- Actual specialisation of the full AL6.3 contact/no-contact
splice to one true Phase-A stage. The source and target end
systems are the SAME calibrated physical systems as the
invariant class registry. The only remaining choices are true
oriented class representatives, not arbitrary contact geometry.
Reconstructed exact source, awaiting a fresh kernel check. -/
module
public import GeneralMultibrot.ActualALStageAvoidanceGeometry
public import GeneralMultibrot.ActualALInvariantClassAvoidanceOnce
public import GeneralMultibrot.ActualALPhysicalInvariantTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALGapRegistrySelection GeneralMultibrot.ActualALAllContactSplice
open GeneralMultibrot.ActualALInvariantClassAvoidanceOnce GeneralMultibrot.ActualALAllLiteralGapChoices
open GeneralMultibrot.ActualALPhysicalInvariantTransport GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5000000

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
variable {St:StageStep hd c H L a i₀}
variable {A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)}
variable {B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)} {η:ℝ→ℂ}

/-- A true calibrated one-step marked registry on the physical
Stage, with exact analytic coordinates from the same A and B. -/
abbrev StagePhysicalRegistry (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)) :=
  Registry hd c (Y:=stageZ St) (Y':=stageY L H)
    (K:=fineIslands St) (M:=fineMarkSet St) (K':=actualFlower L) (M':=coarseMarkSet St)
    (fun i=>A.P (some i)) (fun i=>B.P (some i)) (fun i=>A.h (some i)) (fun i=>B.h (some i))
    A.refl B.refl (criticalIter d c)

/-- Construct the actual host for ANY occupied marked interval of
the chosen true registry, with no separate geometric side choices. -/
theorem StageAvoidanceGeometry.marked_host (V:StageAvoidanceGeometry St A B η)
    (G:StagePhysicalRegistry St A B)(hTwo:∀j,2≤G.targetNum j)
    {b:ℕ}{j:Fin p}{u:Fin b}{n:ℤ}{x:ℝ}
    (hx:x∈Ioo (paddedLo G.targetNum G.targetR j u+n) (paddedHi G.targetNum G.targetR j u+n)):
    ∃T:Host hd c (stageY L H) (stageZ St) (stagePeriodic L) (stageAvoid L H η)
      (fineIslands St) (fineMarkSet St) V.W A.φ A.θ
      (fun i=>A.P (some i)) (fun i=>A.h (some i)) A.refl
      (actualPeriodicHostIndex St j) (B.P (some j)) (B.h (some j)),
      T.E.K=actualFlower L j∧T.E.M=coarseMarkSet St j∧T.E.θ=B.θ j∧HEq T.E.RC (B.refl j)∧
      T.lo=paddedLo G.targetNum G.targetR j u+n∧T.hi=paddedHi G.targetNum G.targetR j u+n:=by
  have hC:=actual_padded_interval_consecutive G.targetNum G.targetR G.targetLt G.targetPer G.allTargetMarks hx
  have hOrd:paddedLo G.targetNum G.targetR j u<paddedHi G.targetNum G.targetR j u:=by linarith [hx.1,hx.2]
  have hShort:=actual_AL_active_side_short G.targetNum G.targetR G.targetLt G.targetPer (hTwo j) u n hOrd
  exact V.host j _ _ hC.1 hC.2.1 hC.2.2.symm (lt_trans hx.1 hx.2) hShort

/-- Fixed near and far proper-coordinate splice for the actual
periodic host endpoints. The gap choices are deduced from the
literal invariant relation and the same marked systems, including
all contacts with the nonidentity critical fans. -/
theorem actual_AL_stage_fixed_end_splice (hc:c∈multibrotSet d)
    (V:StageAvoidanceGeometry St A B η)(G:StagePhysicalRegistry St A B)
    {bs bt:ℕ}(hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)
    (F:Finset (IntrinsicClass (fun j=>B.P (some j)) (fun j=>B.h (some j)) bt))
    (hRefs:∀x∈F,∃δ:C(I,ℂ),actualIntrinsicPathRep (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR) x δ∧
      δ 0∉stageCoarseCusps St∧δ 1∉stageCoarseCusps St∧
      ∀t∈Ioo (0:I) 1,δ t∉(criticalIter d c) '' (η '' Icc 0 1))
    {j j':Fin p}
    (E₀:Host hd c (stageY L H) (stageZ St) (stagePeriodic L) (stageAvoid L H η)
      (fineIslands St) (fineMarkSet St) V.W A.φ A.θ
      (fun i=>A.P (some i)) (fun i=>A.h (some i)) A.refl
      (actualPeriodicHostIndex St j) (B.P (some j)) (B.h (some j)))
    (E₁:Host hd c (stageY L H) (stageZ St) (stagePeriodic L) (stageAvoid L H η)
      (fineIslands St) (fineMarkSet St) V.W A.φ A.θ
      (fun i=>A.P (some i)) (fun i=>A.h (some i)) A.refl
      (actualPeriodicHostIndex St j') (B.P (some j')) (B.h (some j')))
    (hK0:E₀.E.K=actualFlower L j)
    {T T':ℂ→ℂ}{e f:ℝ}
    (Lt:Lift (B.P (some j)) (B.P (some j')) (B.h (some j)) (B.h (some j')) T T')
    {J K J' K':Set ℝ}(hJ:Convex ℝ J)(hK:Convex ℝ K)
    (α:ProperIdealPath (B.h (some j)) 0 e J K)(β:ProperIdealPath (B.h (some j')) 0 f J' K')
    (hβ:∀s∈Ioo (0:I) 1,T (α.path s)=β.path (unitInterval.symm s))
    (h₀:(α.path 0).re∈Ioo E₀.lo E₀.hi)(h₁:(β.path 0).re∈Ioo E₁.lo E₁.hi)
    (hNearSet:Ioo E₀.lo E₀.hi⊆J)
    (hFarSet:∀y∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=e∧
      Tendsto T' (𝓝[S (B.h (some j'))] (y:ℂ)) (𝓝 z))
    (γ:C(I,ℂ))(hγ:∀t,γ t∈{z|greenPotential d c z<H/(d:ℝ)})
    (hPhys:∀t∈Ioo (0:I) 1,B.P (some j) (α.path t)=γ t)
    (hpK:γ 0∈E₀.E.K)(hqK:γ 1∈E₁.E.K)
    (hOut:∀t∈Ioo (0:I) 1,γ t∉stagePeriodic L)(hNo:∀t:I,γ t∉stageFineCusps St)
    (hSame:e=0→actualRealRayMarks hd c E₁.E.M E₁.E.RC=actualRealRayMarks hd c E₀.E.M E₀.E.RC)
    (hKind:e=0→T=id)
    (hEssential:e=0→¬((E₀.lo=E₁.lo∧E₀.hi=E₁.hi)∨E₀.hi=E₁.lo∨E₁.hi=E₀.lo))
    (hRealizes:∀st∈actualContactGaps (γ ⁻¹'stageFine St),
      actualTrivialOrHopRep (P:=fun i=>A.P (some i)) (h:=fun i=>A.h (some i)) (b:=bs)
        (paddedLo G.num G.r) (paddedHi G.num G.r) (literalGap γ st)∨
      ∃x∈F,actualIntrinsicPathRep (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR) x
        (physicalMappedPath (F:=criticalIter d c) (U:={z|greenPotential d c z<H/(d:ℝ)})
          (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
          (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t)))):
    ∃δ:ProperIdealPath (B.h (some j)) 0 e J K,
      ∀t∈Ioo (0:I) 1,B.P (some j) (δ.path t)∈stageAvoid L H η:=by
  have hm:∀i,fineMarkSet St i⊆fineIslands St i:=fun i=>inter_subset_left
  have hMsub:∀i,fineMarkSet St i⊆stageFineCusps St:=fun i=>subset_iUnion _ i
  have hMtar:∀i,MapsTo (criticalIter d c) (fineMarkSet St i) (stageCoarseCusps St):=
    fun i z hz=>mem_iUnion.2 ⟨finePhase St i,hz.2⟩
  have hZA:∀i,stageZ St⊆(fineIslands St i)ᶜ:=
    fun i z hz hzi=>hz.2 (mem_iUnion.2 ⟨i,hzi⟩)
  have hChoice:=actual_AL_all_literal_gap_choices hd hc G St.fineHoles.openDomain
    (Obst:=stageFine St) (V:={z|greenPotential d c z<H/(d:ℝ)}) rfl rfl A.ext St.fineGlobal hm hMsub
    hBound hNum F γ hγ hNo hRealizes hRefs
  let γp:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hTrace:fineIslands St (actualPeriodicHostIndex St j)∩stagePeriodic L⊆E₀.E.K:=by
    simpa only [V.trace,hK0] using (subset_rfl : actualFlower L j⊆actualFlower L j)
  obtain ⟨δ,hδ,_⟩:=actual_AL_invariant_class_avoidance_once hd hc G.HS A.Uend A.refl A.ext
    St.fineCompact (fun i j hn=>St.fineHoles.disj _ _ hn) St.fineGlobal hZA
    G.num G.r G.lt G.per G.allMarks V.openAvoid V.openY V.geo hMsub hMtar V.safe
    E₀ E₁ Lt hJ hK α β hβ h₀ h₁ hNearSet hFarSet γp hPhys hpK hqK hOut hNo
    V.exactFine V.extraContact V.closedG V.extraAvoid hTrace hSame hKind hEssential hChoice
  exact ⟨δ,hδ⟩

end GeneralMultibrot.ActualALMeasuredSelection
