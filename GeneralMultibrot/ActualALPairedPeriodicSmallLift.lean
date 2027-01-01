/- The normalized model one-step periodic rank lift and
the geometric lift of the same previous paired vertical
are physically synchronized in the same genuine fine end.
The rank chooses a true periodic CHILD petal first. The
geometric path is then pulled through THAT fine marked
return sheet and has the exact same endpoint limits.
Reconstructed source awaiting kernel revalidation. -/
module
public import GeneralMultibrot.ActualALPeriodicRankStage
public import GeneralMultibrot.ActualALPairedInverseVertical
public import GeneralMultibrot.ActualALVerticalNearSide

@[expose] public section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualPeriodicLiftCrossingCount (old_cut_forward)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

structure PairedSmallLift {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (X:Set ℂ)(j:ℕ){p₀ q₀:ℂ}(rank geom:Path p₀ q₀) where
  i:Fin p
  x:ℂ
  z:ℂ
  rank':Path x z
  geom':Path x z
  petal:x∈(criticalIter d c)^[j] '' littleFill L
  coarse:x∈actualFlower L i
  fine:x∈fineIslands St (actualPeriodicHostIndex St i)
  rankMap:∀t:I,criticalIter d c (rank' t)=rank t
  geomMap:∀t:I,criticalIter d c (geom' t)=geom t
  simple:Injective geom'
  α:ProperIdealPath (A.h (some (actualPeriodicHostIndex St i))) 0
       (A.h (some (actualPeriodicHostIndex St i))) univ univ
  β:ProperIdealPath (A.h (some (actualPeriodicHostIndex St i))) 0
       (A.h (some (actualPeriodicHostIndex St i))) univ univ
  sameLow:α.path 0=β.path 0
  sameHigh:α.path 1=β.path 1
  rankPhys:∀t∈Ioo (0:I) 1,rank' t=A.P (some (actualPeriodicHostIndex St i)) (α.path t)
  geomPhys:∀t∈Ioo (0:I) 1,geom' t=A.P (some (actualPeriodicHostIndex St i)) (β.path t)
  cap:greenPotential d c z=H/(d:ℝ)
  capFree:z∉oldCuts d hd c X
  capLimit:Tendsto (A.P (some (actualPeriodicHostIndex St i)))
    (𝓝[S (A.h (some (actualPeriodicHostIndex St i)))] (α.path 1)) (𝓝 z)
  cuts:Finset I
  cutExact:∀t,t∈cuts↔rank' t∈oldCuts d hd c X

theorem actual_AL_paired_periodic_small_lift
    {d p q j:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)(hj:j<p*q){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){X:Set ℂ}(hX:BijOn (criticalIter d c) X X)(hcX:c∉X)
    (L:LittleReturn d c (p*q))(R:ReturnGeom L){a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hG:G.phaseMap=finePhase St)
    (O:OuterGreenMark hd c (H/(d:ℝ)) (A.P none) (A.h none))
    {r:Fin p}(α β:ProperIdealPath (B.h (some r)) 0 (B.h (some r)) univ univ)
    (hLow:α.path 0=β.path 0)(hHigh:α.path 1=β.path 1)
    {x z:ℂ}(rank geom:Path x z)(hP:x∈(criticalIter d c)^[j+1] '' littleFill L)
    (hx:x∈actualFlower L r)(hCut:x∉oldCuts d hd c X)(hz:greenPotential d c z=H)
    (hzCut:z∉oldCuts d hd c X)
    (hRank:∀t∈Ioo (0:I) 1,rank t=B.P (some r) (α.path t))
    (hGeom:∀t∈Ioo (0:I) 1,geom t=B.P (some r) (β.path t))(hSimple:Injective geom)
    (C:Finset I)(hC:∀t,t∈C↔rank t∈oldCuts d hd c X):
    ∃Q:PairedSmallLift St A B X j rank geom,Q.cuts.card≤C.card∧(j=0→d*Q.cuts.card≤C.card):=by
  have hHd:0<H/(d:ℝ):=div_pos hH (by exact_mod_cast (show 0<d by omega))
  have hzN:z≠c:=by
    intro he
    have hcF:c∈filledJuliaSet d c:=by
      have h0:0∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).1 hc
      have h:=preimage_filledJuliaSet hd c
      have hh:0∈(criticalIter d c)⁻¹'filledJuliaSet d c:=h.symm ▸ h0
      simpa [criticalIter_zero (by omega:d>0) c] using hh
    rw [he,greenPotential_zero_of_mem_filled hd hcF] at hz
    exact hH.ne' hz.symm
  obtain ⟨i,γ,C',hPetal,hCoarse,_,hRet,hC',hCount,hGain,E,hE,n,α',hα',hPhys⟩:=
    actual_AL_stage_periodic_rank_lift hd hp hq hj hc hX hcX L R St A B G hG α
      rank.toContinuousMap (by simpa using hP) (by simpa using hx) hRank (by simpa using hzN)
      (by simpa using hCut) C hC
  let u:=actualPeriodicHostIndex St i
  let x':=γ 0
  let z':=γ 1
  let rank':Path x' z':=⟨γ,rfl,rfl⟩
  have hxFine:x'∈fineIslands St u:=actual_AL_coarse_in_periodic_host St i hCoarse
  have hzMap:criticalIter d c z'=z:=by simpa [z'] using hRet 1
  have hzG:greenPotential d c z'=H/(d:ℝ):=by
    have h:=greenPotential_iterate d hd c z' 1
    simp only [iterate_one,pow_one,hzMap,hz] at h
    exact (eq_div_iff (by exact_mod_cast (show d≠0 by omega))).2 (by linarith)
  have hzFree:z'∉oldCuts d hd c X:=by
    intro he
    exact hzCut (hzMap ▸ old_cut_forward hd hc hX.mapsTo he)
  let Y:=stageZ St
  have hYo:IsOpen Y:=St.fineHoles.openU.sdiff (isCompact_iUnion St.fineCompact).isClosed
  have hYb:IsBounded Y:=St.fineBound.subset diff_subset
  have hYU:Y⊆{z|greenPotential d c z<H/(d:ℝ)}:=diff_subset
  let E':=shiftedMarkedCoverIso (B.S.af (some r)) E n
  obtain ⟨β',geom',hNear,hFar,_,hGeom',hFGeom,hI,_,hCap⟩:=
    actual_AL_paired_inverse_vertical hd hc hHd hYo hYb hYU (St.fineCompact u) A.S
      (by simp:some u≠none) rfl O E' α β α' hLow hHigh hα'
      rank' geom (fun t ht=>(hPhys t ht).symm) (fun t ht=>(hGeom t ht).symm) hzG hSimple
  let Q:PairedSmallLift St A B X j rank geom:=
    ⟨i,x',z',rank',geom',hPetal,hCoarse,hxFine,hRet,hFGeom,hI,α',β',hNear.symm,hFar.symm,
      fun t ht=>(hPhys t ht).symm,hGeom',hzG,hzFree,hCap,C',hC'⟩
  exact ⟨Q,hCount,hGain⟩

end GeneralMultibrot.ActualALMeasuredSelection
