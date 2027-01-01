/- Actual periodic rank lift through the SAME one-step marked
Stage registry. The physical rank reduction chooses a genuine
periodic CHILD petal, not a presumed full periodic inverse of
the coarser critical bouquet. The chosen physical path then
pins its genuine fine strip sheet by a true low point.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPhysicalRankLiftPin
public import GeneralMultibrot.ActualALStageFixedEndSplice
public import GeneralMultibrot.ActualALPeriodicVerticalStep
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualALPeriodicVerticalStep
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4500000

/-- Each physical true child petal belongs to the named coarse
bouquet of its one-step residue. Includes the critical-zero
petal via exact surjective first return. -/
theorem actual_AL_periodic_petal_in_coarse {d p q j:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    (hj:j<p*q){c:ℂ}(L:LittleReturn d c (p*q))(R:ReturnGeom L):
    ∃i:Fin p,(criticalIter d c)^[j] '' littleFill L⊆actualFlower L i:=by
  let t:=if j=0 then p*q else j
  have ht:0<t:=by dsimp [t];split_ifs with h;exact Nat.mul_pos hp hq;omega
  have ht':t≤p*q:=by dsimp[t];split_ifs <;> omega
  let i:Fin p:=⟨(t-1)%p,Nat.mod_lt _ hp⟩
  let a:Nat:=(t-1)/p
  have ha:a<q:=by
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.mul_comm q p]
    omega
  let u:Fin q:=⟨a,ha⟩
  have he:u.val*p+i.val+1=t:=by
    change ((t-1)/p)*p+(t-1)%p+1=t
    have hm:=Nat.mod_add_div (t-1) p
    rw [Nat.mul_comm p ((t-1)/p)] at hm
    omega
  have hImage:(criticalIter d c)^[j] '' littleFill L=(criticalIter d c)^[t] '' littleFill L:=by
    by_cases hz:j=0
    · subst j
      rw [show t=p*q by simp[t],actual_little_phase_image_mod hd L R.Ueq R.Vconn R.Vbounded R.zero (p*q),
        Nat.mod_self]
    · rw [show t=j by simp[t,hz]]
  exact ⟨i,by rw [hImage,←he];exact subset_iUnion (fun v:Fin q=>(criticalIter d c)^[v.val*p+i.val+1] '' littleFill L) u⟩

/-- The coarse periodic bouquet is contained in its true
periodic host in the full fine palette. Only this inclusion is
needed here, NOT a false critical bouquet inverse equality. -/
theorem actual_AL_coarse_in_periodic_host {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}
    {a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)(i:Fin p):
    actualFlower L i⊆fineIslands St (actualPeriodicHostIndex St i):=by
  by_cases he:i=i₀
  · subst i
    rw [actual_critical_periodic_host_index St]
    change actualFlower L i₀⊆fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (St.enum (St.enum.symm none))
    erw [St.enum.apply_symm_apply]
    exact actual_flower_forward_rotate L i₀
  · rw [actual_noncritical_periodic_host_actual_eq St i he]

/-- Actual physical rank choice and its pinned marked proper
lift. The count divides by d at exactly the child critical
phase j=0, and never increases in any positive child phase.
The target coarse index is forced by the actual petal image,
even in the critical enlarged fine component. -/
theorem actual_AL_stage_periodic_rank_lift
    {d p q j:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)(hj:j<p*q){c:ℂ}
    (hc:c∈multibrotSet d){H:ℝ}{X:Set ℂ}
    (hX:BijOn (criticalIter d c) X X)(hcX:c∉X)
    (L:LittleReturn d c (p*q))(R:ReturnGeom L){a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hG:G.phaseMap=finePhase St)
    {r:Fin p}{J K:Set ℝ}(α:ProperIdealPath (B.h (some r)) 0 (B.h (some r)) J K)
    (γ:C(I,ℂ))
    (hγ0:γ 0∈(criticalIter d c)^[j+1] '' littleFill L)
    (hγC:γ 0∈actualFlower L r)
    (hγ:∀t∈Ioo (0:I) 1,γ t=B.P (some r) (α.path t))
    (hγ1:γ 1≠c)(hCut:γ 0∉oldCuts d hd c X)
    (C:Finset I)(hC:∀t,t∈C↔γ t∈oldCuts d hd c X):
    ∃i:Fin p,∃γ':C(I,ℂ),∃C':Finset I,
      γ' 0∈(criticalIter d c)^[j] '' littleFill L∧
      γ' 0∈actualFlower L i∧
      (Injective γ→Injective γ')∧(∀t,criticalIter d c (γ' t)=γ t)∧
      (∀t,t∈C'↔γ' t∈oldCuts d hd c X)∧C'.card≤C.card∧(j=0→d*C'.card≤C.card)∧
      ∃E:MarkedCoverIso (A.P (some (actualPeriodicHostIndex St i))) (B.P (some r))
         (criticalIter d c) (A.h (some (actualPeriodicHostIndex St i))) (B.h (some r)),
      HEq E (G.cover (actualPeriodicHostIndex St i))∧
      ∃n:ℤ,∃β:ProperIdealPath (A.h (some (actualPeriodicHostIndex St i))) 0
         (A.h (some (actualPeriodicHostIndex St i))) univ univ,
        (∀t∈Ioo (0:I) 1,β.path t=(shiftedMarkedCoverIso (B.S.af (some r)) E n).R (α.path t))∧
        ∀t∈Ioo (0:I) 1,A.P (some (actualPeriodicHostIndex St i)) (β.path t)=γ' t:=by
  let f:=criticalIter d c
  have hcC:c∈stagePeriodic L:=by
    refine mem_iUnion.2 ⟨⟨0,hp⟩,mem_iUnion.2 ⟨⟨0,hq⟩,0,R.zero,?_⟩⟩
    simp [f,criticalIter_zero (by omega:d>0) c]
  have hOut:∀t∈Ioo (0:I) 1,γ t∈stageY L H:=by
    intro t ht;rw [hγ t ht];exact (B.S.af (some r)).maps (α.interior t ht)
  have hNZ:∀t:I,0<t→γ t≠c:=by
    intro t ht
    by_cases h:t=1
    · rwa [h]
    · have hz:=hOut t ⟨ht,lt_of_le_of_ne t.2.2 h⟩
      intro he
      exact hz.2 (he.symm ▸ hcC)
  obtain ⟨γ',hF,hP,hI,C',hC',hMono,hDivide⟩:=
    actual_periodic_petal_lift_crossings hd (Nat.mul_pos hp hq) hj hc L R hX hcX γ hNZ hγ0 hCut C hC
  obtain ⟨i,hPetal⟩:=actual_AL_periodic_petal_in_coarse hd hp hq hj L R
  have hCoarse:γ' 0∈actualFlower L i:=hPetal hP
  let u:=actualPeriodicHostIndex St i
  have hP0:γ' 0∈fineIslands St u:=actual_AL_coarse_in_periodic_host St i hCoarse
  have hTar:γ 0∈actualFlower L (finRotate p i):=hF 0 ▸ actual_flower_forward_rotate L i hCoarse
  have hEq:finRotate p i=r:=by
    by_contra he
    exact disjoint_left.1 (St.oldHoles.disj _ _ he) hTar hγC
  have hPhase:G.phaseMap u=r:=by rw [hG,actual_periodic_host_phase St i,hEq]
  let E:MarkedCoverIso (A.P (some u)) (B.P (some r)) f (A.h (some u)) (B.h (some r)):=
    hPhase ▸ G.cover u
  have hE:HEq E (G.cover u):=by dsimp [E];cases hPhase;rfl
  have hIn:∀t∈Ioo (0:I) 1,γ' t∈stageZ St:=by
    intro t ht
    change γ' t∈physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)
    apply St.exactPreimage.ge
    change f (γ' t)∈stageY L H
    rw [show f (γ' t)=γ t from hF t]
    exact hOut t ht
  obtain ⟨n,β,hβ,hProj⟩:=actual_AL_pin_physical_rank_lift (A.Uend u) (B.S.af (some r)) E St.maps St.cover
    α γ' hP0 hIn (fun t ht=>(hF t).trans (hγ t ht))
  exact ⟨i,γ',C',hP,hCoarse,hI,hF,hC',hMono,hDivide,E,hE,n,β,hβ,hProj⟩

end GeneralMultibrot.ActualALMeasuredSelection
