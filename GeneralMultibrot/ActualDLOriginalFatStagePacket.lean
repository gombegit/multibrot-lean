/-
Original-plane DL prior geometry after an arbitrary genuine
physical prefix. Two consecutive actual satellite Stages give
the literal earlier and current little fills and both physical
dividers. Normalize the earlier little return using the true
old attachment ray (angle zero in its model), then construct
one common normalized child Level and all positive-residue
physical fat chains. No assumption that the original tower
starts at period one or that a global physical projection is
injective. Source-only recovery pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualDLReferenceCommonContexts
public import GeneralMultibrot.ActualDLContextFatBundle
public import GeneralMultibrot.ActualDLStageMarkedReturn
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLStageMarkedReturn GeneralMultibrot.ActualDLContextFromChildLevel
open GeneralMultibrot.ActualDLRelativeModelLevel GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLFullNormalizedParentChart
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000

structure OriginalFatStagePacket {d p q:ℕ}{hd:2≤d}{c:ℂ}
    (O:MarkedReturnData d p c)(N:MarkedReturnData d (p*q) c) where
  a:ℂ
  ha:a∈RepellingInfinite d
  P:MarkedReturnData d p c
  Pfill:littleFill P.L=littleFill O.L
  J:ℂ≃ₜℂ
  J0:J 0=0
  conj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)
  img:J ''littleFill P.L=filledJuliaSet d a
  oldy:ℂ
  oldPeriod:ℕ
  oldPer:ExactPeriodicPoint d c oldy oldPeriod
  oldSmaller:oldPeriod<p
  y:ℂ
  per:ExactPeriodicPoint d c y p
  multiplier:cycleMultiplier d c y p≠0
  xA:ℝ
  xB:ℝ
  level:Level (n:=p*q) hd c y xA xB (criticalIter d c ''littleFill N.L)
  phaseFixed:(phaseAngle xA)^(d^(p*q))=phaseAngle xA
  phaseMinimal:∀n:ℕ,0<n→(phaseAngle xA)^(d^n)=phaseAngle xA→p*q≤n
  β:ℂ
  α:ℂ
  βeq:β=J ((criticalIter d c)^[p-1] oldy)
  αeq:α=J ((criticalIter d c)^[p-1] y)
  βfix:criticalIter d a β=β
  αfix:criticalIter d a α=α
  βray:(0:ℝ)∈landingAngles d hd a β
  βneq:β≠α
  L:MarkedReturnData d q a
  Limg:J ''littleFill N.L=littleFill L.L
  modelA:ℝ
  modelB:ℝ
  modelLevel:Level (n:=q) hd a α modelA modelB (criticalIter d a ''littleFill L.L)
  modelPhaseFixed:(phaseAngle modelA)^(d^q)=phaseAngle modelA
  modelPhaseMinimal:∀n:ℕ,0<n→(phaseAngle modelA)^(d^n)=phaseAngle modelA→q≤n
  C:Fin p→Context d p q hd c a
  ctx:∀i,(C i).P=P∧(C i).J=J∧(C i).b=(criticalIter d c)^[p-1] y∧(C i).i=i
  material:∀i,(C i).K=(criticalIter d c)^[i.val+1] ''littleFill O.L
  βphysical:∀i,(C i).H.symm β=(criticalIter d c)^[i.val] oldy
  fat:∀i,FatBundle (y:=y) (C i) N L β

/-- The exact preceding physical critical-value divider
provides the true zero-ray normalization of the current
parent. The current divider is a different periodic point,
because the two actual minimal periods differ. -/
theorem actual_original_fat_stage_packet {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d):
    Nonempty (OriginalFatStagePacket (hd:=hd) Gp.R Gn.R):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let q₀:=T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let q:=T.q (j+2)
  let f:=criticalIter d c
  let S₀:=(T.stage (j+1)).S
  let S₁:=(T.stage (j+2)).S
  have hp:0<p:=Gn.per.1
  have hq:2≤q:=S₁.q_ge
  have hq₀:2≤q₀:=S₀.q_ge
  have hn:0<n:=Gp.per.1
  have hpEq:p=n*q₀:=rfl
  have hnp:n<p:=by rw [hpEq];nlinarith
  obtain ⟨Pold,x,hPold,hXper,hXrep,⟨X⟩⟩:=actual_DL_stage_marked_return S₀ hE S₀.aInCopy hc S₀.a_ne_root
  obtain ⟨Pnew,y,hPnew,hYper,hYrep,⟨Y⟩⟩:=actual_DL_stage_marked_return S₁ hE S₁.aInCopy hc S₁.a_ne_root
  have hOldEq:littleFill Pold.L=littleFill Gp.R.L:=hPold.trans Gp.fill.symm
  have hNewEq:littleFill Pnew.L=littleFill Gn.R.L:=hPnew.trans Gn.fill.symm
  let G:Level (n:=p*q) hd c y S₁.A S₁.B (f ''littleFill Gn.R.L):=by
    rw [←hNewEq]
    exact Y
  have hOldX:x∈f ''littleFill Gp.R.L:=hOldEq ▸ X.oldPoint
  have hOldFix:f^[p] x=x:=by
    rw [hpEq]
    rw [iterate_mul]
    exact (show IsFixedPt (f^[n]) x from hXper.periodic.2).iterate q₀
  let βp:=f^[p-1] x
  have hβf:f βp=x:=by
    dsimp[βp]
    rw [←iterate_succ_apply' f (p-1),show (p-1).succ=p by omega]
    exact hOldFix
  have hβK:βp∈littleFill Gp.R.L:=by
    have he:=GeneralMultibrot.ActualRawPhaseCapture.actual_first_phase_fill_full_preimage hd hp Gp.R.L Gp.R.component Gp.R.zero
    exact he ▸ (show βp∈f⁻¹'(f ''littleFill Gp.R.L) from by
      change f βp∈f ''littleFill Gp.R.L
      rw [hβf]
      exact hOldX)
  let βA:ℝ:=(d:ℝ)^(p-1)*S₀.A
  have hβA:βA∈landingAngles d hd c βp:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands hd hc.1 X.gap.1
  have hPhase:phaseAngle βA=(phaseAngle S₀.A)^(d^(p-1)):=by
    dsimp[βA]
    rw [show (d:ℝ)^(p-1)=((d^(p-1):ℕ):ℝ) by simp,phaseAngle_pow]
  have hOldPhase:(phaseAngle S₀.A)^(d^p)=phaseAngle S₀.A:=by
    rw [hpEq]
    exact S₀.AP
  have hβAP:(phaseAngle βA)^(d^p)=phaseAngle βA:=by
    rw [hPhase,←pow_mul,Nat.mul_comm (d^(p-1)) (d^p),pow_mul,hOldPhase]
  obtain ⟨P,a,J,slope,hP,ha,hJ0,hConj,hImg,hSlopeNe,hSlope,hβ0,hβfix⟩:=
    actual_full_beta_normalized_parent_chart hd hp hc Gp.R hβK hβA hβAP
  have hSub:littleFill Gn.R.L⊆littleFill P.L:=by
    rw[hP,Gn.fill]
    apply subset_trans (b:=sourceZero T (j+1)) _ Gp.fill.symm.subset
    exact actual_arbitrary_base_zero_nested hE T (Nat.le_succ (j+1))
  let β:=J βp
  let αp:=f^[p-1] y
  let α:=J αp
  have hαf:f αp=y:=by
    dsimp[αp]
    rw [←iterate_succ_apply' f (p-1),show (p-1).succ=p by omega]
    exact hYper.periodic.2
  have hαK:αp∈littleFill Gn.R.L:=by
    have he:=GeneralMultibrot.ActualRawPhaseCapture.actual_first_phase_fill_full_preimage hd G.pos Gn.R.L Gn.R.component Gn.R.zero
    exact he ▸ (show αp∈f⁻¹'(f ''littleFill Gn.R.L) from by
      change f αp∈f ''littleFill Gn.R.L
      rw [hαf]
      exact G.oldPoint)
  have hβne:β≠α:=by
    intro h
    have hxy:x=y:=hβf.symm.trans ((congrArg f (J.injective h)).trans hαf)
    have hPer:=hXper.2.symm.trans ((congrArg (Function.minimalPeriod f) hxy).trans hYper.2)
    exact (ne_of_lt hnp) hPer
  have hαfix:criticalIter d a α=α:=by
    rw [show α=J αp from rfl,←hConj _ (littleFill_subset_U P.L (hSub hαK))]
    exact congrArg J (exact_periodic_shift hYper (p-1)).periodic.2
  have hMu:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hYrep).ne')
  obtain ⟨u,v,L,hLU,hLC,hLB,hLF,hSkip,hL0,hLImg,⟨Lg⟩,hLP,hLM,_⟩:=
    actual_relative_model_level hd hp hq hc ha P Gn.R hSub J hJ0 hConj hImg G hYper S₁.AP S₁.AM
  let LM:MarkedReturnData d q a:=⟨L,hLU,hLC,hLB,hLF,hSkip,hL0⟩
  have hCs(k:Fin p):∃C:Context d p q hd c a,C.P=P∧C.J=J∧C.b=αp∧C.i=k:=
    actual_physical_mark_context_from_child_level hd hp hq hc ha P Gn.R hSub J hJ0 hConj hImg G hYper
      S₁.AP S₁.AM hSlopeNe hSlope k
  choose C hC using hCs
  have hMaterial(k:Fin p):(C k).K=f^[k.val+1] ''littleFill Gp.R.L:=by
    simp [Context.K,(hC k).1,(hC k).2.2.2,hP,f] <;> rfl
  have hBeta(k:Fin p):(C k).H.symm β=f^[k.val] x:=by
    have hPβ:βp∈littleFill (C k).P.L:=by rw [(hC k).1,hP];exact hβK
    have hk:f^[k.val] x∈(C k).K:=by
      rw [Context.K,(hC k).2.2.2]
      exact ⟨βp,hPβ,by change f^[k.val+1] βp=f^[k.val] x;rw [iterate_succ_apply,hβf]⟩
    apply (C k).H.injective
    rw [(C k).H.apply_symm_apply,(C k).eq ((C k).Ksub hk),(hC k).2.1,(hC k).2.2.2]
    change J βp=J (f^[p-k.val-1] (f^[k.val] x))
    rw [←hβf,←iterate_succ_apply,←iterate_add_apply,show p-k.val-1+(k.val+1)=p by have:=k.isLt;omega]
    apply congrArg J
    change βp=f^[p] (f^[p-1] x)
    rw [←iterate_add_apply, Nat.add_comm, iterate_add_apply,hOldFix]
  have hFat(k:Fin p):Nonempty (FatBundle (y:=y) (C k) Gn.R LM β):=by
    have hCsub:littleFill Gn.R.L⊆littleFill (C k).P.L:=by rw [(hC k).1];exact hSub
    have hL:(C k).J '' littleFill Gn.R.L=littleFill LM.L:=by rw [(hC k).2.1];exact hLImg.symm
    have he:(C k).J (C k).b=α:=by rw [(hC k).2.1,(hC k).2.2.1]
    exact actual_context_fat_bundle (U:=u) (V:=v) (C k) hq ha Gn.R hCsub LM hL G hYper hMu S₁.AP
      (by rw[he];exact Lg) (by rw[he];exact hαfix) hβfix hβ0 (by rw[he];exact hβne) hLP hLM
  exact ⟨⟨a,ha,P,hP,J,hJ0,hConj,hImg,x,n,hXper,hnp,y,hYper,hMu,S₁.A,S₁.B,G,S₁.AP,S₁.AM,
    β,α,rfl,rfl,hβfix,hαfix,hβ0,hβne,LM,hLImg.symm,u,v,Lg,hLP,hLM,C,hC,hMaterial,hBeta,
      fun k=>Classical.choice (hFat k)⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
