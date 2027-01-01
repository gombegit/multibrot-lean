/- Actual same gate comparison of the rank-zero reference
with the literal standard radial line of the true old cell.
The avoiding geometric representative belongs to the same
whole proper Arc as its reference (same upper ideal mark),
so the verified actual CutCell proper homotopy identifies
its whole Arc with the actual standard line, not just a
shared endpoint or approximately matching angle.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALAllGateInheritedReferences
public import GeneralMultibrot.ActualALStandardCompletedRadial
public import GeneralMultibrot.ActualALVerticalArcProper
public import GeneralMultibrot.ActualALGlobalGateArcEqv
public import GeneralMultibrot.ActualPhaseAStarDiskSetup

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualALGlobalGateArcEqv GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4300000

theorem actual_AL_reference_in_own_old_cell {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    {a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B){Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}{j:ℕ}
    (Q:PrescribedGatePair St A B G X Bad δ j):
    ∀t∈Ioo (0:I) 1,Q.ref t∈cell d hd c X H (S₀.sample Q.i) \ actualFlower L Q.i:=by
  let Ω:=cell d hd c X H (S₀.sample Q.i)
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold L O R S₀ N hSub
  have hKΩ:actualFlower L Q.i⊆Ω:=(hGeo Q.i).2.2.2.2.2.2
  let D:Set I:=Iio 1
  have hConn:IsPreconnected (Q.ref '' D):=(isPreconnected_Iio).image _ Q.ref.continuous.continuousOn
  have hx:Q.x∈Q.ref '' D:=⟨0,zero_lt_one,Q.ref.source⟩
  have hXΩ:Q.x∈Ω:=hKΩ Q.coarse
  have hSubD:Q.ref '' D⊆(truncatedCuts d hd c X H)ᶜ:=by
    rintro _ ⟨t,ht,rfl⟩ he
    rcases he with h|h
    · exact Q.cutFree _ h
    · change H ≤ greenPotential d c (Q.ref t) at h
      by_cases he:t=0
      · rw [he,Q.ref.source,greenPotential_zero_of_mem_filled hd (St.oldGlobal Q.i Q.coarse)] at h
        exact hH.not_ge h
      · have ht':t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm he),ht⟩
        have hz:Q.ref t∈stageY L H:=by rw [Q.refPhys t ht'];exact (B.S.af (some Q.i)).maps (Q.α.interior t ht')
        exact (show greenPotential d c (Q.ref t) < H from hz.1).not_ge h
  have hRange:Q.ref '' D⊆Ω:=by
    have h:=hConn.subset_connectedComponentIn hx hSubD
    rwa [←connectedComponentIn_eq hXΩ] at h
  intro t ht
  exact ⟨hRange ⟨t,ht.2,rfl⟩,fun he=>by
    rw [Q.refPhys t ht] at he
    exact ((B.S.af (some Q.i)).maps (Q.α.interior t ht)).2 (mem_iUnion.2 ⟨Q.i,he⟩)⟩

theorem actual_AL_standard_gate_arc_comparison {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    {a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(OB:OuterGreenMark hd c H (B.P none) (B.h none))
    (C:∀i:Fin p,CutCell hd c X (cell d hd c X H (S₀.sample i)) (actualFlower L i) H)
    {Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}{j:ℕ}(Q:PrescribedGatePair St A B G X Bad δ j)
    (k:Fin (C Q.i).m){θ:ℝ}(hθ:θ∈Ioo ((C Q.i).gate k).1.1 ((C Q.i).gate k).1.2)
    (hQz:Q.z=physicalStrip hd c (H,θ)):
    ∃D E:Arc B.P B.h,D.e=some Q.i∧D.f=none∧E.e=some Q.i∧E.f=none∧D.Eqv E∧
      ∃α:ProperIdealPath (B.h D.e) 0 (B.h D.e) univ D.J,
      ∃β:ProperIdealPath (B.h E.e) 0 (B.h E.e) univ E.J,
      ∃γ:Path ((C Q.i).lower k) ((C Q.i).Q ((C Q.i).r k)),
      Injective γ∧
      γ '' Ioo (0:I) 1=(C Q.i).R '' cutStrip (C Q.i).h ((C Q.i).r k)∧
      (∀t∈Ioo (0:I) 1,B.P D.e (α.path t)=γ t)∧
      (∀t∈Ioo (0:I) 1,B.P E.e (β.path t)=Q.geom t):=by
  let i:=Q.i
  let K:=actualFlower L i
  let Ω:=cell d hd c X H (S₀.sample i)
  let T:=C i
  let Y:=stageY L H
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold L O R S₀ N hSub
  have hKΩ:K⊆Ω:=(hGeo i).2.2.2.2.2.2
  have hΩY:(Ω \ K)⊆Y:=by
    intro z hz
    have hZ:=connectedComponentIn_subset _ _ hz.1
    refine ⟨show greenPotential d c z < H from lt_of_not_ge (fun h=>hZ (Or.inr h)),?_⟩
    intro he
    obtain ⟨l,hl⟩:=mem_iUnion.mp he
    by_cases h:l=i
    · subst l; exact hz.2 hl
    · exact disjoint_left.1 (S₀.disjoint h) ((hGeo l).2.2.2.2.2.2 hl) hz.1
  have hKY:Disjoint K Y:=disjoint_left.2 (fun z hz hy=>hy.2 (mem_iUnion.2 ⟨i,hz⟩))
  have hY:IsOpen Y:=St.oldHoles.openDomain
  have hYH:Y⊆{z:ℂ|greenPotential d c z<H}:=diff_subset
  have hQ:greenPotential d c (T.Q (T.r k))=H:=by rw [T.gateUpper,physicalStrip_green hd hc.1 hH]
  have hLow:T.lower k∉Y:=fun h=>disjoint_left.1 hKY (T.lowerMem k) h
  have hHigh:T.Q (T.r k)∉Y:=fun h=>(show greenPotential d c (T.Q (T.r k)) < H from h.1).ne hQ
  have hNe:T.lower k≠T.Q (T.r k):=fun he=>hH.ne'
    (hQ.symm.trans (he ▸ greenPotential_zero_of_mem_filled hd (St.oldGlobal i (T.lowerMem k))))
  obtain ⟨γ,hγI,_,hγ,hTrace⟩:=actual_AL_completed_standard_radial T k hΩY hLow hHigh hNe
  obtain ⟨_,_,_,_,_,α₀,hα0,hαP,_,_⟩:=actual_AL_completed_physical_vertical hd hc.1 hH hY
    (fun z hz he=>disjoint_left.1 hKY he hz) hYH (St.oldCompact i) B.S (by simp:some i≠none)
    (B.ext i) (B.refl i) OB γ (T.lowerMem k) hQ (fun t ht=>hΩY (hγ t ht))
  obtain ⟨D,hDe,hDf,α,hα,_⟩:=actual_AL_vertical_arc_of_proper hd hc.1 hH hY hYH B.S (by simp:some i≠none)
    OB α₀ γ hQ (fun t ht=>(hαP t ht).symm)
  obtain ⟨E,hEe,hEf,β₀,hβ₀,hOther⟩:=actual_AL_vertical_arc_of_proper hd hc.1 hH hY hYH B.S (by simp:some i≠none)
    OB Q.α Q.ref Q.cap Q.refPhys
  obtain ⟨β,hβ⟩:=hOther _ _ Q.β Q.sameHigh.symm
  have hαP':∀t∈Ioo (0:I) 1,B.P D.e (α.path t)=γ t:=by intro t ht;rw [hα,hDe,hαP t ht]
  have hβ₀P:∀t∈Ioo (0:I) 1,B.P E.e (β₀.path t)=Q.ref t:=by intro t ht;rw [hβ₀,hEe,←Q.refPhys t ht]
  have hβP:∀t∈Ioo (0:I) 1,B.P E.e (β.path t)=Q.geom t:=by intro t ht;rw [hβ,hEe,←Q.geomPhys t ht]
  have hαΩ:∀t∈Ioo (0:I) 1,B.P D.e (α.path t)∈(Ω \ K):=by intro t ht;rw [hαP' t ht];exact hγ t ht
  have hRef:=actual_AL_reference_in_own_old_cell hd hq hc hy hH Lold L O R hSub S₀ N St A B G Q
  have hβΩ:∀t∈Ioo (0:I) 1,B.P E.e (β₀.path t)∈(Ω \ K):=by intro t ht;rw [hβ₀P t ht];exact hRef t ht
  have hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    intro x hx
    obtain ⟨n,_,hn⟩:=S₀.oldPeriods x hx
    exact ⟨n,hn,hc.2.1 _ _ hn.periodic⟩
  obtain ⟨LS⟩:=actual_low_system St.oldHoles B.S B.exhaust
  have hStdFar:Tendsto (B.P D.e∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (T.Q (T.r k))):=by
    refine (show Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝 (T.Q (T.r k))) from by
      simpa [Path.extend_one] using γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change γ.extend t=B.P D.e ((actualProperPath α).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hαP' ⟨t,ht.1.le,ht.2.le⟩ ⟨ht.1,ht.2⟩).symm
  have hRefFar:Tendsto (B.P E.e∘(actualProperPath β₀).extend) (𝓝[<] (1:ℝ)) (𝓝 Q.z):=by
    refine (show Tendsto Q.ref.extend (𝓝[<] (1:ℝ)) (𝓝 Q.z) from by
      simpa [Path.extend_one] using Q.ref.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change Q.ref.extend t=B.P E.e ((actualProperPath β₀).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hβ₀P ⟨t,ht.1.le,ht.2.le⟩ ⟨ht.1,ht.2⟩).symm
  have hStdGate:T.Q (T.r k)∈physicalStrip hd c '' ({H}×ˢIoo (T.gate k).1.1 (T.gate k).1.2):=
    ⟨(H,T.gatePoint (T.gate k)),⟨rfl,T.gateInterior _⟩,(T.gateUpper k).symm⟩
  have hRefGate:Q.z∈physicalStrip hd c '' ({H}×ˢIoo (T.gate k).1.1 (T.gate k).1.2):=
    ⟨(H,θ),⟨rfl,hθ⟩,hQz.symm⟩
  have hEqv:=actual_global_vertical_same_gate_eqv hd hc.1 hH S₀.oldFinite hOld (St.oldCompact i) hKΩ
    T hKY hΩY hY (fun z hz=>hz.1) (T.gate k) B.S LS D E
    (hDe.symm ▸ B.Uend i) (hEe.symm ▸ B.Uend i) α β₀ hαΩ hβΩ hStdGate hRefGate hStdFar hRefFar
  exact ⟨D,E,hDe,hDf,hEe,hEf,hEqv,α,β,γ,hγI,hTrace,hαP',hβP⟩

end GeneralMultibrot.ActualALMeasuredSelection
