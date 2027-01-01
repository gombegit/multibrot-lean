/-
Actual satellite narrow survivor copy is compact, including every
parabolic parameter within its open wake and the actual attachment root.
This is not yet a connectedness/tuning-homeomorphism theorem.
-/
module
public import GeneralMultibrot.ActualNarrowSourceClosedGraph
public import GeneralMultibrot.ActualFullWakeNarrowReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowSourceClosedGraph GeneralMultibrot.ActualFullWakeNarrowReturn
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualNarrowCopyCompact
set_option maxHeartbeats 2200000

theorem actual_satellite_narrow_copy_compact {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    IsCompact (actualNarrowCopy hd E (p*q) A B r) ∧ r∈actualNarrowCopy hd E (p*q) A B r:=by
  classical
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let N:=actualNarrowCopy hd E (p*q) A B r
  let G:=Cut E A B r
  let T:=multibrotSet d∩U
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have hrM:r∈multibrotSet d:=by
    have he:r∈multibrotSet d∩G:=hLine.2.symm ▸ mem_singleton r
    exact he.1
  have hrN:r∈N:=⟨hrM,Or.inl rfl⟩
  have hT:T⊆multibrotSet d:=inter_subset_left
  have hN:N⊆multibrotSet d:=fun _ h=>h.1
  have hNT:N⊆T∪{r}:=fun c hc=>by
    rcases hc.2 with h|h
    · exact Or.inr (mem_singleton_iff.2 h)
    · exact Or.inl ⟨hc.1,h.1⟩
  have hMark(c:T):∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      (c:ℂ)∈gapSector hd c y A B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B)):=
    actual_wake_satellite_characteristic_full hd hq E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW c.2.1 c.2.2
  choose Y hY using hMark
  have hYfixed(c:T):PeriodicPointOfPeriod d c (Y c) (p*q)∧1<‖cycleMultiplier d c (Y c) (p*q)‖:=by
    refine ⟨⟨hn,(show IsPeriodicPt (criticalIter d c) p (Y c) from (hY c).1.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple (hY c).1.periodic,norm_pow]
    exact one_lt_pow₀ (hY c).2.1 (by omega:q≠0)
  have hcl:N=closure N:=by
    apply subset_antisymm subset_closure
    intro b hb
    have hbM:=closure_minimal hN (isClosed_multibrotSet d) hb
    by_cases hbr:b=r
    · rwa [hbr]
    have hbU:b∈U:=by
      have hc:closure N⊆closure U∪{r}:=by
        have hNU:N⊆U∪{r}:=hNT.trans (union_subset_union inter_subset_right subset_rfl)
        simpa only [closure_union,closure_singleton] using closure_mono hNU
      have hUcl:closure U⊆U∪G:=CutTopology.closure_comp hLine.1 (parameterStrip E (1,(A+B)/2))
      rcases hUcl ((hc hb).resolve_right (by simpa using hbr)) with h|h
      · exact h
      · exact (hbr (mem_singleton_iff.1 (hLine.2 ▸ ⟨hbM,h⟩))).elim
    let b₀:T:=⟨b,hbM,hbU⟩
    let Nt:Set T:={c:T|(c:ℂ)∈N}
    have hNtimg:((↑):T→ℂ) '' Nt=N∩T:=by
      ext z;constructor
      · rintro ⟨c,hc,rfl⟩;exact ⟨hc,c.2⟩
      · rintro ⟨hz,hzT⟩;exact ⟨⟨z,hzT⟩,hz,rfl⟩
    have hbNt:b₀∈closure Nt:=by
      rw [closure_subtype,hNtimg]
      have hRest:N⊆(N∩T)∪{r}:=fun z hz=>
        ((hNT hz).imp (fun h=>⟨hz,h⟩) id)
      have hbL:=closure_mono hRest hb
      rw [closure_union,closure_singleton] at hbL
      exact hbL.resolve_right (by simpa using hbr)
    let l:=𝓝[Nt] b₀
    haveI:NeBot l:=mem_closure_iff_nhdsWithin_neBot.1 hbNt
    have hl:l≤𝓝 b₀:=nhdsWithin_le_nhds
    have hrec(k:ℕ):criticalOrbit d b (p*q*k+1)∈closure (narrowPuzzle hd b (p*q) A B):=by
      let Z:T→ℂ:=fun c=>criticalOrbit d c (p*q*k+1)
      have hZ:Continuous Z:=(continuous_criticalOrbit d _).comp continuous_subtype_val
      have hMem:∀ᶠ c : T in l,Z c∈closure (narrowPuzzle hd c (p*q) A B):=by
        have he:∀ᶠ c : T in l,c∈Nt:=self_mem_nhdsWithin
        filter_upwards [he] with c hc
        have hNn:(c:ℂ)≠r:=by
          intro he
          have hOut:c.1∈U:=c.2.2
          have hGr:r∈G:=by
            have he:r∈multibrotSet d∩G:=hLine.2.symm ▸ mem_singleton r
            exact he.2
          exact (connectedComponentIn_subset _ _ hOut) (he.symm ▸ hGr)
        exact (hc.2.resolve_left hNn).2 k
      exact actual_narrow_source_closed_graph hd hn hT hAB hB1 hAP hBP hAM hYfixed
        (fun c=>(hY c).2.2.1) (fun c=>(hY c).2.2.2.1) b₀
        (hY b₀).2.2.2.2.2.1 (hY b₀).2.2.2.2.2.2.1 (hY b₀).2.2.2.2.2.2.2
        hl (hZ.continuousAt.tendsto.mono_left hl) hMem
    exact ⟨hbM,Or.inr ⟨hbU,hrec⟩⟩
  have hNclosed:IsClosed N:=by rw [hcl];exact isClosed_closure
  exact ⟨(isCompact_multibrotSet_of_two_le hd).of_isClosed_subset hNclosed hN,hrN⟩

end GeneralMultibrot.ActualNarrowCopyCompact
