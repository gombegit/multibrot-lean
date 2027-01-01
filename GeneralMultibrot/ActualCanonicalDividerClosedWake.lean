/- Canonical selected divider on the actual closed wake, with the
physical period-p mark patched continuously at the satellite landing.
No arbitrary alternate sheet of a ramified inverse is selected. -/
module
public import GeneralMultibrot.ActualCanonicalDividerRootLimit
public import GeneralMultibrot.ActualWakeFullMarkBranch
public import GeneralMultibrot.UnboundedCanonicalMarkedMatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualCanonicalDividerRootLimit GeneralMultibrot.ActualWakeFullMarkBranch
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnboundedCanonicalMarkedMatch GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualCharacteristicParameterWake
namespace GeneralMultibrot.ActualCanonicalDividerClosedWake
set_option maxHeartbeats 1800000

theorem actual_canonical_divider_closed_wake {d p q:ℕ}(hd:2≤d)(hq:2≤q)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a r b c₀ z₀:ℂ}
    (ha:IsCenter d a (p*q))(hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hU:(connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)))\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B))
    (hc₀:c₀∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)))
    (hz₀:ExactPeriodicPoint d c₀ z₀ p)
    (hLand₀:Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c₀ (phaseAngle A) (p*q))
        (𝓝[>]0) (𝓝 z₀)):
    let U:=connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))
    ∃Y:ℂ→ℂ,ContinuousOn Y (insert r U)∧
      AnalyticOnNhd ℂ Y U∧Y c₀=z₀∧
      (∀c∈insert r U,ExactPeriodicPoint d c (Y c) p)∧
      cycleMultiplier d r (Y r) p=cycleMultiplier d r b p∧
      (∃i:ℕ,Y r=orbitPoint d r b i)∧
      (∀c∈U,1<‖cycleMultiplier d c (Y c) p‖∧
        Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) (p*q)) (𝓝[>]0) (𝓝 (Y c))):=by
  intro U
  have hn:0<p*q:=Nat.mul_pos hb.1 (by omega)
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    dsimp [G]
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hA.2.2 hB.2.2
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hrG:r∈G:=by
    have hh:r∈multibrotSet d∩G:=by rw [hLine.2];exact mem_singleton _
    exact hh.2
  have hrNo:r∉U:=fun h=>(connectedComponentIn_subset _ _ h) hrG
  obtain ⟨Y,hYa,hY0,hYP⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle A) hn hAP hUo isPreconnected_connectedComponentIn hU hc₀ hz₀ hLand₀
  have hYP':∀c∈U\parabolicReturnParameters d (p*q),PeriodicPointOfPeriod d c (Y c) (p*q):=
    fun c hc=>⟨hn,(show IsPeriodicPt (criticalIter d c) p (Y c) from (hYP c hc.1).1.periodic.2).mul_const q⟩
  obtain ⟨z,hz,hzM,hYlim,_⟩:=actual_canonical_divider_root_limit hd hq E hE ha hr hb hPrim hAB hShort hA hB hAP
    (hYa.continuousOn.mono sdiff_subset) hYP' (fun c hc=>(hYP c hc.1).2.2)
  let Z:=fun c:ℂ=>if c=r then z else Y c
  have hZr:Z r=z:=by simp [Z]
  have hZU:EqOn Z Y U:=fun c hc=>by have hne:c≠r:=fun h=>hrNo (h ▸ hc);simp [Z,hne]
  have hZca:AnalyticOnNhd ℂ Z U:=fun c hc=>(hYa c hc).congr ((hUo.eventually_mem hc).mono (fun t ht=>(hZU ht).symm))
  have hZcont:ContinuousOn Z (insert r U):=by
    intro c hc
    rcases mem_insert_iff.1 hc with he|hc
    · subst c
      rw [continuousWithinAt_insert_self,ContinuousWithinAt,hZr]
      exact hYlim.congr' ((show ∀ᶠ t in 𝓝[U] r,t∈U from self_mem_nhdsWithin).mono fun t ht=>(hZU ht).symm)
    · have hne:c≠r:=fun h=>hrNo (h ▸ hc)
      exact (hZca c hc).continuousAt.continuousWithinAt
  have hbN:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (show q≠0 by omega)
  have hzN:‖cycleMultiplier d r z p‖=1:=by rw [hzM,hbN]
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hz.periodic hbN.le hzN.le
  refine ⟨Z,hZcont,hZca,(hZU hc₀).trans hY0,?_,?_,⟨i,by rw [hZr,hi]⟩,?_⟩
  · intro c hc
    rcases mem_insert_iff.1 hc with rfl|hc
    · rwa [hZr]
    · rw [hZU hc];exact (hYP c hc).1
  · rwa [hZr]
  · intro c hc
    rw [hZU hc]
    have hp:=hYP c hc
    have hRep:1<‖cycleMultiplier d c (Y c) p‖:=by
      have hh:=hp.2.1
      rw [cycleMultiplier_multiple hp.1.periodic,norm_pow] at hh
      exact lt_of_not_ge (fun hn=>not_lt_of_ge (pow_le_one₀ (norm_nonneg _) hn) hh)
    exact ⟨hRep,hp.2.2⟩

/-- If the chart germ was anchored at a different actual phase of the
same root cycle, shift that genuine periodic branch, keeping exactly the
same multiplier inverse. -/
theorem actual_root_branch_match_shift {d p:ℕ}{P Y γ:ℂ→ℂ}{r b:ℂ}
    (hγ:AnalyticAt ℂ γ r)(hγ0:γ r=b)
    (hPer:∀ᶠ c in 𝓝 r,ExactPeriodicPoint d c (γ c) p)
    (hInv:(fun c=>P (cycleMultiplier d c (γ c) p))=ᶠ[𝓝 r] id)
    (hShift:∃i:ℕ,Y r=orbitPoint d r b i):
    BranchMatch d p P Y r:=by
  obtain ⟨i,hi⟩:=hShift
  let γ' := fun c=>orbitPoint d c (γ c) i
  have ha:AnalyticAt ℂ γ' r:=AnalyticAt.comp (f:=fun c:ℂ=>(c,γ c))
    (analyticAt_orbitPoint_joint d i (r,γ r)) (analyticAt_id.prod hγ)
  have h0:γ' r=Y r:=by dsimp [γ'];rw [hγ0,hi]
  refine ⟨γ',ha,h0,hPer.mono fun c hc=>(exact_periodic_shift hc i).periodic.2,?_⟩
  filter_upwards [hPer,hInv] with c hc hI
  change P (cycleMultiplier d c (orbitPoint d c (γ c) i) p)=c
  rw [cycleMultiplier_periodic_shift hc.periodic]
  exact hI

end GeneralMultibrot.ActualCanonicalDividerClosedWake
