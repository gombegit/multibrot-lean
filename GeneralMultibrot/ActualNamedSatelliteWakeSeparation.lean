/-
Private all-degree Multibrot development. Actual local satellite
bifurcation and unramified parameter slit-fan separation give an
opposite-side pair; uniqueness of the same-period component and of
the two periodic parameter rays identifies this pair with any true
named child wake. No parameter local connectivity is used.
-/
module
public import GeneralMultibrot.ActualSatelliteRayGap
public import GeneralMultibrot.ActualSatelliteExactTwo
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualCharacteristicGapWidth

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualSatelliteRayGap GeneralMultibrot.ActualSatelliteExactTwo
noncomputable section
namespace GeneralMultibrot.ActualNamedSatelliteWakeSeparation
set_option maxHeartbeats 1600000

/-- The two true parameter rays at a fixed satellite root determine
one physical closed cut independently of the chosen real lifts. -/
theorem actual_satellite_periodic_pair_cut_unique {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {r b:ℂ}(hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    {A B P Q:ℝ}(hAB:A<B)(hB1:B<A+1)(hPQ:P<Q)(hQ1:Q<P+1)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hP:PeriodicLanded E r (phaseAngle P))(hQ:PeriodicLanded E r (phaseAngle Q)) :
    actualClosedParameterRay E A r∪actualClosedParameterRay E B r=
      actualClosedParameterRay E P r∪actualClosedParameterRay E Q r := by
  obtain ⟨u,v,huv,_,_,_,_,_,_,_,_,hAll⟩:=actual_satellite_exactly_two_parameter_rays hd hk E hE hb hPrim
  have hneAB:=phaseAngle_ne_of_strict_turn hAB hB1
  have hnePQ:=phaseAngle_ne_of_strict_turn hPQ hQ1
  have hClass(w:ℂ)(hw:PeriodicLanded E r w):w=phaseAngle A∨w=phaseAngle B:=by
    rcases (hAll _).1 hA with ha|ha <;> rcases (hAll _).1 hB with hbb|hbb
    · exact (hneAB (ha.trans hbb.symm)).elim
    · simpa only [←ha,←hbb] using (hAll w).1 hw
    · rcases (hAll w).1 hw with h|h
      · exact Or.inr (h.trans hbb.symm)
      · exact Or.inl (h.trans ha.symm)
    · exact (hneAB (ha.trans hbb.symm)).elim
  rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
    closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E]
  rcases hClass _ hP with hp|hp <;> rcases hClass _ hQ with hq|hq
  · exact (hnePQ (hp.trans hq.symm)).elim
  · rw [hp,hq]
  · rw [hp,hq,union_comm]
  · exact (hnePQ (hp.trans hq.symm)).elim

/-- Strict opposite physical sides for the genuine named parent and
child. Uniqueness identifies the locally constructed slit-fan gap
with the supplied actual child characteristic pair, and the actual
child point chooses the correct orientation. The parent's closure
meets the entire closed child wake inside M_d only at the common
attachment parameter. -/
theorem actual_named_satellite_wake_separation {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {r b a c:ℂ}(hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (ha:a∈attractingPeriodLocus d p)(hc:c∈attractingPeriodLocus d (p*k))
    (hra:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrc:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hInside:c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))) :
    let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
    let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
    let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
    let H:=connectedComponentIn (hyperbolicLocus d) a
    let J:=connectedComponentIn (hyperbolicLocus d) c
    J⊆U ∧ H⊆W ∧ (closure H∩(closure U∩multibrotSet d)={r}) := by
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let J:=connectedComponentIn (hyperbolicLocus d) c
  obtain ⟨P,Q,a₀,c₀,hPQ,hQ1,hP,hQ,_,ha₀,hc₀,hra₀,hrc₀,hJC,hHA⟩:=
    actual_satellite_parent_child_ray_gap hd hk E hE hb hPrim
  have hG: G=actualClosedParameterRay E P r∪actualClosedParameterRay E Q r:=
    actual_satellite_periodic_pair_cut_unique hd hk E hE hb hPrim hAB hB1 hPQ hQ1 hA hB
      (by rwa [←strip_zero_phaseAngle]) (by rwa [←strip_zero_phaseAngle])
  let V:=connectedComponentIn Gᶜ (parameterStrip E (1,(P+Q)/2))
  let T:=connectedComponentIn Gᶜ (parameterStrip E (1,(Q+P+1)/2))
  have hHEq:H=connectedComponentIn (hyperbolicLocus d) a₀:=same_period_hyperbolic_closure_intersect_eq hd ha ha₀ hra hra₀
  have hJEq:J=connectedComponentIn (hyperbolicLocus d) c₀:=same_period_hyperbolic_closure_intersect_eq hd hc hc₀ hrc hrc₀
  have hJV:J⊆V:=by rw [hJEq];change _⊆connectedComponentIn Gᶜ _;rw [hG];exact hJC
  have hHT:H⊆T:=by rw [hHEq];change _⊆connectedComponentIn Gᶜ _;rw [hG];exact hHA
  have hcH:c∈hyperbolicLocus d:=⟨p*k,hc.choose,hc.choose_spec.1.periodic,hc.choose_spec.2⟩
  have haH:a∈hyperbolicLocus d:=⟨p,ha.choose,ha.choose_spec.1.periodic,ha.choose_spec.2⟩
  have hVeq:V=U:=(connectedComponentIn_eq (hJV (mem_connectedComponentIn hcH))).trans
    (connectedComponentIn_eq hInside).symm
  have hJU:J⊆U:=hVeq ▸ hJV
  obtain ⟨hUo,hWo,hDis,hCov,_,_⟩:=parameter_ray_pair_two_components hd E hAB hB1
    (parameterStrip_lands_phase hd E hA.2.2) (parameterStrip_lands_phase hd E hB.2.2)
  have hAL:=parameterStrip_lands hd E hP.2.2
  have hBL:=parameterStrip_lands hd E hQ.2.2
  have hDisVT:Disjoint V T:=by
    change Disjoint (connectedComponentIn Gᶜ _) (connectedComponentIn Gᶜ _)
    rw [hG]
    exact (parameter_ray_pair_two_components hd E hPQ hQ1 hAL hBL).2.2.1
  have hHW:H⊆W:=by
    intro z hz
    have hzT:=hHT hz
    have hzOff:z∈Gᶜ:=connectedComponentIn_subset _ _ hzT
    have hzUW:z∈U∪W:=by
      change U∪W=Gᶜ at hCov
      rwa [hCov]
    exact hzUW.resolve_left (fun h=>disjoint_left.1 hDisVT (hVeq.symm ▸ h) hzT)
  have hLine:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA.2.2) (parameterStrip_lands_phase hd E hB.2.2)
  have hHC:closure H⊆Uᶜ:=closure_minimal
    (fun z hz=>fun hU=>disjoint_left.1 hDis hU (hHW hz)) hUo.isClosed_compl
  refine ⟨hJU,hHW,?_⟩
  apply subset_antisymm
  · rintro z ⟨hzH,hzU,hzM⟩
    have hzG:z∈G:=(CutTopology.closure_comp hLine.1 _ hzU).resolve_left (hHC hzH)
    have he:z∈multibrotSet d∩G:=⟨hzM,hzG⟩
    rwa [hLine.2] at he
  · intro z hz
    have he:z=r:=hz
    subst z
    have hrM:r∈multibrotSet d:=neutral_mem_multibrotSet hd ⟨p,b,hb.periodic,
      Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)⟩
    exact ⟨hra,closure_mono hJU hrc,hrM⟩

end GeneralMultibrot.ActualNamedSatelliteWakeSeparation
