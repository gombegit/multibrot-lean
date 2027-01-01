/-
The concrete compact model ray graph gives precisely the genuine
physical slit-region component on every filled point off its marked
landing vertices. This transfers complete relative critical tableau
to actual puzzle components rather than an abstract graph.
-/
module
public import GeneralMultibrot.ActualPairedRelativePuzzleComponents
public import GeneralMultibrot.ActualPuzzleHeightIndependence
public import GeneralMultibrot.ActualPuzzleDomainMapping

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualRelativeSlitGraph
set_option maxHeartbeats 3200000

theorem actual_compact_graph_under_one_eq_slit {ι:Type*} {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) (u z:ι→ℂ) (hU:∀i,‖u i‖=1)
    (hL:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 (z i))) :
    puzzleRegion hd c (range u) 1= {w|greenPotential d c w<1}∩(finiteCompactGraph hd c u z)ᶜ:=by
  ext w
  constructor
  · rintro ⟨hwH,hwOff⟩
    refine ⟨hwH,?_⟩
    rintro (hwR|hwS)
    · exact (show greenPotential d c w<1 from hwH).ne hwR
    · obtain ⟨i,t,ht,hT⟩:=mem_iUnion.1 hwS
      by_cases ht0:t=0
      · subst t
        have he:z i=w:=by simpa [extendLanding] using hT
        exact hwOff ⟨u i,⟨i,rfl⟩,Or.inr (he ▸ hL i)⟩
      · have hp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have he:rayPt (fun p=>globalChi d hd p.1 p.2) c (u i) t=w:=by simpa [extendLanding,hp] using hT
        exact hwOff ⟨u i,⟨i,rfl⟩,Or.inl ⟨t,hp,he⟩⟩
  · rintro ⟨hwH,hwOff⟩
    refine ⟨hwH,?_⟩
    rintro ⟨v,⟨i,rfl⟩,⟨t,ht,he⟩|hl⟩
    · have hT:greenPotential d c w=t:=he ▸ ray_green hd (globalChart d hd) hc (hU i) ht
      have ht1:t≤1:=(hT ▸ hwH : t<1).le
      exact hwOff (Or.inr (mem_iUnion.2 ⟨i,t,⟨ht.le,ht1⟩,by simpa [extendLanding,ht] using he⟩))
    · have he:z i=w:=tendsto_nhds_unique (hL i) hl
      exact hwOff (Or.inr (mem_iUnion.2 ⟨i,he ▸ stub_landing_mem hd c (u i) (z i)⟩))

theorem actual_compact_graph_component_eq_slit {ι:Type*} {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) (u z:ι→ℂ) (hU:∀i,‖u i‖=1)
    (hL:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 (z i)))
    {a:ℂ} (ha:a∈filledJuliaSet d c) (hAvoid:∀i,a≠z i):
    connectedComponentIn (finiteCompactGraph hd c u z)ᶜ a=
      connectedComponentIn (puzzleRegion hd c (range u) 1) a:=by
  let G:=finiteCompactGraph hd c u z
  let D:=connectedComponentIn Gᶜ a
  have haG:greenPotential d c a=0:=greenPotential_zero_of_mem_filled hd ha
  have haOff:a∈Gᶜ:=by
    intro h
    rcases h with h|h
    · change greenPotential d c a=1 at h; rw [haG] at h
      norm_num at h
    · obtain ⟨i,t,ht,hT⟩:=mem_iUnion.1 h
      by_cases ht0:t=0
      · subst t
        exact hAvoid i (by simpa [extendLanding] using hT.symm)
      · have hp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have he:rayPt (fun p=>globalChi d hd p.1 p.2) c (u i) t=a:=by simpa [extendLanding,hp] using hT
        exact ray_not_mem_filledJulia hd (globalChart d hd) hc (hU i) hp (he.symm ▸ ha)
  have haD:a∈D:=mem_connectedComponentIn haOff
  have hBelow(w:ℂ)(hw:w∈D):greenPotential d c w<1:=by
    by_contra! h
    have hCont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    obtain ⟨v,hv,hvG⟩:=isPreconnected_connectedComponentIn.intermediate_value haD hw hCont.continuousOn ⟨by rw [haG];norm_num,h⟩
    exact (connectedComponentIn_subset _ _ hv : v∉G) (Or.inl hvG)
  have hEq:=actual_compact_graph_under_one_eq_slit hd hc u z hU hL
  apply le_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn haD
    intro w hw
    exact hEq.symm ▸ (⟨hBelow w hw,connectedComponentIn_subset _ _ hw⟩ :
      w∈{w|greenPotential d c w<1}∩Gᶜ)
  · exact connectedComponentIn_mono _ (hEq.symm ▸ inter_subset_right)

/-- True normalized slit puzzle component relation for all critical
orbit pairs, at depth m and positive height one. -/
theorem actual_paired_relative_slit_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:ActualRepellingPairFiniteCutReduction.Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hX:M.X.Nonempty) (k l:ℕ):
    criticalOrbit d Ca.a l∈connectedComponentIn (puzzleRegion hd Ca.a
      (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) 1) (criticalOrbit d Ca.a k)↔
    criticalOrbit d Cb.a l∈connectedComponentIn (puzzleRegion hd Cb.a
      (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))) 1) (criticalOrbit d Cb.a k):=by
  have hKVa:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hKVb:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hAo(i:M.X):criticalOrbit d Ca.a k≠Ca.J (M.za i):=by
    rw [←actual_chart_critical_orbit S.base.left Ca k]
    intro he
    have hz:((criticalIter d a)^[n])^[k] 0∈littleFill S.base.left.L:=
      (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
        from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate k S.base.left.h0
    have he':((criticalIter d a)^[n])^[k] 0=M.za i:=Ca.Ji (hKVa hz) (hKVa (M.zaK i)) he
    exact M.awayA i (n*k) (by rw [criticalOrbit,iterate_mul];exact he')
  have hBo(i:M.X):criticalOrbit d Cb.a k≠Cb.J (M.zb i):=by
    rw [←actual_chart_critical_orbit S.base.right Cb k]
    intro he
    have hz:((criticalIter d b)^[n])^[k] 0∈littleFill S.base.right.L:=
      (show MapsTo ((criticalIter d b)^[n]) (littleFill S.base.right.L) (littleFill S.base.right.L)
        from fun z hz=>littleFill_return_invariant S.base.right.L hz).iterate k S.base.right.h0
    have he':((criticalIter d b)^[n])^[k] 0=M.zb i:=Cb.Ji (hKVb hz) (hKVb (M.zbK i)) he
    exact M.awayB i (n*k) (by rw [criticalOrbit,iterate_mul];exact he')
  have hAeq:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand
    (criticalOrbit_in_filled_of_connected hd Ca.ha.1 k) hAo
  have hBeq:=actual_compact_graph_component_eq_slit hd Cb.ha.1 M.qb (Cb.J∘M.zb) M.qbUnit M.qbLand
    (criticalOrbit_in_filled_of_connected hd Cb.ha.1 k) hBo
  rw [M.qaRange] at hAeq
  rw [M.qbRange] at hBeq
  rw [←hAeq,←hBeq]
  exact actual_paired_relative_graph_components hd hq ha hb hCut M hPer hX k l

end GeneralMultibrot.ActualRelativeSlitGraph
