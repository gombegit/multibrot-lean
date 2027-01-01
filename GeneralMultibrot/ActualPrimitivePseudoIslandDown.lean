/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Exact disk below a genuine enlarged upper island.  This map is
independent of all choices because of actual collar compression and
regular finite-puncture connectedness of the physical inverse disk. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
public import GeneralMultibrot.ActualPrimitiveIslandCompressionChain
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProperEndExhaustion
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitivePseudoIslandDown
set_option maxHeartbeats 3900000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]

def diskLabel (i:ZMod p)(z:E₀)(hz:π₀ z∈small Q i):Q.M.level (τ*p):=
  ⟨connectedComponentIn (Q.M.pre (τ*p) i) z.val,⟨i,z.val,hz,rfl⟩⟩
theorem disk_label_phase (i:ZMod p)(z:E₀)(hz:π₀ z∈small Q i):ov (diskLabel Q i z hz)=i:=
  (over_iff hd _ i).2 (actual_marked_iterate_component_onto Q.M hd (τ*p) i z.val hz)

theorem actual_disk_label_of_mem (i:ZMod p)(z:E₀)(hz:π₀ z∈small Q i)
    (Y:Q.M.level (τ*p))(hY:ov Y=i)(hmem:z.val∈Y.val):diskLabel Q i z hz=Y:=by
  obtain ⟨x,hx,he⟩:=Y.property.choose_spec
  change ov Y=i at hY
  change x∈Q.M.pre (τ*p) (ov Y) at hx
  change Y.val=connectedComponentIn (Q.M.pre (τ*p) (ov Y)) x at he
  rw [hY] at hx he
  apply Subtype.ext
  change connectedComponentIn (Q.M.pre (τ*p) i) z.val=Y.val
  rw [he]
  exact (connectedComponentIn_eq (show z.val∈connectedComponentIn (Q.M.pre (τ*p) i) x from he ▸ hmem)).symm

theorem small_regular_component_same_disk (i:ZMod p){z y:E₀}(hz:π₀ z∈small Q i)(hy:π₀ y∈small Q i)
    (hC:y∈connectedComponentIn (π₀ ⁻¹' small Q i) z):
    diskLabel Q i z hz=diskLabel Q i y hy:=by
  apply Subtype.ext
  change connectedComponentIn (Q.M.pre (τ*p) i) z.val=connectedComponentIn (Q.M.pre (τ*p) i) y.val
  have hm:MapsTo (fun u:E₀=>u.val) (π₀ ⁻¹' small Q i) (Q.M.pre (τ*p) i):=fun _ hu=>hu
  have hC':y.val∈connectedComponentIn (Q.M.pre (τ*p) i) z.val:=
    (connectedComponentIn_mono z.val (mapsTo_iff_image_subset.1 hm)) ((continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn (show z∈π₀ ⁻¹' small Q i from hz)) hC)
  exact connectedComponentIn_eq hC'

theorem actual_big_component_points_same_disk (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (i:ZMod p){z y:E₀}(hz:π₀ z∈small Q i)(hy:π₀ y∈small Q i)
    (hC:y∈connectedComponentIn (islandRegion Q π₀ i) z):
    diskLabel Q i z hz=diskLabel Q i y hy:=by
  have hR:=radius_bounds Q (some (phase i))
  exact small_regular_component_same_disk Q i hz hy
    ((actual_prepared_island_components Q i (Rbig Q i) hR.2.1 hR.2.2 Ex
      (covered (τ:=τ) Q.O.outer hd)).1 z y hz hy hC)

variable {S:Type}[TopologicalSpace S]
theorem actual_same_upper_component_project
    (G:S→X₀)(F:S→E₀)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z) (i:ZMod p){x y:S}
    (hx:x∈islandRegion Q G i)(hxy:y∈connectedComponentIn (islandRegion Q G i) x):
    F y∈connectedComponentIn (islandRegion Q π₀ i) (F x):=by
  have hMap:MapsTo F (islandRegion Q G i) (islandRegion Q π₀ i):=by
    intro z hz;change π₀ (F z)∈large Q i (Rbig Q i);rw [hComp];exact hz
  exact (connectedComponentIn_mono (F x) (mapsTo_iff_image_subset.1 hMap)) ((hF.continuousOn.mapsTo_connectedComponentIn hx) hxy)

theorem every_island_small (G:S→X₀)(hG:IsCoveringMap G)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(J:Isl Q G):∃z:S,z∈J.2.val∧G z∈small Q J.1:=by
  obtain ⟨x,hx,hJ⟩:=J.2.property
  have hR:=radius_bounds Q (some (phase J.1))
  obtain ⟨z,hz,hz'⟩:=(actual_prepared_island_components Q J.1 (Rbig Q J.1) hR.2.1 hR.2.2 Ex hG).2 x hx
  exact ⟨z,by rw [hJ];exact hz',hz⟩

def down (G:S→X₀)(F:S→E₀)(hG:IsCoveringMap G)(hComp:∀z,π₀ (F z)=G z)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(J:Isl Q G):Q.M.level (τ*p):=
  let z:=(every_island_small Q G hG Ex J).choose
  diskLabel Q J.1 (F z) (by rw [hComp];exact (every_island_small Q G hG Ex J).choose_spec.2)

theorem actual_down_small (G:S→X₀)(F:S→E₀)(hG:IsCoveringMap G)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(J:Isl Q G)(y:S)(hy:y∈J.2.val)(hs:G y∈small Q J.1):
    down Q G F hG hComp Ex J=diskLabel Q J.1 (F y) (by rw [hComp];exact hs):=by
  let z:=(every_island_small Q G hG Ex J).choose
  have hz:= (every_island_small Q G hG Ex J).choose_spec
  obtain ⟨x,hx,hJ⟩:=J.2.property
  have hzz:z∈connectedComponentIn (islandRegion Q G J.1) x:=by rw [←hJ];exact hz.1
  have hyy:y∈connectedComponentIn (islandRegion Q G J.1) x:=by rw [←hJ];exact hy
  have hzx:z∈islandRegion Q G J.1:=connectedComponentIn_subset _ _ hzz
  have hyz:y∈connectedComponentIn (islandRegion Q G J.1) z:=by rw [←connectedComponentIn_eq hzz];exact hyy
  exact actual_big_component_points_same_disk Q Ex J.1
    (show π₀ (F z)∈small Q J.1 by rw [hComp];exact hz.2)
    (show π₀ (F y)∈small Q J.1 by rwa [hComp])
    (actual_same_upper_component_project Q G F hF hComp J.1 hzx hyz)

-- Any physical low point at one marked end stays in the correct
-- enlarged source disk component after removing finitely many
-- branch-preimages, including points near the closed fine contour.

theorem actual_disk_closure_large_component (Ex':EndExhaustion (U:=U) (K:=K) P h)
    (j:Fin Q.q₀)(x:ℂ)(hx:x∈(Q.e j).val):
    ∃V:Set ℂ,IsOpen V∧IsPreconnected V∧closure (Q.e j).val⊆V∧
      V⊆F₀ ⁻¹' fill (K:=K) (P:=P) (phase (ov (Q.e j))) (Rbig Q (ov (Q.e j))):=by
  let i:=ov (Q.e j)
  let R:=Rbig Q i
  let B:=fill (K:=K) (P:=P) (phase i) R
  let V:=connectedComponentIn (F₀ ⁻¹' B) x
  have hR:=radius_bounds Q (some (phase i))
  have hClos:closure (Q.e j).val⊆F₀ ⁻¹' B:=actual_source_mark_inside_large Q j R hR.2.1
  have hOpen:IsOpen (F₀ ⁻¹' B):=(actual_fill_open C H Ex' (phase i) hR.1
    ((hR.2.2.le.trans (Q.L.half _)).trans (half_le_self (H.pos _).le))).preimage
      (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).continuous
  have hC:(IsPreconnected (Q.e j).val):=(Q.M.level_geometry hd (τ*p) (Q.e j)).2.2.2
  refine ⟨V,hOpen.connectedComponentIn,isPreconnected_connectedComponentIn,?_,connectedComponentIn_subset _ _⟩
  exact hC.closure.subset_connectedComponentIn (subset_closure hx) hClos

theorem regular_enlarged_disk_connected (i:ZMod p)(V:Set ℂ)(hVo:IsOpen V)(hVc:IsPreconnected V)
    (hV:V⊆F₀ ⁻¹' fill (K:=K) (P:=P) (phase i) (Rbig Q i))
    {x y:E₀}(hx:x.val∈V)(hy:y.val∈V):
    y∈connectedComponentIn (islandRegion Q π₀ i) x:=by
  let W:=V\(F₀ ⁻¹' GeneralMultibrot.ActualPrimitivePseudoRegularCover.actualPseudoValues (criticalIter d c∘φ) (τ*p))
  have hFin:(F₀ ⁻¹' GeneralMultibrot.ActualPrimitivePseudoRegularCover.actualPseudoValues (criticalIter d c∘φ) (τ*p)).Finite :=
    GeneralMultibrot.ActualPrimitivePseudoCoreParts.actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega : 0<d) (τ*p) ((finite_Icc 1 (τ*p)).image _)
  have hW:IsPreconnected W:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp [Complex.rank_real_complex]) hVo hVc hFin.isClosed hFin.isDiscrete
  have hWsub:W⊆E₀:=by
    intro z hz
    have hV':F₀ z∈fill (K:=K) (P:=P) (phase i) (Rbig Q i):=hV hz.1
    have hR:=radius_bounds Q (some (phase i))
    exact ⟨fill_subset_outer C H (phase i) ((hR.2.2.le.trans (Q.L.half _)).trans (half_le_self (H.pos _).le)) hV',hz.2⟩
  let e:W→E₀:=fun z=>⟨z.val,hWsub z.property⟩
  have he:Continuous e:=continuous_subtype_val.subtype_mk _
  have hWW:IsPreconnected (range e):=by
    haveI:PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.1 hW
    exact isPreconnected_range he
  have hSub:range e⊆islandRegion Q π₀ i:=by
    rintro _ ⟨z,rfl⟩
    exact hV z.property.1
  exact hWW.subset_connectedComponentIn ⟨⟨x.val,hx,x.property.2⟩,rfl⟩ hSub ⟨⟨y.val,hy,y.property.2⟩,rfl⟩

/-- Every arbitrary proper low source path represents the same true
enlarged source island as any regular point inside its original
physical disk. -/
theorem actual_low_source_disk_component (Ex':EndExhaustion (U:=U) (K:=K) P h)
    (β:J→sourceExterior Q)(j:Fin Q.q₀)(z:E₀)(hz:z.val∈(Q.e j).val)
    (hLow:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Q.Ps (some j) '' GeneralMultibrot.CanonicalQuadCore.S ε):
    ∃r>0,∀t:J,(t:ℝ)<r→
      (⟨(β t).val,actual_source_exterior_regular Q (β t).val (β t).property⟩:E₀)∈
        connectedComponentIn (islandRegion Q π₀ (ov (Q.e j))) z:=by
  obtain ⟨V,hVo,hVc,hClose,hV⟩:=actual_disk_closure_large_component Q Ex' j z.val hz
  have hNear:V∈physicalF (F₀ ⁻¹' U) (fun i:Fin Q.q₀=>closure (Q.e i).val) (some j):=
    hVo.mem_nhdsSet.mpr hClose
  obtain ⟨δ,hδ,hD⟩:=(Q.Hs.af (some j)).low V hNear
  let ε:=min δ (Q.hs (some j))/2
  have hε:0<ε:=half_pos (lt_min hδ (Q.Hs.pos _))
  obtain ⟨r,hr,hR⟩:=hLow ε hε
  refine ⟨r,hr,fun t ht=>?_⟩
  obtain ⟨u,hu,hEq⟩:=hR t ht
  have huS:u∈GeneralMultibrot.CanonicalQuadCore.S (Q.hs (some j)):=
    S_mono ((half_lt_self (lt_min hδ (Q.Hs.pos _))).le.trans (min_le_right _ _)) hu
  have huδ:u.im<δ:=hu.2.trans ((half_lt_self (lt_min hδ (Q.Hs.pos _))).trans_le (min_le_left _ _))
  have hBeta:(β t).val∈V:=hEq ▸ hD u huS huδ
  exact regular_enlarged_disk_connected Q (ov (Q.e j)) V hVo hVc hV (hClose (subset_closure hz)) hBeta


/-- Every actual regular point of a marked disk recovers that disk,
and at least one exists. -/
theorem actual_disk_regular_point (Y:Q.M.level (τ*p)):
    ∃z:E₀,∃hz:π₀ z∈small Q (ov Y),diskLabel Q (ov Y) z hz=Y∧z.val∈Y.val:=by
  obtain ⟨a,ha⟩:=dk_surj (τ:=τ) Q.O.outer hd Y
  let z:E₀:=(localSheet Q.O.outer hd (ov Y) a).val
  have hz:π₀ z∈small Q (ov Y):=pos_mem Q.O.outer hd (ov Y) a
  have hD:diskLabel Q (ov Y) z hz=dk Q.O.outer hd (ov Y) a:=rfl
  refine ⟨z,hz,hD.trans ha,?_⟩
  rw [←ha]
  exact mem_connectedComponentIn (pos_mem Q.O.outer hd (ov Y) a)

theorem actual_down_large_point (G:S→X₀)(F:S→E₀)(hG:IsCoveringMap G)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(J:Isl Q G)(y:S)(hy:y∈J.2.val)
    (z:E₀)(hz:π₀ z∈small Q J.1)
    (hRel:F y∈connectedComponentIn (islandRegion Q π₀ J.1) z):
    down Q G F hG hComp Ex J=diskLabel Q J.1 z hz:=by
  obtain ⟨a,ha,hSmall⟩:=every_island_small Q G hG Ex J
  have hY:y∈islandRegion Q G J.1:=by
    obtain ⟨v,hv,hJ⟩:=J.2.property
    rw [hJ] at hy
    exact connectedComponentIn_subset _ _ hy
  have hya:a∈connectedComponentIn (islandRegion Q G J.1) y:=by
    obtain ⟨v,hv,hJ⟩:=J.2.property
    rw [hJ] at hy ha
    rwa [←connectedComponentIn_eq hy]
  have hMapped:=actual_same_upper_component_project Q G F hF hComp J.1 hY hya
  have hza:F a∈connectedComponentIn (islandRegion Q π₀ J.1) z:=by
    rwa [connectedComponentIn_eq hRel]
  rw [actual_down_small Q G F hG hF hComp Ex J a ha hSmall]
  exact (actual_big_component_points_same_disk Q Ex J.1 hz
    (show π₀ (F a)∈small Q J.1 by rwa [hComp]) hza).symm

variable [T2Space S][FirstCountableTopology S]


/-- True upper initial island projects to the exact original complete
physical source disk, not merely a disk over the same target phase. -/
theorem actual_start_down (G:S→X₀)(F:S→E₀)(hG:IsCoveringMap G)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(hFc:IsCoveringMap F)(hFp:IsProperMap F)(s:Rep Q G):
    down Q G F hG hComp Ex (startIsl Q G s)=Q.e (sourceRep Q G F hComp hFc hFp Ex s).src:=by
  let β:=sourceRep Q G F hComp hFc hFp Ex s
  let j:=β.src
  have hj:ov (Q.e j)=s.src:=(actual_source_rep_phases Q G F hComp hFc hFp Ex s).1
  obtain ⟨z,hz,hZ,hMem⟩:=actual_disk_regular_point Q (Q.e j)
  obtain ⟨r,hr,hR⟩:=actual_low_source_disk_component Q Ex β.path j z hMem β.start
  obtain ⟨t,ht,ht'⟩:=choose_low_time hr (startRadius_pos Q G s)
  have hRz:=hR t ht
  have hEq:(⟨(β.path t).val,actual_source_exterior_regular Q (β.path t).val (β.path t).property⟩:E₀)=F (s.path t).val:=by
    apply Subtype.ext
    rw [show β.path=factorThin Q G F hComp ∘ s.path from source_rep_path Q G F hComp hFc hFp Ex s]
    exact actual_thin_factor_coordinate Q G F hComp _
  rw [hEq,hj] at hRz
  have hy:(s.path t).val∈islandRegion Q G s.src:=true_target_low_inner Q G s.src _ (startRadius_low Q G s t ht')
  have hIL:startIsl Q G s=islAt Q G s.src (s.path t).val hy:=actual_start_isl_at Q G s t ht'
  rw [hIL]
  have hNew:=actual_down_large_point Q G F hG hF hComp Ex
    (islAt Q G s.src (s.path t).val hy) (s.path t).val (mem_connectedComponentIn hy) z
    (show π₀ z∈small Q s.src from hj ▸ hz) hRz
  rw [hNew]
  exact actual_disk_label_of_mem Q s.src z (hj ▸ hz) (Q.e j) hj hMem

theorem actual_end_down (G:S→X₀)(F:S→E₀)(hG:IsCoveringMap G)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(hFc:IsCoveringMap F)(hFp:IsProperMap F)(s:Rep Q G):
    (finishIsl Q G s).map (down Q G F hG hComp Ex)=
      (sourceRep Q G F hComp hFc hFp Ex s).tgt.map Q.e:=by
  let β:=sourceRep Q G F hComp hFc hFp Ex s
  have hPhase:β.tgt.map (fun j=>phase (ov (Q.e j)))=s.tgt:=(actual_source_rep_phases Q G F hComp hFc hFp Ex s).2
  cases he:β.tgt with
  | none=>
    have he':s.tgt=none:=by rw [he] at hPhase;exact hPhase.symm
    rw [finishIsl_none Q G s he']
    rfl
  | some j=>
    let i:=ov (Q.e j)
    have hEnd:s.tgt=some (phase i):=by rw [he] at hPhase;exact hPhase.symm
    obtain ⟨z,hz,hZ,hMem⟩:=actual_disk_regular_point Q (Q.e j)
    have hLow:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β.path (revH t):ℂ)∈Q.Ps (some j) '' GeneralMultibrot.CanonicalQuadCore.S ε:=by
      intro ε hε
      obtain ⟨r,hr,hR⟩:=β.finish ε hε
      rw [he] at hR
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩
    obtain ⟨r,hr,hR⟩:=actual_low_source_disk_component Q Ex (β.path ∘ revH) j z hMem hLow
    obtain ⟨t,ht,ht'⟩:=choose_high_time hr (endRadius_pos Q G s)
    have hRt:=hR (rev t) (by change 1-(t:ℝ)<r;linarith)
    have hEq:(⟨((β.path ∘ revH) (rev t)).val,actual_source_exterior_regular Q ((β.path ∘ revH) (rev t)).val ((β.path ∘ revH) (rev t)).property⟩:E₀)=F (s.path t).val:=by
      apply Subtype.ext
      change (β.path (rev (rev t))).val=_
      rw [rev_rev,show β.path=factorThin Q G F hComp ∘ s.path from source_rep_path Q G F hComp hFc hFp Ex s]
      exact actual_thin_factor_coordinate Q G F hComp _
    have hRel:F (s.path t).val∈connectedComponentIn (islandRegion Q π₀ i) z:=by
      have hRt':(⟨((β.path ∘ revH) (rev t)).val,actual_source_exterior_regular Q ((β.path ∘ revH) (rev t)).val ((β.path ∘ revH) (rev t)).property⟩:E₀)∈
          connectedComponentIn (islandRegion Q π₀ i) z:=hRt
      exact hEq ▸ hRt'
    have hy:(s.path t).val∈islandRegion Q G i:=true_target_low_inner Q G i _ (hEnd ▸ endRadius_high Q G s t ht')
    rw [finishIsl_some Q G s i hEnd,actual_final_inner_at Q G s i hEnd t ht']
    change some (down Q G F hG hComp Ex (islAt Q G i (s.path t).val hy))=some (Q.e j)
    exact congrArg some ((actual_down_large_point Q G F hG hF hComp Ex
       (islAt Q G i (s.path t).val hy) (s.path t).val (mem_connectedComponentIn hy) z hz hRel).trans hZ)

end GeneralMultibrot.ActualPrimitivePseudoIslandDown
