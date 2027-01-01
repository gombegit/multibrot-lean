/-
Finite arbitrary selected actual periodic petals: a genuine compact
injective chart with connected image supplies connectedness, and
the actual complete marked attachment proof gives fullness of the
whole selected union. Absolute times are literally reduced modulo
the actual full period, including the terminal wrap to phase zero.
-/
module
public import GeneralMultibrot.ActualDLNormalizedThinBush
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLPhysicalFullModelComponent
open GeneralMultibrot.ActualDLLittleCycleAttachments GeneralMultibrot.ActualDLFiniteMarkedUnion
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLSelectedPetalUnionChart
set_option maxHeartbeats 1900000

theorem actual_cycle_phase_image_mod {d n:ℕ}(hn:0<n){c:ℂ}
    (L:LittleReturn d c n)(hRet:(criticalIter d c)^[n] ''littleFill L=littleFill L)(j:ℕ):
    (criticalIter d c)^[j] ''littleFill L=(criticalIter d c)^[j%n] ''littleFill L:=by
  let f:=criticalIter d c
  calc
    f^[j] ''littleFill L=f^[(j%n)+n*(j/n)] ''littleFill L:=by rw[Nat.mod_add_div]
    _=_:=by rw[iterate_add,image_comp,actual_return_cycle_image L hRet]

/-- Actual finite selected union geometry at arbitrary absolute
times. The actual original phase labels and their genuine
preperiodic attaching marks are retained. -/
theorem actual_selected_petal_union_chart {d n p r:ℕ}(hd:2≤d)(hr:0<r)
    {c y:ℂ}(hc:c∈multibrotSet d)
    (L:LittleReturn d c n)(hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀j:ℕ,0<j→j<n→(criticalIter d c)^[j] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {A B:ℝ}(G:Level (n:=n) hd c y A B (criticalIter d c ''littleFill L))
    (hPer:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (u:Fin r→ℕ){H:ℂ→ℂ}{Bmod:Set ℂ}
    (hHc:ContinuousOn H (⋃j:Fin r,(criticalIter d c)^[u j] ''littleFill L))
    (hHi:InjOn H (⋃j:Fin r,(criticalIter d c)^[u j] ''littleFill L))
    (hHimg:H ''(⋃j:Fin r,(criticalIter d c)^[u j] ''littleFill L)=Bmod)
    (hB:IsConnected Bmod):
    let Q:=⋃j:Fin r,(criticalIter d c)^[u j] ''littleFill L
    IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆filledJuliaSet d c∧AttachedMarked hd c y Q:=by
  let f:=criticalIter d c
  let K:=littleFill L
  let Q:=⋃j:Fin r,f^[u j] ''K
  let I:Fin r→Fin n:=fun j=>⟨u j%n,Nat.mod_lt _ G.pos⟩
  let V:Set (Fin n):=range I
  let C:Fin n→Set ℂ:=fun i=>f^[i.val] ''K
  let S:V→Set ℂ:=fun i=>C i.1
  let j0:Fin r:=⟨0,hr⟩
  have hV:V.Nonempty:=⟨I j0,mem_range_self _⟩
  letI:Nonempty V:=hV.to_subtype
  have hRet:=actual_return_image_little_fill hd L hU hVc hVb h0
  obtain ⟨hGeo,hNC⟩:=actual_little_cycle_attach_and_noncut hc L hU hVc hVb hVf hSkip h0 G hPer hMu hAP
  have hEq:Q=⋃i:V,S i:=by
    ext z;constructor
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨⟨I j,mem_range_self _⟩,?_⟩
      change z∈f^[u j%n] ''K
      exact actual_cycle_phase_image_mod G.pos L hRet (u j) ▸ hj
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      obtain ⟨j,hj⟩:=i.2
      refine mem_iUnion.2 ⟨j,?_⟩
      change z∈f^[u j] ''K
      rw[actual_cycle_phase_image_mod G.pos L hRet]
      change z∈C (I j)
      rw[hj];exact hi
  have hQC:IsCompact Q:=by rw[hEq];exact isCompact_iUnion (fun i=>(hGeo i.1).1)
  obtain ⟨e,he⟩:=actual_compact_chart_homeomorph hQC hHc hHi hHimg
  haveI:ConnectedSpace Bmod:=isConnected_iff_connectedSpace.1 hB
  have hRange:range ((Subtype.val:Q→ℂ)∘e.symm)=Q:=by
    ext z;constructor
    · rintro ⟨v,rfl⟩;exact (e.symm v).2
    · intro hz;exact ⟨e ⟨z,hz⟩,by simp⟩
  have hQP:IsConnected Q:=hRange ▸ isConnected_range (continuous_subtype_val.comp e.symm.continuous)
  have hQG:Q⊆filledJuliaSet d c:=by
    rw[hEq];intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact (hGeo i.1).2.2.2.2.1 hi
  have hQA:AttachedMarked hd c y Q:=by
    rw[hEq] at hQP ⊢
    exact actual_finite_petal_union_attached_marked hc S
      (fun i=>(hGeo i.1).1) (fun i=>(hGeo i.1).2.1.isPreconnected) (fun i=>(hGeo i.1).2.2.2.2.1)
      (fun i=>actual_refine_marked_adjacent hd G.pos hc hPer hMu G.gap.1 hAP (hGeo i.1).2.2.2.2.2.1)
      hQP.isPreconnected (fun i j hij z hz=>hNC i.1 j.1 (fun h=>hij (Subtype.ext h)) z hz)
  have hQn:Q.Nontrivial:=by
    rw[hEq]
    exact (hGeo (I j0)).2.2.2.1.mono (subset_iUnion S (⟨I j0,mem_range_self _⟩:V))
  exact ⟨hQC,hQP,actual_attached_filled_full hc hQG hQA,hQn,hQG,hQA⟩

end GeneralMultibrot.ActualDLSelectedPetalUnionChart
