/-
Selected true narrow source persists at every point of its interior,
including when unrelated precritical sheets ramify. A compact path and
the actual jointly moving characteristic cap frontier replace any
global ray-graph continuation assumption.
-/
module
public import GeneralMultibrot.ActualNarrowSourceClosedGraph

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualMovingCharacteristicCap GeneralMultibrot.ActualNarrowSourceClosedGraph
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNarrowSourceOpenPersistence
set_option maxHeartbeats 1800000

theorem actual_narrow_source_open_persistence {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d){Y:T→ℂ}{A B:ℝ}
    (hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (c₀:T){z₀:ℂ}(hz₀:z₀∈narrowPuzzle hd c₀ n A B)
    {l:Filter T}(hl:l≤𝓝 c₀){Z:T→ℂ}(hZ:Tendsto Z l (𝓝 z₀)):
    ∀ᶠ c:T in l,Z c∈narrowPuzzle hd c n A B:=by
  let D:=fun c:T=>sectorBelow hd c A B 1 (Y c)
  let F:=fun c:T=>(criticalIter d c)^[n]
  let S:=fun c:T=>narrowSample hd c n A B
  let W:=fun c:T=>narrowPuzzle hd c n A B
  have hW(c:T):W c=connectedComponentIn (F c ⁻¹' D c) (S c):=
    actual_narrow_puzzle_eq_raw_component hd (hT c.2) hAB hB1 (hA c) (hB c) hAP
  have hsD(c:T):F c (S c)∈D c:=
    actual_narrow_sample_in_raw_source hd (hT c.2) hAB hB1 (hA c) (hB c) hAP
  have hsW(c:T):S c∈W c:=by rw [hW];exact mem_connectedComponentIn (hsD c)
  have hWF(c:T):W c⊆F c ⁻¹' D c:=by rw [hW];exact connectedComponentIn_subset _ _
  have hDOpen(c:T):IsOpen (D c):= (actual_truncated_sector_jordan_domain hd (hT c.2) one_pos hAB hB1
    (by simp only [physicalStrip_eq_angle_ray];exact hA c) (by simp only [physicalStrip_eq_angle_ray];exact hB c)).isOpen
  have hWopen(c:T):IsOpen (W c):=by
    rw [hW]; exact ((hDOpen c).preimage (return_continuous d c n)).connectedComponentIn
  have hWcon:IsConnected (W c₀):=⟨⟨S c₀,hsW c₀⟩,by rw [hW];exact isPreconnected_connectedComponentIn⟩
  have hp:=((hWopen c₀).isConnected_iff_isPathConnected.1 hWcon).joinedIn (S c₀) (hsW c₀) z₀ hz₀
  let γ:=hp.somePath
  let P:=range γ
  have hPc:IsCompact P:=isCompact_range γ.continuous
  have hPW:P⊆W c₀:=range_subset_iff.2 hp.somePath_mem
  have hsP:S c₀∈P:=⟨0,γ.source⟩
  have hzP:z₀∈P:=⟨1,γ.target⟩
  obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.1 (hWopen c₀) (S c₀) (hsW c₀)
  obtain ⟨s,hs,hsW'⟩:=Metric.isOpen_iff.1 (hWopen c₀) z₀ hz₀
  let K:=(closedBall (S c₀) (r/2)∪P)∪closedBall z₀ (s/2)
  have hK:IsCompact K:=((isCompact_closedBall (S c₀) (r/2)).union hPc).union (isCompact_closedBall z₀ (s/2))
  have hKW:K⊆W c₀:=union_subset (union_subset
    ((closedBall_subset_ball (half_lt_self hr)).trans hrW) hPW)
    ((closedBall_subset_ball (half_lt_self hs)).trans hsW')
  have hKcon:IsPreconnected K:=(((convex_closedBall (S c₀) (r/2)).isPreconnected.union _
    (mem_closedBall_self (half_pos hr).le) hsP (isPreconnected_range γ.continuous)).union _
      (Or.inr hzP) (mem_closedBall_self (half_pos hs).le) (convex_closedBall z₀ (s/2)).isPreconnected)
  have hG:=hK.image (return_continuous d c₀ n)
  have hGD:F c₀ '' K⊆D c₀:=by rintro _ ⟨z,hz,rfl⟩;exact hWF c₀ (hKW hz)
  obtain ⟨hJ,_,hMove⟩:=moving_characteristic_cap_frontier hd hn hT one_pos hAB hB1 hAP hBP hY hA hB c₀
  have hJDis:frontier (D c₀)⊆(F c₀ '' K)ᶜ:=by
    intro z hz hG
    exact hz.2 ((hDOpen c₀).interior_eq.symm ▸ hGD hG)
  obtain ⟨ε,hε,hE⟩:=hJ.exists_cthickening_subset_open hG.isClosed.isOpen_compl hJDis
  let C:=cthickening ε (frontier (D c₀))
  have hMv:∀ᶠ c:T in l,frontier (D c)⊆thickening ε (frontier (D c₀)):=hl (hMove ε hε)
  have hC:∀ᶠ c:T in l,frontier (D c)⊆C:=
    hMv.mono (fun c hc=>hc.trans (thickening_subset_cthickening _ _))
  have hF:Continuous (fun p:T × ℂ=>F p.1 p.2):=
    (continuous_orbitPoint_joint d n).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hKnear:∀ᶠ c:T in l,∀z∈K,F c z∉C:=by
    apply hl
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    exact hF.continuousAt.eventually (isClosed_cthickening.isOpen_compl.mem_nhds
      (fun h=>hE h (mem_image_of_mem _ hz)))
  have hS:Continuous S:=actual_narrow_sample_joint_continuous hd hT
  have hSnear:∀ᶠ c:T in l,S c∈K:=(hS.continuousAt.tendsto.mono_left hl).eventually
    (mem_of_superset (ball_mem_nhds _ (half_pos hr)) (fun _ h=>Or.inl (Or.inl (ball_subset_closedBall h))))
  have hZnear:∀ᶠ c:T in l,Z c∈K:=hZ.eventually
    (mem_of_superset (ball_mem_nhds _ (half_pos hs)) (fun _ h=>Or.inr (ball_subset_closedBall h)))
  filter_upwards [hC,hKnear,hSnear,hZnear] with c hc hAvoid hS' hZ'
  have hCover:F c '' K⊆(frontier (D c))ᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ hFz
    exact hAvoid z hz (hc hFz)
  have hImg:(F c '' K)⊆D c:=by
    exact ((hKcon.image _ (return_continuous d c n).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hS') hCover).trans
      (TauCeti.connectedComponentIn_subset_of_frontier_subset (hsD c) subset_rfl)
  change Z c∈W c
  rw [hW c]
  have hSub:K⊆F c ⁻¹' D c:=by
    intro z hz
    change F c z∈D c
    exact hImg (mem_image_of_mem _ hz)
  exact (hKcon.subset_connectedComponentIn hS' hSub) hZ'

end GeneralMultibrot.ActualNarrowSourceOpenPersistence
