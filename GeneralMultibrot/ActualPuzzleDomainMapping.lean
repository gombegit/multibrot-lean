/-
True finite marked puzzle domains and actual component-to-component
one-step mapping, critical/noncritical distinction. The full
complement, proper surjectivity and noncritical univalence are proved
from genuine completed exterior rays and polynomial preimages.
-/
module
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualMarkedRayCuts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ExternalRaySegmentShrink GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualPuzzleDomainMapping
set_option maxHeartbeats 3000000

/-- True completed ray family has a closed set representation. -/
theorem completeRaySet_eq_biUnion {d:ℕ} (hd:2≤d) {c:ℂ} {A:Set ℂ}
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)):
    completeRaySet hd c A=⋃u∈A,closedRay (fun p=>globalChi d hd p.1 p.2) c u
      (landingPoint (fun p=>globalChi d hd p.1 p.2) c u):=by
  ext z
  simp only [completeRaySet,mem_setOf_eq,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨u,hu,⟨t,ht,he⟩|hl⟩
    · exact ⟨u,hu,Or.inr ⟨t,ht,he⟩⟩
    · exact ⟨u,hu,Or.inl (landingPoint_eq hl).symm⟩
  · rintro ⟨u,hu,h|⟨t,ht,he⟩⟩
    · exact ⟨u,hu,Or.inr (h.symm ▸ landingPoint_spec (Classical.choose_spec (hL u hu)))⟩
    · exact ⟨u,hu,Or.inl ⟨t,ht,he⟩⟩

/-- Actual finite marked puzzle region is open and bounded. -/
theorem actual_puzzle_region_open_bounded {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:A.Finite) (hNorm:∀u∈A,‖u‖=1)
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)) (R:ℝ):
    IsOpen (puzzleRegion hd c A R)∧Bornology.IsBounded (puzzleRegion hd c A R):=by
  have hC:IsClosed (completeRaySet hd c A):=by
    rw [completeRaySet_eq_biUnion hd hL]
    exact hA.isClosed_biUnion fun u hu=>isClosed_closedRay hd (globalChart d hd) hc (hNorm u hu) (landingPoint_spec (Classical.choose_spec (hL u hu)))
  have hG:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hLt:IsOpen {z:ℂ|greenPotential d c z<R}:=isOpen_lt hG continuous_const
  refine ⟨hLt.inter hC.isOpen_compl,?_⟩
  refine (compact_dynamical_green_sublevel hd c R).isBounded.subset (fun z hz=>?_)
  change greenPotential d c z≤R
  exact (show greenPotential d c z<R from hz.1).le

/-- Each actual finite ray-cut puzzle component is full: its complement
is preconnected. The whole cut joins the positive Green exterior via
every genuine ray, independently of boundary local connectivity. -/
theorem actual_puzzle_component_full {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:A.Finite) (hNorm:∀u∈A,‖u‖=1)
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)) {R:ℝ} (hR:0<R) (x:ℂ):
    IsPreconnected (connectedComponentIn (puzzleRegion hd c A R) x)ᶜ:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let H:Set ℂ:={z|R≤greenPotential d c z}
  let D: Set ℂ:=H∪completeRaySet hd c A
  have hHt:IsConnected H:=connected_positive_green_interval hd hc isConnected_Ici (fun t ht=>hR.trans_le ht)
  have hDclosed:IsClosed D:=by
    refine (isClosed_le continuous_const ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))).union ?_
    rw [completeRaySet_eq_biUnion hd hL]
    exact hA.isClosed_biUnion fun u hu=>isClosed_closedRay hd (globalChart d hd) hc (hNorm u hu) (landingPoint_spec (Classical.choose_spec (hL u hu)))
  have hLconn(u:ℂ)(hu:u∈A):IsPreconnected (closedRay χ c u (landingPoint χ c u)):=by
    let P:=rayPt χ c u '' Ioi (0:ℝ)
    have hP:IsPreconnected P:=isPreconnected_Ioi.image _ (continuousOn_ray hd (globalChart d hd) hc (hNorm u hu))
    have hlim:=landingPoint_spec (Classical.choose_spec (hL u hu))
    have hcl:landingPoint χ c u∈closure P:=by
      apply mem_closure_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨t,ht,rfl⟩
    change IsPreconnected ({landingPoint χ c u}∪P)
    rw [←insert_eq]
    exact hP.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  obtain ⟨w,hw⟩:=hHt.nonempty
  have hDp:IsPreconnected D:=by
    refine isPreconnected_of_forall w ?_
    intro z hz
    rcases hz with hz|hz
    · exact ⟨H,subset_union_left,hw,hz,hHt.isPreconnected⟩
    · rw [completeRaySet_eq_biUnion hd hL] at hz
      obtain ⟨u,hu,hz⟩:=mem_iUnion₂.mp hz
      let Q:=closedRay χ c u (landingPoint χ c u)
      have hQsub:Q⊆completeRaySet hd c A:=by
        rw [completeRaySet_eq_biUnion hd hL]
        exact subset_iUnion₂_of_subset u hu subset_rfl
      have hRz:rayPt χ c u R∈H∩Q:=
        ⟨by change R≤greenPotential d c (rayPt χ c u R);rw [ray_green hd (globalChart d hd) hc (hNorm u hu) hR],Or.inr ⟨R,hR,rfl⟩⟩
      exact ⟨H∪Q,union_subset_union_right _ hQsub,Or.inl hw,Or.inr hz,
        hHt.isPreconnected.union (rayPt χ c u R) hRz.1 hRz.2 (hLconn u hu)⟩
  have hD:IsConnected D:=⟨⟨w,Or.inl hw⟩,hDp⟩
  have hRegion:puzzleRegion hd c A R=Dᶜ:=by ext z;simp [puzzleRegion,D,H,not_le]
  rw [hRegion]
  exact CutTopology.compl_comp_preconn hDclosed hD x

/-- Exact composition of true pulled phase families. -/
theorem pulledPhases_one_more (d n:ℕ) (A:Set ℂ):
    pulledPhases d 1 (pulledPhases d n A)=pulledPhases d (n+1) A:=by
  ext u
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have he:=h.2.2
    change (u^(d^1))^(d^n)∈A at he
    change u^(d^(n+1))∈A
    simpa only [pow_zero,one_mul,pow_one,pow_succ d,mul_comm (d^n) d,pow_mul] using he
  · intro h
    refine ⟨h.1,⟨by simp [pow_one,norm_pow,h.1],?_⟩⟩
    change (u^(d^1))^(d^n)∈A
    have he:u^(d^(n+1))∈A:=h.2
    simpa only [pow_zero,one_mul,pow_one,pow_succ d,mul_comm (d^n) d,pow_mul] using he

/-- True one-step polynomial preimage of the depth-n puzzle region is
exactly depth n+1, at the genuine equipotential scale. -/
theorem actual_puzzle_depth_succ_preimage {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) (A:Set ℂ) (R:ℝ) (n:ℕ):
    criticalIter d c ⁻¹' puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)=
      puzzleRegion hd c (pulledPhases d (n+1) A) (R/(d:ℝ)^(n+1)):=by
  have he:=actual_puzzle_region_preimage_exact hd hc (A:=pulledPhases d n A) (fun u hu=>hu.1) (R/(d:ℝ)^n) 1
  rw [iterate_one,pow_one,pulledPhases_one_more,div_div] at he
  simpa only [pow_succ] using he

/-- All genuine actual depth pieces have proper surjective one-step
mapping onto their parent image pieces; noncritical pieces map
bijectively, and the critical piece is the full preimage if present. -/
theorem actual_puzzle_depth_component_step {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:A.Finite)
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z))
    {R:ℝ} (hR:0<R) (n:ℕ) {x:ℂ}
    (hx:x∈puzzleRegion hd c (pulledPhases d (n+1) A) (R/(d:ℝ)^(n+1))):
    let U:=connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+1) A) (R/(d:ℝ)^(n+1))) x
    let V:=connectedComponentIn (puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)) (criticalIter d c x)
    criticalIter d c '' U=V∧(0∉U→BijOn (criticalIter d c) U V)∧(0∈U→U=criticalIter d c ⁻¹' V):=by
  let B:=puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
  let U:=connectedComponentIn (criticalIter d c ⁻¹' B) x
  let y:=criticalIter d c x
  let V:=connectedComponentIn B y
  have hEq:=actual_puzzle_depth_succ_preimage hd hc A R n
  rw [←hEq] at hx ⊢
  let F:=criticalIter d c
  have hy:y∈B:=hx
  have hnR:0<R/(d:ℝ)^n:=by positivity
  have hFin:(pulledPhases d n A).Finite:=pulledPhases_finite hd hA
  have hNorm:∀u∈pulledPhases d n A,‖u‖=1:=fun _ hu=>hu.1
  have hLand(u:ℂ)(hu:u∈pulledPhases d n A):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=by
    obtain ⟨z,hz⟩:=hL _ hu.2
    obtain ⟨w,_,_,hw⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) hc hu.1 n hz
    exact ⟨w,hw⟩
  have hB:=actual_puzzle_region_open_bounded hd hc hFin hNorm hLand (R/(d:ℝ)^n)
  have hVo:IsOpen V:=hB.1.connectedComponentIn
  have hVb:Bornology.IsBounded V:=hB.2.subset (connectedComponentIn_subset _ _)
  have hVc:IsPreconnected V:=isPreconnected_connectedComponentIn
  have hVf:IsPreconnected Vᶜ:=actual_puzzle_component_full hd hc hFin hNorm hLand hnR y
  have hY:y∈V:=mem_connectedComponentIn hy
  have hI:F '' U=V:=by
    simpa only [U,V,B,F,y,iterate_one,Nat.sub_self,iterate_zero,id_eq,preimage_id] using
      phase_image_component (n:=1) (i:=1) hd c le_rfl hB.1 hB.2 hx
  have hUeq:U=connectedComponentIn (F ⁻¹' V) x:=by
    apply subset_antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (fun z hz=>hI ▸ mem_image_of_mem F hz)
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hY)
        (fun z hz=>connectedComponentIn_subset B y ((connectedComponentIn_subset _ _ : connectedComponentIn (F ⁻¹' V) x⊆F ⁻¹' V) hz))
  have hFull(cV:c∈V):U=F ⁻¹' V:=by
    rw [hUeq]
    exact subset_antisymm (connectedComponentIn_subset _ _)
      ((critical_preimage_connected hd c hVo hVc cV).subset_connectedComponentIn hY subset_rfl)
  change F '' U=V∧(0∉U→BijOn F U V)∧(0∈U→U=F ⁻¹' V)
  refine ⟨hI,?_,?_⟩
  · intro h0
    have hcV:c∉V:=by
      intro hcV
      apply h0
      rw [hFull hcV]
      change criticalIter d c 0∈V
      rwa [PolynomialCovering.criticalIter_zero (by omega)]
    rw [hUeq]
    exact noncritical_component_bijective hd c hVo hVc hVb hVf hcV hY
  · intro h0
    have he:F 0∈V:=hI ▸ mem_image_of_mem F h0
    exact hFull (by rwa [show F 0=c from PolynomialCovering.criticalIter_zero (by omega) c] at he)

/-- Every genuine depth-n puzzle component is nice: no forward
iterate of its true boundary can enter that component. This follows
from the exact region pullback recurrence and actual decreasing cuts,
without assuming Jordan-boundary regularity or dynamical LC. -/
theorem actual_puzzle_component_nice {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:A.Finite)
    (hForward:MapsTo (fun z:ℂ=>z^d) A A)
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z))
    {R:ℝ} (hR:0<R) (n:ℕ) (x:ℂ):
    let B:=puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    let U:=connectedComponentIn B x
    ∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier U) U:=by
  let B:=puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
  let U:=connectedComponentIn B x
  let F:=criticalIter d c
  have hPre:F ⁻¹' B⊆B:=by
    rw [actual_puzzle_depth_succ_preimage hd hc A R n]
    exact actual_depth_puzzle_region_nested hd c hForward hR n
  have hFout:MapsTo F Bᶜ Bᶜ:=fun z hz hz' =>hz (hPre hz')
  have hFin:=pulledPhases_finite hd (n:=n) hA
  have hLand(u:ℂ)(hu:u∈pulledPhases d n A):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=by
    obtain ⟨z,hz⟩:=hL _ hu.2
    obtain ⟨w,_,_,hw⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) hc hu.1 n hz
    exact ⟨w,hw⟩
  have hBo:IsOpen B:=(actual_puzzle_region_open_bounded hd hc hFin (fun u hu=>hu.1) hLand (R/(d:ℝ)^n)).1
  have hUo:IsOpen U:=hBo.connectedComponentIn
  have hCl:closure U⊆U∪Bᶜ:=by simpa only [compl_compl,U] using CutTopology.closure_comp hBo.isClosed_compl x
  have hFr:frontier U⊆Bᶜ:=by
    intro z hz
    rcases hCl (frontier_subset_closure hz) with h|h
    · exact False.elim ((hUo.frontier_eq ▸ hz).2 h)
    · exact h
  change ∀ k:ℕ,Disjoint (F^[k] '' frontier U) U
  intro k
  refine disjoint_left.2 ?_
  rintro z ⟨w,hw,rfl⟩ hz
  exact (hFout.iterate k (hFr hw)) (connectedComponentIn_subset _ _ hz)

end GeneralMultibrot.ActualPuzzleDomainMapping
