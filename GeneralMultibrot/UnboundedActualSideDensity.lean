/- Genuine side-ray periodic approximation at every d-adic internal
direction of a satellite center phase. This retains the exact
forward phase and specifies the logarithmic representative. -/
module
public import GeneralMultibrot.UnboundedActualSideAngleApprox
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnboundedActualCenterSideApprox GeneralMultibrot.UnboundedActualSideAngleApprox
open GeneralMultibrot.UnboundedActualPeriodicAngle GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.UnboundedActualSideDensity
set_option maxHeartbeats 2500000

lemma angle_inside_sector_same_phase {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {a b:ℝ} {q:ℂ} (hab:a<b) (hb1:b<a+1)
    (ha:a∈landingAngles d hd c q) (hb:b∈landingAngles d hd c q)
    {y:ℂ} (hy:y∈connectedComponentIn (actualClosedRay hd c a q∪actualClosedRay hd c b q)ᶜ
      (physicalStrip hd c (1,(a+b)/2)))
    {θ:ℝ} (hθ:θ∈landingAngles d hd c y):
    ∃ ϑ∈Ioo a b,phaseAngle ϑ=phaseAngle θ∧ϑ∈landingAngles d hd c y:=by
  let G:=actualClosedRay hd c a q∪actualClosedRay hd c b q
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(a+b)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(b+a+1)/2))
  have ha':Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using ha
  have hb':Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hb
  obtain ⟨hUo,hWo,hDis,_,hEU,hEW⟩:=dynamical_ray_pair_two_components hd hc hab hb1 ha' hb'
  have hland:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 y):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hθ
  obtain ⟨t,htU,ht⟩:=((hland.eventually (hUo.mem_nhds hy)).and self_mem_nhdsWithin).exists
  have ht0:0<t:=ht
  let z:=physicalStrip hd c (t,θ)
  have hzPos:0<greenPotential d c z:=by rw [show z=physicalStrip hd c (t,θ) from rfl,physicalStrip_green hd hc ht0];exact ht0
  have hzCut:z∉G:=connectedComponentIn_subset _ _ htU
  rcases exterior_point_on_one_side hd hc hab hb1 ha' hb' hzPos hzCut with he|he
  · obtain ⟨⟨s,ϑ⟩,⟨hs,hϑ⟩,hz⟩:=he
    obtain ⟨_,k,hk⟩:=(physicalStrip_fibers hd hc ht0 hs).1
      (show physicalStrip hd c (t,θ)=physicalStrip hd c (s,ϑ) from hz.symm)
    change ϑ=θ+(k:ℝ) at hk
    refine ⟨ϑ,hϑ,by rw [hk,phaseAngle_add_int],?_⟩
    rw [hk]
    exact landingAngles_add_int hθ k
  · exact (Set.disjoint_left.mp hDis htU (hEW he)).elim

lemma centered_per_to_sector {d:ℕ} {α:ℝ} (hα:α∈Ioo (-(1/2):ℝ) (1/2)) (h:Per d α):
    ∃ β∈Ioo (0:ℝ) 1,phaseAngle β=phaseAngle α:=by
  by_cases hp:0<α
  · exact ⟨α,⟨hp,by linarith [hα.2]⟩,rfl⟩
  · have hne:α≠0:=fun he=>h.1 (by simp [he,phaseAngle])
    have hlt:α<0:=lt_of_le_of_ne (le_of_not_gt hp) hne
    refine ⟨α+1,⟨by linarith [hα.1],by linarith⟩,?_⟩
    simpa only [Int.cast_one] using phaseAngle_add_int α 1

theorem actual_side_periodic_density {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (ha:a∈landingAngles d hd c (G.H j 1)) (hb:b∈landingAngles d hd c (G.H j 1))
    (hNo:∀ θ∈Ioo a b,θ∉landingAngles d hd c (G.H j 1))
    (hZ:orbitPoint d c 0 j∈connectedComponentIn
      (actualClosedRay hd c a (G.H j 1)∪actualClosedRay hd c b (G.H j 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)))
    {r:ℕ} {w:ℂ} (hw:w^(d^r)=1) {θ:ℝ} (hθ:θ∈landingAngles d hd c (G.H j w))
    (hSide:(phaseAngle θ)^(d^(r*p))=phaseAngle a∨(phaseAngle θ)^(d^(r*p))=phaseAngle b):
    ∃ α∈Icc (-(1/2):ℝ) (1/2),phaseAngle α=w ∧
      ∃ (αs θs:ℕ→ℝ),Tendsto αs atTop (𝓝 α)∧Tendsto θs atTop (𝓝 θ)∧
        ∀ n,αs n∈Ioo (-(1/2):ℝ) (1/2)∧Pair d p hd c G j (αs n) (θs n):=by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have hU:closure (fatouComponent d c ((criticalIter d c)^[j] 0))⊆filledJuliaSet d c:=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hBoundary:∀v:ℂ,‖v‖=1→B.H v∈frontier (filledJuliaSet d c):=by
    intro v hv
    rw [←hB]
    exact GeneralMultibrot.UnboundedShorten.actual_phase_boundary_julia hd hc G hj hv
  have haB:a∈landingAngles d hd c (B.H 1):=by rwa [←hB]
  have hbB:b∈landingAngles d hd c (B.H 1):=by rwa [←hB]
  have hZB:((criticalIter d c)^[j] 0)∈connectedComponentIn
      (actualClosedRay hd c a (B.H 1)∪actualClosedRay hd c b (B.H 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)):=by rwa [←hB]
  have hPairs:=actual_phase_sector_pairs hd hc B hU hBoundary hab hb1 haB hbB hZB
  have hMid:=hPairs (1/2) (by norm_num)
  have hNoB:∀t∈Ioo a b,t∉landingAngles d hd c (B.H 1):=by simpa [hB] using hNo
  have hApprox:∃ σ:ℝ,(σ=a∨σ=b)∧(phaseAngle θ)^(d^(r*p))=phaseAngle σ∧
      ∃ α∈Icc (-(1/2):ℝ) (1/2),phaseAngle α=w∧∃ (u v:ℕ→ℝ),
        Tendsto u atTop (𝓝 α)∧(Tendsto v atTop (𝓝 0)∧σ=a∨Tendsto v atTop (𝓝 1)∧σ=b)∧
        ∀ n,u n∈Ioo (-(1/2):ℝ) (1/2)∧Per d (u n)∧v n∈Ioo (0:ℝ) 1∧phaseAngle (v n)=(phaseAngle (u n))^(d^r):=by
    rcases hSide with h|h
    · obtain ⟨α,hα,hαW,u,v,hu,hv,hV⟩:=actual_right_side_angle_approx hd r hw
      exact ⟨a,Or.inl rfl,h,α,hα,hαW,u,v,hu,Or.inl ⟨hv,rfl⟩,hV⟩
    · obtain ⟨α,hα,hαW,u,v,hu,hv,hV⟩:=actual_left_side_angle_approx hd r hw
      exact ⟨b,Or.inr rfl,h,α,hα,hαW,u,v,hu,Or.inr ⟨hv,rfl⟩,hV⟩
  obtain ⟨σ,hσ,hσPhase,α,hα,hαW,u,v,hu,hV,hUV⟩:=hApprox
  have hChoice:∀n:ℕ,∃t∈Ioo a b,t∈landingAngles d hd c (G.H j (phaseAngle (u n))):=by
    intro n
    obtain ⟨β,hβ,he⟩:=centered_per_to_sector (hUV n).1 (hUV n).2.1
    obtain ⟨t,ht,hL⟩:=hPairs β hβ
    refine ⟨t,ht,?_⟩
    rw [hB,←he]
    exact hL
  choose t ht htL using hChoice
  have hVChoice:∀n:ℕ,∃ z∈Ioo a b,phaseAngle z=(phaseAngle (t n))^(d^(r*p))∧
      z∈landingAngles d hd c (B.H (phaseAngle (v n))):=by
    intro n
    let t':ℝ:=(d:ℝ)^(r*p)*t n
    have hLand:=phase_lands_iterate hd hc.mem_multibrotSet (htL n) (r*p)
    change t'∈landingAngles d hd c ((criticalIter d c)^[r*p] (G.H j (phaseAngle (u n)))) at hLand
    rw [actual_phase_power_return hd hc G hj r (by rw [norm_phaseAngle]),←(hUV n).2.2.2,hB] at hLand
    have hNe:phaseAngle (v n)≠1:=by
      intro he
      obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (show phaseAngle (v n)=phaseAngle 0 by simpa [phaseAngle] using he)
      have hk0:(0:ℝ)<k:=by linarith [(hUV n).2.2.1.1]
      have hk1:(k:ℝ)<1:=by linarith [(hUV n).2.2.1.2]
      exact (by omega:¬((0:ℤ)<k∧k<1)) ⟨by exact_mod_cast hk0,by exact_mod_cast hk1⟩
    have hIn:=actual_phase_inside_sector hd hc.mem_multibrotSet B hU haB hbB hZB (norm_phaseAngle _).le hNe
    obtain ⟨z,hz,he,hL⟩:=angle_inside_sector_same_phase hd hc.mem_multibrotSet hab hb1 haB hbB hIn hLand
    refine ⟨z,hz,?_,hL⟩
    rw [he]
    dsimp [t']
    rw [←phaseAngle_pow]
    push_cast
    rfl
  choose t' ht' ht'P ht'L using hVChoice
  have hEndpoint:=actual_phase_sector_endpoint_limits hd hc B hU hab hb1 haB hNoB hMid
    (fun n=>(hUV n).2.2.1) (fun n=>⟨ht' n,ht'L n⟩)
  have htT:Tendsto t' atTop (𝓝 σ):=by
    rcases hV with ⟨h0,rfl⟩|⟨h1,rfl⟩
    · exact hEndpoint.1 h0
    · exact hEndpoint.2 h1
  obtain ⟨τ,hτ,k,hk,hTL⟩:=isCompact_Icc.tendsto_subseq (x:=t) (fun n=>Ioo_subset_Icc_self (ht n))
  have hu':Tendsto (fun n=>u (k n)) atTop (𝓝 α):=hu.comp hk.tendsto_atTop
  obtain ⟨F,hF,_,hFland⟩:=actual_center_angle_landing hd hc
  have hFc:Continuous (phaseAngle:ℝ→ℂ):=by unfold phaseAngle;fun_prop
  have hFT:Tendsto (fun n=>F (t (k n))) atTop (𝓝 (F τ)):= (hF.tendsto τ).comp hTL
  have hGc:Continuous (fun x:ℝ=>G.H j (phaseAngle x)):=continuousOn_univ.mp
    (by rw [hB];exact B.cont.comp hFc.continuousOn (fun n _=>mem_closedBall_zero_iff.2 (norm_phaseAngle _).le))
  have hGTL:Tendsto (fun n=>G.H j (phaseAngle (u (k n)))) atTop (𝓝 (G.H j w)):=by
    have hh:=(hGc.tendsto α).comp hu'
    rwa [hαW] at hh
  have hLandτ:τ∈landingAngles d hd c (G.H j w):=by
    have hh:=hFT.congr (fun n=>(center_landing_unique hFland).1 (htL (k n)))
    exact (center_landing_unique hFland).2 (tendsto_nhds_unique hh hGTL)
  have hPτ:(phaseAngle τ)^(d^(r*p))=phaseAngle σ:=by
    have hPowc:Continuous (fun x:ℝ=>(phaseAngle x)^(d^(r*p))):=hFc.pow _
    have hPowT: Tendsto (fun n=>(phaseAngle (t (k n)))^(d^(r*p))) atTop (𝓝 ((phaseAngle τ)^(d^(r*p)))):=
      (hPowc.tendsto τ).comp hTL
    have hEq:=((hFc.tendsto σ).comp (htT.comp hk.tendsto_atTop))
    exact tendsto_nhds_unique hPowT (hEq.congr (fun n=>ht'P (k n)))
  have hθτ:phaseAngle τ=phaseAngle θ:=actual_center_ray_phase_inj_iterate hd hc (r*p) hLandτ hθ (hPτ.trans hσPhase.symm)
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hθτ
  let u':ℕ→ℝ:=fun n=>u (k n)
  let t'':ℕ→ℝ:=fun n=>t (k n)-(m:ℝ)
  refine ⟨α,hα,hαW,u',t'',hu',?_,?_⟩
  · have h:=hTL.sub_const (m:ℝ)
    rwa [hm,add_sub_cancel_right] at h
  · intro n
    have hh:=hUV (k n)
    refine ⟨hh.1,hh.2.1.1,hh.2.1.2,?_⟩
    have he:t'' n=t (k n)+((-m:ℤ):ℝ):=by dsimp [t''];push_cast;ring
    rw [he]
    exact landingAngles_add_int (htL (k n)) (-m)

end GeneralMultibrot.UnboundedActualSideDensity
