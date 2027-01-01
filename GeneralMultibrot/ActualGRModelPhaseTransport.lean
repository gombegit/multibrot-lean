/- One genuine satellite divider inside the old central little fill
retains its exact relative point and phase period after arbitrary
actual global hybrid-coordinate conjugacy. The noncollapse is based
on genuine material on both sides of EVERY source incident pair,
not a degree-two tuning code or a guessed model branch. -/
module
public import GeneralMultibrot.ActualGRForwardNestedReturn
public import GeneralMultibrot.ActualArbitraryPairTwoSided
public import GeneralMultibrot.ActualChildReturnGapAssignment
public import GeneralMultibrot.ActualHybridPreperiodicAccess
public import GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualArbitraryPairTwoSided GeneralMultibrot.ActualChildReturnGapAssignment
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualHybridAccessSeparation
open GeneralMultibrot.ActualHybridPeriodicAccess GeneralMultibrot.ActualHybridPreperiodicAccess
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualGRModelPhaseTransport
set_option maxHeartbeats 2200000

/-- Full circular phase limits of any two distinct global co-landing
rays cannot agree if every actual adjacent gap has material of
the source old little fill in its physical interior. -/
theorem actual_model_phase_pair_injective {d p N:ℕ}(hd:2≤d)
    {c a b:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p)(hμ:cycleMultiplier d c b p≠0)(hN:0<N)
    {θ₀:ℝ}(hθ₀:θ₀∈landingAngles d hd c b)(hθ₀Per:(phaseAngle θ₀)^(d^N)=phaseAngle θ₀)
    {K V:Set ℂ}(hK:IsCompact K)(hb:b∈K)(hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V)(hKV:K⊆V)(J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    (hAdj:∀A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→b∈closure (K∩inside hd c b A B))
    {u v ϕ ψ:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(huv:u≠v)(hϕ:‖ϕ‖=1)(hψ:‖ψ‖=1)
    (huLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 b))
    (hϕLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a ϕ) (𝓝[>] 0) (𝓝 (J b)))
    (hϕLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 ϕ))
    (hψLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c v t))) (𝓝[>] 0) (𝓝 ψ)):
    ϕ≠ψ:=by
  obtain ⟨A,hA⟩:=exists_real_angle hu
  obtain ⟨B₀,hB₀⟩:=exists_real_angle hv
  obtain ⟨k,hAB,hB1⟩:=normalize_angle_interval A B₀
  let B:=B₀+k
  have hB:phaseAngle B=v:=by dsimp[B];rw [phaseAngle_add_int,hB₀]
  have hAB':A<B:=lt_of_le_of_ne hAB (fun he=>huv (hA.symm.trans ((congrArg phaseAngle he).trans hB)))
  have hAland:A∈landingAngles d hd c b:=by change Tendsto (rayPt _ c (phaseAngle A)) _ _;rw [hA];exact huLand
  have hBland:B∈landingAngles d hd c b:=by change Tendsto (rayPt _ c (phaseAngle B)) _ _;rw [hB];exact hvLand
  obtain ⟨hI,hO⟩:=actual_periodic_vertex_any_pair_two_sided hd hc hp hμ hN hθ₀ hθ₀Per hAdj hAB' hB1 hAland hBland
  have hSides : (K∩inside hd c b A B).Nonempty ∧ (K∩outside hd c b A B).Nonempty :=by
    constructor
    · exact closure_nonempty_iff.1 ⟨b,hI⟩
    · exact closure_nonempty_iff.1 ⟨b,hO⟩
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAland
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hBland
  apply transferred_phases_distinct_of_two_sides hd hc ha hAB' hB1 hAL hBL hK hb hKG hVo hKV
    J.continuous.continuousOn J.injective.injOn (fun W hWo _=>J.isOpenMap W hWo) hImg hϕ hψ hϕLand _ _ hSides
  · simpa only [physicalStrip_eq_angle_ray,hA] using hϕLim
  · simpa only [physicalStrip_eq_angle_ray,hB] using hψLim

/-- Exact relative physical point-period under the true n-return
conjugacy, on its actual little filled set. -/
theorem actual_model_exact_point_period {d n m:ℕ}(hn:0<n)(hm:0<m)
    {c a b:ℂ}(P:MarkedReturnData d n c)(hb:b∈littleFill P.L)
    (hp:ExactPeriodicPoint d c b (n*m))(J:ℂ≃ₜℂ)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)):
    ExactPeriodicPoint d a (J b) m:=by
  let F:=(criticalIter d c)^[n]
  let f:=criticalIter d a
  have hInv:MapsTo F (littleFill P.L) (littleFill P.L):=fun _ hz=>littleFill_return_invariant P.L hz
  have hIter:∀j:ℕ,f^[j] (J b)=J ((criticalIter d c)^[n*j] b):=by
    intro j
    have he:∀k:ℕ,f^[k] (J b)=J (F^[k] b):=by
      intro k;induction k with
      | zero=>rfl
      | succ k ih=>rw [iterate_succ_apply',iterate_succ_apply',ih,hConj _ (littleFill_subset_U P.L ((hInv.iterate k) hb))]
    rw [he j,Function.iterate_mul]
  have hFix:IsPeriodicPt f m (J b):=by
    change f^[m] (J b)=J b
    rw [hIter m]
    exact congrArg J hp.periodic.2
  have hPos:=hFix.minimalPeriod_pos hm
  refine ⟨hm,le_antisymm (hFix.minimalPeriod_le hm) ?_⟩
  have he: (criticalIter d c)^[n*(minimalPeriod f (J b))] b=b:=by
    apply J.injective
    rw [←hIter,iterate_minimalPeriod]
  have hle := (show IsPeriodicPt (criticalIter d c) (n*(minimalPeriod f (J b))) b from he).minimalPeriod_le (Nat.mul_pos hn hPos)
  rw [hp.2] at hle
  exact Nat.le_of_mul_le_mul_left hle hn

/-- True all-degree preservation of the exact source satellite
denominator under old hybrid coordinates, using all marker gap
material from the actual deeper child. -/
theorem actual_relative_satellite_phase_pair {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hq:2≤q)
    {c a b:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈multibrotSet d)
    (P:MarkedReturnData d n c)(Old:MarkedReturnData d (n*m) c)(Child:MarkedReturnData d ((n*m)*q) c)
    (hOld:littleFill Old.L⊆littleFill P.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hb:b∈littleFill Child.L)(hp:ExactPeriodicPoint d c b (n*m))
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd c b)(hφ:φ∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle φ)
    (hPer:(phaseAngle θ)^(d^((n*m)*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→(n*m)*q≤j)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a):
    ExactPeriodicPoint d a (J b) m ∧
      ∃ A B:ℝ,A∈landingAngles d hd a (J b)∧B∈landingAngles d hd a (J b)∧
        phaseAngle A≠phaseAngle B ∧
        (phaseAngle A)^(d^(m*q))=phaseAngle A ∧
        (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→m*q≤j):=by
  let K:=littleFill P.L
  let V:=P.L.V
  have hbK:b∈K:=hOld (hChild hb)
  have hUV:P.L.U⊆V:=subset_closure.trans P.L.closureIn
  have hKV:K⊆V:=(littleFill_subset_U P.L).trans hUV
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn P.L
    (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hQ:0<m*q:=Nat.mul_pos hm (by omega)
  have hN:0<(n*m)*q:=Nat.mul_pos (Nat.mul_pos hn hm) (by omega)
  have hRep:1<‖cycleMultiplier d c b (n*m)‖:=hc.2.1 b _ hp.periodic
  have hμ:cycleMultiplier d c b (n*m)≠0:=norm_ne_zero_iff.1 (by linarith)
  have hAdj₀:= (actual_child_return_assigns_all_gaps_and_two_sides hd hq hc.1 hp hRep Old.L Child.L Child.component
    Child.connected Child.bounded Child.full Child.skip Child.zero
    (show b∈((criticalIter d c)^[0]) '' littleFill Child.L from by simpa using hb)
    (show ((criticalIter d c)^[0]) '' littleFill Child.L⊆littleFill Old.L from by simpa using hChild) hθ hPer hMin).2
  have hAdj:∀A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→b∈closure (K∩inside hd c b A B):=by
    intro A B hG hB1
    exact closure_mono (inter_subset_inter_left _ hOld) (hAdj₀ A B hG hB1).1
  have hφPer:= (actual_orbit_angle_exact_period hd hc.1 hp hμ hN hθ hPer hMin 0
    (show φ∈landingAngles d hd c (orbitPoint d c b 0) by simpa [orbitPoint] using hφ)).1
  have hpθ:(phaseAngle θ)^(d^(n*(m*q)))=phaseAngle θ:=by simpa only [Nat.mul_assoc] using hPer
  have hpφ:(phaseAngle φ)^(d^(n*(m*q)))=phaseAngle φ:=by simpa only [Nat.mul_assoc] using hφPer
  obtain ⟨u,hu,huPer,huLim,huLand⟩:=hybrid_periodic_ray_transfer hd hn hQ hc.1 ha P.L
    J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg
    hbK (norm_phaseAngle θ) hpθ hθ
  obtain ⟨v,hv,hvPer,hvLim,hvLand⟩:=hybrid_periodic_ray_transfer hd hn hQ hc.1 ha P.L
    J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg
    hbK (norm_phaseAngle φ) hpφ hφ
  have hUV':u≠v:=actual_model_phase_pair_injective hd hc.1 ha hp hμ hN hθ hPer (littleFill_isCompact P.L)
    hbK hKG P.L.Vopen hKV J hImg hAdj (norm_phaseAngle θ) (norm_phaseAngle φ) hNe hu hv
    hθ hφ huLand huLim hvLim
  have hExact:=actual_model_exact_point_period hn hm P hbK hp J hConj
  obtain ⟨A,hA⟩:=exists_real_angle hu
  obtain ⟨B,hB⟩:=exists_real_angle hv
  refine ⟨hExact,A,B,?_,?_,?_,?_,?_⟩
  · change Tendsto (rayPt _ a (phaseAngle A)) _ _;rw [hA];exact huLand
  · change Tendsto (rayPt _ a (phaseAngle B)) _ _;rw [hB];exact hvLand
  · rwa [hA,hB]
  · rwa [hA]
  · intro j hj hjP
    rw [hA] at hjP
    let u₀:=phaseAngle θ
    let w:=u₀^(d^(n*j))
    have hPeriod:u₀^(d^(n*(j+m*q)))=u₀^(d^(n*j)):=by
      rw [Nat.mul_add,pow_add,mul_comm (d^(n*j)) (d^(n*(m*q))),pow_mul]
      change ((phaseAngle θ)^(d^(n*(m*q))))^(d^(n*j))=_
      rw [hpθ]
    obtain ⟨p',v',hp',hv',hPV,hVPer,hPLim,hVLim,hPLand,hVLand⟩:=hybrid_preperiodic_ray_transfer
      (m:=j) (q:=m*q) hd hn hQ hc.1 ha P.L J.continuous.continuousOn J.injective.injOn P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg hbK (norm_phaseAngle θ) hPeriod hθ
    have hpEq:p'=u:=tendsto_nhds_unique hPLim huLim
    have hvEq:v'=u:=by rw [←hPV,hpEq,hjP]
    let F:=((criticalIter d c)^[n])
    have hFb:F^[j] b=b:=J.injective (tendsto_nhds_unique (by simpa only [hvEq] using hVLand) huLand)
    have hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 b):=by
      have h:=image_ray_lands hd (globalChart d hd) hc.1 (norm_phaseAngle θ) (n*j) hθ
      change Tendsto (rayPt _ c w) _ (𝓝 ((criticalIter d c)^[n*j] b)) at h
      rw [Function.iterate_mul,hFb] at h
      exact h
    have hw:‖w‖=1:=by simp [w,u₀,norm_pow,norm_phaseAngle]
    have hwEq:w=u₀:=by
      by_contra hne
      have h:=actual_model_phase_pair_injective hd hc.1 ha hp hμ hN hθ hPer (littleFill_isCompact P.L)
        hbK hKG P.L.Vopen hKV J hImg hAdj (norm_phaseAngle θ) hw (Ne.symm hne) hu hv'
        hθ hLand huLand huLim hVLim
      exact h hvEq.symm
    have hLe:((n*m)*q)≤n*j:=hMin (n*j) (Nat.mul_pos hn hj) hwEq
    rw [Nat.mul_assoc] at hLe
    exact Nat.le_of_mul_le_mul_left hLe hn
end GeneralMultibrot.ActualGRModelPhaseTransport
