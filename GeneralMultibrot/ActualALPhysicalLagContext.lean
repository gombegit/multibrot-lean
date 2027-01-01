/- Reconstructed actual lag context (same one fixed normalized hybrid
chart and same original chosen filled time family). The context facts
are proved using the true marked local return, not a fabricated model
or global injectivity of any sewn projection. Pending kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentTimeTower
public import GeneralMultibrot.ActualALSmallLittleReturn
public import GeneralMultibrot.ActualALTrackedNeighborhood
public import GeneralMultibrot.ActualALFixedTailModelTower
public import GeneralMultibrot.ActualALPLRestrictionEmbedding
public import GeneralMultibrot.ActualALModelFilledPair
public import GeneralMultibrot.ActualGenericPuzzleJordan

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSmallLittleReturn GeneralMultibrot.ActualAKLSGlobalHybridChart
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualNestedBushInverse GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALStageBushDynamics GeneralMultibrot.ActualALTrackedNeighborhood
open GeneralMultibrot.ActualALFixedTailModelTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.UnboundedEquipotentialRiemann
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}

structure PhysicalLagSupport (G:StageCyclicData T j)(V:Set ℂ) where
  a:ℂ
  ha:a∈RepellingInfinite d
  J:ℂ≃ₜℂ
  zero:J 0=0
  beltrami:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic J beltrami
  slope:ℂ
  slopeNe:slope≠0
  slopeLim:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 slope)
  H:ℝ
  pos:0<H
  P:MarkedReturnData d (towerPeriod base T.q (j+1)) c
  fill:littleFill P.L=sourceZero T j
  image:J '' littleFill P.L=filledJuliaSet d a
  conjugacy:∀z∈P.L.U,J ((criticalIter d c)^[towerPeriod base T.q (j+1)] z)=criticalIter d a (J z)
  Ueq:P.L.U=J⁻¹'{z:ℂ|greenPotential d a z<H/(d:ℝ)}
  Veq:P.L.V=J⁻¹'{z:ℂ|greenPotential d a z<H}
  Vsub:P.L.V⊆V
  noOther:Disjoint P.L.V ((⋃i,actualFlower G.R.L i)\G.K 0)

structure PhysicalLagContext (G:StageCyclicData T j)(V:Set ℂ)
    (A₀:FilledEnd (G.Y V 0) (G.K 0))(N:ℕ) where
  support:PhysicalLagSupport G V
  time:CoherentTimeTower G V A₀
  relativeCap:∀t,G.K t=relativeBush support.P.L (G.K 0) t
  capSub:∀t,G.K t⊆littleFill support.P.L
  earlier:∀s t,G.K (s+t)∩((criticalIter d c)^[towerPeriod base T.q (j+1)*s])⁻¹'(⋃i,actualFlower G.R.L i)=G.K s

variable {G:StageCyclicData T j}{V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}

theorem PhysicalLagContext.baseCap (A:PhysicalLagContext G V A₀ N):G.K 0=actualFlower G.R.L G.center:=G.baseCap

theorem PhysicalLagContext.zero (A:PhysicalLagContext G V A₀ N):(0:ℂ)∈G.K 0:=by
  rw [G.baseCap]
  exact G.centerZero

/-- The same physical cap at every depth has exactly the full model
preimage, and all finite iterates commute on every selected compact. -/
theorem PhysicalLagContext.normalized_iterate (A:PhysicalLagContext G V A₀ N):
    (∀k,G.K k⊆littleFill A.support.P.L)∧
    (∀k,A.support.J '' G.K k=((criticalIter d A.support.a)^[k])⁻¹'(A.support.J '' G.K 0))∧
    (∀ k r z,z∈G.K k→A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*r] z)=
      (criticalIter d A.support.a)^[r] (A.support.J z)):=by
  let J:=A.support.J
  let F:ℂ→ℂ:=(criticalIter d c)^[towerPeriod base T.q (j+1)]
  let g:=criticalIter d A.support.a
  let P:=A.support.P.L
  have hFin:∀r z,z∈littleFill P→J ((F^[r]) z)=g^[r] (J z):=by
    intro r;induction r with
    | zero=>intro z hz;rfl
    | succ r ih=>
      intro z hz
      rw [iterate_succ_apply',iterate_succ_apply']
      rw [A.support.conjugacy _ (littleFill_subset_U P ((show MapsTo F (littleFill P) (littleFill P) from fun _ hz=>littleFill_return_invariant P hz).iterate r hz)),ih _ hz]
  have hPre:∀r z,z∈littleFill P→(F^[r]) z∈G.K 0→z∈relativeBush P (G.K 0) r:=by
    intro r;induction r with
    | zero=>intro z hz hF;simpa only [relativeBush,iterate_zero,id_eq] using hF
    | succ r ih=>
      intro z hz hF
      change z∈P.U∩F⁻¹' relativeBush P (G.K 0) r
      refine ⟨littleFill_subset_U P hz,ih (F z) (littleFill_return_invariant P hz) ?_⟩
      rw [←iterate_succ_apply];exact hF
  refine ⟨A.capSub,?_,?_⟩
  · intro k
    ext w;constructor
    · rintro ⟨z,hz,rfl⟩
      change g^[k] (J z)∈J '' G.K 0
      rw [←hFin _ _ (A.capSub k hz)]
      have he:=relativeBush_eq_prefix P (G.K 0) k
      have hz' : z∈openReturnPrefix P k∩(F^[k])⁻¹'G.K 0 := by
        rw [←he,←A.relativeCap k]
        exact hz
      exact mem_image_of_mem _ hz'.2
    · intro hw
      have hB:J '' G.K 0⊆filledJuliaSet d A.support.a:=by rw [←A.support.image];exact image_mono (A.capSub 0)
      have hJ:w∈filledJuliaSet d A.support.a:=by
        have hm:MapsTo g (filledJuliaSet d A.support.a)ᶜ (filledJuliaSet d A.support.a)ᶜ:=by
          intro z hz hz'
          have hPreimage : z ∈ (criticalIter d A.support.a) ⁻¹' filledJuliaSet d A.support.a := hz'
          rw [preimage_filledJuliaSet hd A.support.a] at hPreimage
          exact hz hPreimage
        by_contra he
        exact hm.iterate k he (hB hw)
      obtain ⟨z,hz,rfl⟩:=A.support.image.symm ▸ hJ
      refine ⟨z,?_,rfl⟩
      rw [A.relativeCap k]
      apply hPre k z hz
      obtain ⟨v,hv,he⟩:=hw
      rw [←hFin _ _ hz] at he
      exact J.injective he ▸ hv
  · intro k r z hz
    rw [iterate_mul]
    exact hFin _ _ (A.capSub k hz)

/-- Construct one actual fixed normalized support in the original
physical equipotential, excluding the other old compact bushes. -/
theorem actual_AL_physical_lag_support (G:StageCyclicData T j)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (L:TrackedReturn d hd c (towerPeriod base T.q (j+1)))(hL:littleFill L.L=sourceZero T j)
    {V:Set ℂ}(hVo:IsOpen V)(hLV:sourceZero T j⊆V):
    Nonempty (PhysicalLagSupport G V):=by
  let n:=towerPeriod base T.q (j+1)
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let Z:=⋃i,actualFlower G.R.L i
  obtain ⟨h0,hBL,hBZ,hB,hBad,hDis,hFB,hNo⟩:=actual_AL_stage_central_bush_dynamics T hE j
  have hB0:G.K 0=sourceFlower T (j+1) 0:=G.baseCap.trans G.centerEq
  have hBad':IsClosed (Z\G.K 0):=by
    change IsClosed ((⋃i,actualFlower G.R.L i)\G.K 0)
    rw [hB0,G.whole]
    exact hBad.isClosed
  have hDis':Disjoint (sourceZero T j) (Z\G.K 0):=by
    change Disjoint (sourceZero T j) ((⋃i,actualFlower G.R.L i)\G.K 0)
    rw [hB0,G.whole]
    exact hDis
  let O:=V∩(Z\G.K 0)ᶜ
  have hO:IsOpen O:=hVo.inter hBad'.isOpen_compl
  have hLO:littleFill L.L⊆O:=fun z hz=>⟨hLV (hL ▸ hz),fun he=>disjoint_left.1 hDis' (hL ▸ hz) he⟩
  obtain ⟨M,b,α,hQC,hα,hSlope⟩:=actual_global_normalized_model_chart_exists hd G.per.1 hc L
  let J:=hQC.1.1.homeomorph M.J
  have hJ:EqOn J M.J univ:=fun _ _=>rfl
  obtain ⟨H,hH,R,hX,hY,hVO,hFill,hRU,hUS,hVS,hVB,hProp,hSurj,hCard⟩:=
    actual_AL_smaller_little_return hd L.L M.ha.1 J M.Img M.Vo M.KV M.VU hO hLO M.Conj
  have hJO:J 0=0:=(hJ (mem_univ 0)).trans M.J0
  have hConj(z:ℂ)(hz:z∈R.U):J (F z)=criticalIter d M.a (J z):=by
    rw [hJ (mem_univ (F z)),hJ (mem_univ z)]
    exact M.Conj z (hRU hz)
  have h0R:0∈littleFill R:=hFill.symm ▸ L.h0
  have hUZ:R.U⊆F⁻¹'R.V:=R.maps
  have hComp:R.U=connectedComponentIn (F⁻¹'R.V) 0:=by
    have hMem:0∈R.U:=littleFill_subset_U R h0R
    refine (hUS.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hMem hUZ).antisymm ?_
    let D:=connectedComponentIn (F⁻¹'R.V) 0
    have hD:(D∩R.U).Nonempty:=⟨0,mem_connectedComponentIn (hUZ hMem),hMem⟩
    apply (isPreconnected_connectedComponentIn : IsPreconnected D).subset_of_closure_inter_subset R.Uopen hD
    intro z hz
    by_contra he
    have hzF : z ∈ F ⁻¹' R.V := connectedComponentIn_subset (F ⁻¹' R.V) 0 hz.2
    exact R.frontierAvoid z (by rw [R.Uopen.frontier_eq];exact ⟨hz.1,he⟩) hzF
  have hModelJordan:=actual_green_cap_jordan hd M.ha.1 hH
  have hModelFull:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier
    hModelJordan.isOpen hModelJordan.isJordanCurve_frontier.isConnected.isPreconnected
  have hVfull:IsPreconnected R.Vᶜ:=by
    rw [hY,show (J⁻¹' {z:ℂ|greenPotential d M.a z<H})ᶜ=J.symm '' {z:ℂ|greenPotential d M.a z<H}ᶜ from by
      ext z;constructor
      · intro hz;exact ⟨J z,hz,J.symm_apply_apply _⟩
      · rintro ⟨w,hw,rfl⟩
        change J (J.symm w) ∉ {z:ℂ|greenPotential d M.a z<H}
        rwa [J.apply_symm_apply]]
    exact hModelFull.image J.symm J.symm.continuous.continuousOn
  let P:MarkedReturnData d n c:=⟨R,hComp,hVS.isPathConnected.isConnected.isPreconnected,hVB,hVfull,
    fun z hz=>L.hSkip z (M.VU (hRU hz)),h0R⟩
  have hImg:J '' littleFill R=filledJuliaSet d M.a:=by
    rw [hFill]
    exact M.Img
  have hOut:R.V⊆O:=subset_closure.trans (hVO.trans inter_subset_right)
  exact ⟨⟨M.a,M.ha,J,hJO,b,hQC,α,hα,hSlope,H,hH,P,hFill.trans hL,hImg,hConj,hX,hY,
    fun z hz=>(hOut hz).1,disjoint_left.2 (fun z hz=> (hOut hz).2)⟩⟩

theorem actual_AL_physical_lag_context (G:StageCyclicData T j)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (L:TrackedReturn d hd c (towerPeriod base T.q (j+1)))(hL:littleFill L.L=sourceZero T j)
    {H:ℝ}(hH:0<H)(hLV:sourceZero T j⊆{z:ℂ|greenPotential d c z<H})
    (A₀:FilledEnd (G.Y {z:ℂ|greenPotential d c z<H} 0) (G.K 0))(N:ℕ):
    Nonempty (PhysicalLagContext G {z:ℂ|greenPotential d c z<H} A₀ N):=by
  obtain ⟨hVo,_,_⟩:=actual_green_sublevel_properties hd hc.1 hH
  obtain ⟨P⟩:=actual_AL_physical_lag_support G hE hc L hL hVo hLV
  obtain ⟨time⟩:=actual_AL_coherent_time_tower G hE hc P.P P.fill hH A₀
  obtain ⟨hCap,hSub,hLater⟩:=actual_AL_stage_relative_caps G hE P.P P.fill
  exact ⟨⟨P,time,hCap,hSub,hLater⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
