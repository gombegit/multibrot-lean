/-
Genuine degree-d child for an arbitrary actual tableau child time,
not just first return. The sole critical step follows from the
full intermediate diagonal avoidance and actual puzzle pullbacks.
-/
module
public import GeneralMultibrot.ActualPrimitiveTableauCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFirstHitCriticalBranch GeneralMultibrot.ActualNiceFirstReturnBranches
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualFirstKingdomStrictNesting
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualValuePhaseRawCore
namespace GeneralMultibrot.ActualShieldedChildBranch
set_option maxHeartbeats 4000000

theorem actual_shielded_central_child_branch {d n r:ℕ} (hd:2≤d) (hr:0<r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0<R)
    (hAvoid:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hSkipTab:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1+r-i)):
    ∃L:LittleReturn d c r,
      L.V=centralPiece hd c b R (n+1)∧L.U=centralPiece hd c b R (n+1+r)∧
      L.U=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀ z∈L.U,∀ i:ℕ, 0 < i→i < r→(criticalIter d c)^[i] z≠0)∧
      Disjoint (closure L.U) (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b)))∧
      ((criticalIter d c)^[r] '' L.U=L.V)∧
      (∀D:Set ℂ,IsCompact D→D⊆L.V→IsCompact (L.U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (∀w∈L.V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}=d) :=by
  let Θ:=actualLandedPhases d hd c b
  let B:=puzzleRegion hd c (pulledPhases d (n+1) Θ) (R/(d:ℝ)^(n+1))
  let V:=connectedComponentIn B 0
  let F:=(criticalIter d c)^[r]
  let U:=connectedComponentIn (F ⁻¹' V) 0
  have hForward:MapsTo (fun u:ℂ=>u^d) Θ Θ:=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  have hFin:Θ.Finite:=actual_fixed_full_portrait_finite hd hc hb
  have hBF:(pulledPhases d (n+1) Θ).Finite:=pulledPhases_finite hd hFin
  have hBL(u:ℂ)(hu:u∈pulledPhases d (n+1) Θ):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hBProps:=actual_puzzle_region_open_bounded hd hc.1 hBF (fun _ hu=>hu.1) hBL (R/(d:ℝ)^(n+1))
  have hBo:IsOpen B:=hBProps.1
  have hVo:IsOpen V:=hBo.connectedComponentIn
  have hVc:IsPreconnected V:=isPreconnected_connectedComponentIn
  have hVb:Bornology.IsBounded V:=hBProps.2.subset (connectedComponentIn_subset _ _)
  have hVf:IsPreconnected Vᶜ:=actual_puzzle_component_full hd hc.1 hBF (fun _ hu=>hu.1) hBL (by positivity:0<R/(d:ℝ)^(n+1)) 0
  have h0V:0∈V:=mem_connectedComponentIn (by
    simpa [B] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (n+1))
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c r)).connectedComponentIn
  have hUb:Bornology.IsBounded U:=(iterate_preimage_bounded hd c r hVb).subset (connectedComponentIn_subset _ _)
  have hImage:F '' U=V:=by
    have he:=phase_image_component (n:=r) (i:=r) hd c le_rfl hVo hVb (a:=0) hRet
    have hComp:connectedComponentIn V (F 0)=V:=subset_antisymm (connectedComponentIn_subset _ _)
      (hVc.subset_connectedComponentIn hRet subset_rfl)
    simpa only [U,F,Nat.sub_self,iterate_zero,id_eq,preimage_id,hComp] using he
  have hUDepth:U=centralPiece hd c b R (n+1+r):=by
    have hVeq:V=connectedComponentIn B (F 0):=connectedComponentIn_eq hRet
    change connectedComponentIn (F ⁻¹' V) 0=centralPiece hd c b R (n+1+r)
    rw [hVeq]
    exact actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R (n+1) r
      (z:=0) (connectedComponentIn_subset _ _ hRet)
  have hNest:U⊆V:=by
    rw [hUDepth]
    exact actual_fixed_central_piece_antitone hd hc.1 hb hR (by omega:n+1≤n+1+r)
  have hSkip:∀z∈U,∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] z≠0:=by
    intro z hz i hi hir he
    let m:=n+1+r-i
    let Bi:=puzzleRegion hd c (pulledPhases d m Θ) (R/(d:ℝ)^m)
    have hI:criticalOrbit d c i∈Bi:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR i m
    have hComp:=actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R m i (z:=0) hI
    have hEq:U=connectedComponentIn (((criticalIter d c)^[i]) ⁻¹' connectedComponentIn Bi (criticalOrbit d c i)) 0:=by
      rw [hUDepth]
      have he:m+i=n+1+r:=by dsimp [m];omega
      simpa only [Bi,centralPiece,criticalOrbit,he] using hComp.symm
    rw [hEq] at hz
    have hzB:((criticalIter d c)^[i]) z∈connectedComponentIn Bi (criticalOrbit d c i):=
      (connectedComponentIn_subset _ _ : connectedComponentIn (((criticalIter d c)^[i]) ⁻¹' connectedComponentIn Bi (criticalOrbit d c i)) 0⊆_) hz
    rw [he] at hzB
    have e:=connectedComponentIn_eq hzB
    have hO:criticalOrbit d c i∈connectedComponentIn Bi 0:=e ▸ mem_connectedComponentIn hI
    exact hSkipTab i hi hir hO
  have hCrit(z:ℂ)(hz:z∈U):cycleMultiplier d c z r=0↔z=0:=by
    constructor
    · intro he
      obtain ⟨i,hi,hi0⟩:=(cycleMultiplier_eq_zero_iff hd c z r).1 he
      by_cases h:i=0
      · simpa [h,orbitPoint] using hi0
      · exact False.elim (hSkip z hz i (Nat.pos_of_ne_zero h) hi hi0)
    · rintro rfl
      exact (cycleMultiplier_eq_zero_iff hd c 0 r).2 ⟨0,hr,by simp [orbitPoint]⟩
  have hProper(D:Set ℂ)(hD:IsCompact D)(hDV:D⊆V):IsCompact (U∩F ⁻¹' D):=
    component_preimage_compact hd c hVo hVb hD hDV
  have hDegree(w:ℂ)(hw:w∈V)(hn:w≠criticalOrbit d c r):
      Nat.card {z:ℂ//z∈U∧F z=w}=d:=critical_return_fiber_natCard hd c hr hVo hVc hVb hVf hRet hSkip hw hn
  have hUAvoid:Disjoint (closure U) (completeRaySet hd c (pulledPhases d (n+r) Θ)):=
    actual_pullback_closure_avoids_old_cut hd hc.1 Θ n r hAvoid 0
  have hCutSub:completeRaySet hd c (pulledPhases d (n+1) Θ)⊆completeRaySet hd c (pulledPhases d (n+r) Θ):=by
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,pulledPhases_mono_depth d hForward (by omega:n+1≤n+r) hu,hz⟩
  have hCap: R/(d:ℝ)^(n+1+r)<R/(d:ℝ)^(n+1):=by
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hdPow:1<(d:ℝ)^r:=one_lt_pow₀ hdR hr.ne'
    have hdD:(d:ℝ)^(n+1)<(d:ℝ)^(n+1+r):=by
      calc
        (d:ℝ)^(n+1)<(d:ℝ)^(n+1)*(d:ℝ)^r:=by
          simpa only [mul_one] using (mul_lt_mul_of_pos_left hdPow (by positivity:0<(d:ℝ)^(n+1)))
        _=(d:ℝ)^(n+1+r):=(pow_add _ _ _).symm
    exact div_lt_div_of_pos_left hR (by positivity) hdD
  have hBelow:closure U⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(n+1+r)}:=by
    apply closure_minimal
    · intro z hz
      rw [hUDepth] at hz
      have hL:greenPotential d c z<R/(d:ℝ)^(n+1+r):=(connectedComponentIn_subset _ _ hz).1
      exact hL.le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hStrict:closure U⊆V:=by
    intro z hz
    have hCl:z∈closure V:=closure_mono hNest hz
    have hComp:closure V⊆V∪Bᶜ:=by simpa only [V,compl_compl] using CutTopology.closure_comp hBo.isClosed_compl (0:ℂ)
    rcases hComp hCl with h|h
    · exact h
    · exfalso
      have hG:greenPotential d c z<R/(d:ℝ)^(n+1):=(hBelow hz).trans_lt hCap
      have hRay:z∈completeRaySet hd c (pulledPhases d (n+1) Θ):=by
        by_contra h'
        exact h ⟨hG,h'⟩
      exact disjoint_left.1 hUAvoid hz (hCutSub hRay)
  have hFr:∀z∈frontier U,F z∉V:=by
    intro z hz hzV
    have hPre:IsOpen (F ⁻¹' V):=hVo.preimage (return_continuous d c r)
    have hComp:closure U⊆U∪(F ⁻¹' V)ᶜ:=by simpa only [U,compl_compl] using CutTopology.closure_comp hPre.isClosed_compl (0:ℂ)
    have hzU: z∈U:=(hComp (frontier_subset_closure hz)).resolve_right (fun he=>he hzV)
    rw [hUo.frontier_eq] at hz
    exact hz.2 hzU
  have hDeriv:∀z∈U,z≠0→deriv F z≠0:=by
    intro z hz hne
    rw [deriv_iterate_eq_cycleMultiplier]
    exact fun h=>hne ((hCrit z hz).1 h)
  let L:LittleReturn d c r:=⟨U,V,hUo,hVo,hUb.isCompact_closure,hStrict,
    (fun z hz=>(connectedComponentIn_subset _ _ : U⊆F ⁻¹' V) hz),hFr,hDeriv⟩
  exact ⟨L,rfl,hUDepth,rfl,hVc,hVb,hVf,hSkip,hUAvoid,hImage,hProper,hDegree⟩

