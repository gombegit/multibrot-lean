/-
Actual immediate-shallower cut avoidance propagates through every
positive pullback. A true nice puzzle piece whose closure avoids the
whole preceding depth cut has genuine strictly compactly nested
central first-return PL branches, with the same avoidance at the
new depth. Starting at the noncentral first kingdom this is the
principal nest compactness mechanism, independent of any modulus.
-/
module
public import GeneralMultibrot.ActualNoncentralFirstKingdom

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
namespace GeneralMultibrot.ActualPrimitiveNestCutAvoidance
set_option maxHeartbeats 4000000

theorem pulledPhases_add_exact (d n r:ℕ) (A:Set ℂ):
    pulledPhases d r (pulledPhases d n A)=pulledPhases d (n+r) A:=by
  ext u
  simp only [pulledPhases,mem_setOf_eq]
  constructor
  · rintro ⟨hu,_,hP⟩
    exact ⟨hu,by simpa [pow_add,←pow_mul,Nat.mul_comm] using hP⟩
  · rintro ⟨hu,hP⟩
    refine ⟨hu,by simp [norm_pow,hu],?_⟩
    simpa [pow_add,←pow_mul,Nat.mul_comm] using hP

theorem pulledPhases_mono_depth (d:ℕ) {A:Set ℂ} (hFwd:MapsTo (fun u:ℂ=>u^d) A A) {m n:ℕ} (hmn:m≤n):
    pulledPhases d m A⊆pulledPhases d n A:=by
  have hMono:Monotone (fun k=>pulledPhases d k A):=monotone_nat_of_le_succ (fun k u hu=>by
    refine ⟨hu.1,?_⟩
    rw [pow_succ,pow_mul]
    exact hFwd hu.2)
  exact hMono hmn

theorem actual_depth_cut_preimage {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    (A:Set ℂ) (n r:ℕ):
    ((criticalIter d c)^[r]) ⁻¹' completeRaySet hd c (pulledPhases d n A)=
      completeRaySet hd c (pulledPhases d (n+r) A):=by
  rw [completeRaySet_preimage_exact hd hc (A:=pulledPhases d n A) (fun u hu=>hu.1),pulledPhases_add_exact]

/-- Suppose closure of a true target is disjoint from its immediately
shallower whole cut. Any genuine r-fold inverse component has the
corresponding exact cut-avoidance property at its new level. -/
theorem actual_pullback_closure_avoids_old_cut {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    (A:Set ℂ) (n r:ℕ) {V:Set ℂ} (hAvoid:Disjoint (closure V) (completeRaySet hd c (pulledPhases d n A)))
    (a:ℂ):
    Disjoint (closure (connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a))
      (completeRaySet hd c (pulledPhases d (n+r) A)):=by
  let F:=(criticalIter d c)^[r]
  let U:=connectedComponentIn (F ⁻¹' V) a
  have hImg:F '' U⊆V:=by
    rintro w ⟨z,hz,rfl⟩
    exact (connectedComponentIn_subset _ _ : U⊆F ⁻¹' V) hz
  apply disjoint_left.2
  intro z hz hCut
  have hCl:F z∈closure V:=closure_mono hImg (image_closure_subset_closure_image (return_continuous d c r) ⟨z,hz,rfl⟩)
  have hCut':F z∈completeRaySet hd c (pulledPhases d n A):=by
    change z∈F ⁻¹' completeRaySet hd c (pulledPhases d n A)
    rwa [actual_depth_cut_preimage hd hc A n r]
  exact disjoint_left.1 hAvoid hCl hCut'

/-- A genuine positive-depth cut-avoiding central puzzle piece has
strictly compactly nested first-return branches and propagates
the same immediate-old-cut avoidance to its next central domain. -/
theorem actual_primitive_central_first_return_branch {d n r:ℕ} (hd:2≤d) (hr:0<r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0<R)
    (hAvoid:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1)):
    ∃L:LittleReturn d c r,
      L.V=centralPiece hd c b R (n+1)∧L.U=centralPiece hd c b R (n+1+r)∧
      L.U=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀ z∈L.U,∀ i:ℕ, 0 < i→i < r→(criticalIter d c)^[i] z≠0)∧
      Disjoint (closure L.U) (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b))) :=by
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
  have hNice:∀j:ℕ,Disjoint ((criticalIter d c)^[j] '' frontier V) V:=
    actual_puzzle_component_nice hd hc.1 hFin hForward (fun u hu=>⟨b,hu.2⟩) hR (n+1) 0
  obtain ⟨hUo,hUc,hUb,h0U,hImage,hSkip,hProper,hCrit,hUnique,hDegree⟩:=
    actual_first_hit_critical_branch hd hr c hVo hVc hVb hVf hRet hFirst
  have hNest:U⊆V:=(actual_nice_first_return_component hd hr c hVo hVb hNice h0V hRet hFirst).1
  have hUDepth:U=centralPiece hd c b R (n+1+r):=by
    have hVeq:V=connectedComponentIn B (F 0):=connectedComponentIn_eq hRet
    change connectedComponentIn (F ⁻¹' V) 0=centralPiece hd c b R (n+1+r)
    rw [hVeq]
    exact actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R (n+1) r
      (z:=0) (connectedComponentIn_subset _ _ hRet)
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
  exact ⟨L,rfl,hUDepth,rfl,hVc,hVb,hVf,hSkip,hUAvoid⟩

end GeneralMultibrot.ActualPrimitiveNestCutAvoidance
