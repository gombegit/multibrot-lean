/- Actual fixed-star regions for the nonreturning Yoccoz case.
Retain precisely the complete rays landing at the fixed mark; remove
all other actual depth-n pulled rays. No boundary LC assumption. -/
module
public import GeneralMultibrot.ActualNonreturnValueBranches
public import GeneralMultibrot.ActualPuzzlePreperiodicStars
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualUniqueDividingFixedPoint GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualPrimitiveFirstKingdomCompact GeneralMultibrot.ActualFirstKingdomStrictNesting
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualRepellingFixedStar
set_option maxHeartbeats 1800000

def starRemoved {d:ℕ}(hd:2≤d)(c b:ℂ)(n:ℕ):Set ℂ:=
  pulledPhases d n (actualLandedPhases d hd c b)\actualLandedPhases d hd c b

def starRegion {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(n:ℕ):Set ℂ:=
  puzzleRegion hd c (starRemoved hd c b n) (R/(d:ℝ)^n)

def fixedStar {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(n:ℕ):Set ℂ:=
  connectedComponentIn (starRegion hd c b R n) b

lemma fixedStar_props {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ):
    b∈fixedStar hd c b R n∧IsOpen (fixedStar hd c b R n)∧
    IsPreconnected (fixedStar hd c b R n)∧Bornology.IsBounded (fixedStar hd c b R n)∧
    IsPreconnected (fixedStar hd c b R n)ᶜ:=by
  let Θ:=actualLandedPhases d hd c b
  let A:=starRemoved hd c b n
  have hFin:A.Finite:=(pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)).subset sdiff_subset
  have hNorm:∀u∈A,‖u‖=1:=fun _ hu=>hu.1.1
  have hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>pulled_initial_portrait_lands hd hc.1 hu.1
  have hB:b∈filledJuliaSet d c:=periodicPoint_bounded_orbit hb.periodic
  have hOff:b∉completeRaySet hd c A:=by
    rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 (hNorm u hu) ht (he.symm ▸ hB)
    · exact hu.2 ⟨hNorm u hu,hLand⟩
  have hm:b∈starRegion hd c b R n:=by
    refine ⟨?_,hOff⟩
    change greenPotential d c b<R/(d:ℝ)^n
    rw [greenPotential_zero_of_mem_filled hd hB]
    positivity
  have hP:=actual_puzzle_region_open_bounded hd hc.1 hFin hNorm hL (R/(d:ℝ)^n)
  exact ⟨mem_connectedComponentIn hm,hP.1.connectedComponentIn,isPreconnected_connectedComponentIn,
    hP.2.subset (connectedComponentIn_subset _ _),
    actual_puzzle_component_full hd hc.1 hFin hNorm hL (by positivity:0<R/(d:ℝ)^n) b⟩

lemma fixedStar_antitone {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R):
    Antitone (fixedStar hd c b R):=by
  let Θ:=actualLandedPhases d hd c b
  have hForward:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  intro n m hnm
  apply connectedComponentIn_mono
  intro z hz
  refine ⟨?_,?_⟩
  · have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact hz.1.trans_le (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ hdR hnm))
  · rintro ⟨u,hu,hL⟩
    exact hz.2 ⟨u,⟨pulledPhases_mono_depth d hForward hnm hu.1,hu.2⟩,hL⟩

/-- The actual forward polynomial maps a deeper fixed star into its
immediate predecessor because no retained fixed ray can map into a
removed (non-fixed-mark) ray. -/
theorem fixedStar_map {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ):
    MapsTo (criticalIter d c) (fixedStar hd c b R (n+1)) (fixedStar hd c b R n):=by
  let Θ:=actualLandedPhases d hd c b
  let F:=criticalIter d c
  have hFix:F b=b:=hb.periodic.2
  have hForward:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hB: b∈fixedStar hd c b R (n+1):=(fixedStar_props hd hc hb hR (n+1)).1
  have hSub:F '' fixedStar hd c b R (n+1)⊆starRegion hd c b R n:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzR:=connectedComponentIn_subset _ _ hz
    refine ⟨?_,?_⟩
    · change greenPotential d c (F z)<R/(d:ℝ)^n
      have h0:greenPotential d c z<R/(d:ℝ)^(n+1):=hzR.1
      rw [greenPotential_step d hd,pow_succ] at * <;> try assumption
      have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
      have he:(d:ℝ)*(R/((d:ℝ)^n*(d:ℝ)))=R/(d:ℝ)^n:=by field_simp
      exact (mul_lt_mul_of_pos_left h0 hD).trans_eq he
    · intro hCut
      have hPre:z∈(criticalIter d c)^[1] ⁻¹' completeRaySet hd c (starRemoved hd c b n):=by simpa only [mem_preimage,iterate_one] using hCut
      rw [completeRaySet_preimage_exact hd hc.1 (A:=starRemoved hd c b n) (fun _ hu=>hu.1.1) 1] at hPre
      obtain ⟨u,hu,he⟩:=hPre
      have hPow:u^d∈starRemoved hd c b n:=by simpa only [pow_one] using hu.2
      have hu' :u∈starRemoved hd c b (n+1):=by
        refine ⟨⟨hu.1,?_⟩,fun h=>hPow.2 (hForward h)⟩
        have h:=hPow.1.2
        simpa only [pow_succ,pow_mul,Nat.mul_comm] using h
      exact hzR.2 ⟨u,hu',he⟩
  have hCont:Continuous F:=by
    simpa only [F,iterate_one] using (show Differentiable ℂ ((criticalIter d c)^[1]) from iterate_holo d c 1).continuous
  have hC:IsPreconnected (F '' fixedStar hd c b R (n+1)):=
    isPreconnected_connectedComponentIn.image _ hCont.continuousOn
  have hbI:b∈F '' fixedStar hd c b R (n+1):=⟨b,hB,hFix⟩
  exact fun z hz=>hC.subset_connectedComponentIn hbI hSub (mem_image_of_mem _ hz)

/-- A physical full puzzle piece incident to the fixed mark belongs
to the fixed star; closure-touch is sufficient. -/
theorem fixedStar_contains_incident_piece {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ){x:ℂ}
    (hTouch:b∈closure (connectedComponentIn
      (puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n)) x)):
    connectedComponentIn (puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n)) x
      ⊆fixedStar hd c b R n:=by
  let P:=connectedComponentIn (puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n)) x
  obtain ⟨hbV,hVopen,_,_,_⟩:=fixedStar_props hd hc hb hR n
  obtain ⟨z,hzV,hzP⟩:=mem_closure_iff.1 hTouch _ hVopen hbV
  have hSub:P⊆starRegion hd c b R n:=by
    intro w hw
    have h:=connectedComponentIn_subset _ _ hw
    exact ⟨h.1,fun ⟨u,hu,he⟩=>h.2 ⟨u,hu.1,he⟩⟩
  rw [fixedStar,connectedComponentIn_eq hzV]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzP hSub

/-- The actual forward iterate drops exactly that many fixed-star depths. -/
theorem fixedStar_iterate_map {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n k:ℕ):
    MapsTo ((criticalIter d c)^[k]) (fixedStar hd c b R (n+k)) (fixedStar hd c b R n):=by
  induction k with
  | zero=>simp only [iterate_zero,Nat.add_zero];exact mapsTo_id _
  | succ k ih=>
    simpa only [iterate_succ,Nat.add_succ] using ih.comp (fixedStar_map hd hc hb hR (n+k))

/-- The already-checked genuine noncentral departure gives a fixed
star excluded by the critical value. No blanket nonrenormalizability
premise is needed: the actual departure component's closure avoids
all retained fixed rays, hence is relatively clopen in any star it
meets, which is impossible at the fixed mark. -/
theorem actual_noncentral_critical_value_exits_fixedStar {d r:ℕ}(hd:2≤d)(hr:0 < r){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0 < R)(hHit:NoncentralHit hd c b R r):c∉fixedStar hd c b R r:=by
  let Θ:=actualLandedPhases d hd c b
  let B1:=puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ)^1)
  let Z:=connectedComponentIn B1 (criticalOrbit d c r)
  let V:=fixedStar hd c b R 1
  obtain ⟨q,hq,A,B,hG,hB1,hAP,hAM,hcS⟩:=actual_repelling_dividing_fixed_characteristic hd hc.1 hb.periodic.2 (hc.2.1 b 1 hb.periodic) hDiv
  obtain ⟨C,D,hCrit,hD1,h0,hCP,hDP,_⟩:=actual_characteristic_to_critical_bijective hd hq hc.1 hb.periodic.2
    (hc.2.1 b 1 hb.periodic) hG hB1 hcS hAP hAM
  have hIn:criticalOrbit d c r∈centralPiece hd c b R 0:=hHit.1
  have hTheta0:pulledPhases d 0 Θ=Θ:=by
    ext u;simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one];exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
  have hU0:centralPiece hd c b R 0=connectedComponentIn (puzzleRegion hd c Θ R) 0:=by
    unfold centralPiece;rw [show pulledPhases d 0 (actualLandedPhases d hd c b)=Θ from hTheta0,pow_zero,div_one]
  have hU0Gap:=actual_central_depth_zero_eq_critical_gap hd hc.1 hR hCrit hD1 h0
  have hInside:criticalOrbit d c r∈gapSector hd c b C D:=((hU0.trans hU0Gap) ▸ hIn :
    criticalOrbit d c r∈sectorBelow hd c C D R b).1
  have hExit:criticalOrbit d c r∉connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ))) 0:=by
    simpa only [centralPiece,pow_one,Θ] using hHit.2
  have hAvoid:Disjoint (closure Z) (completeRaySet hd c Θ):=by
    simpa only [Z,B1,pow_one,Θ] using actual_noncentral_target_closure_avoids_old_star hd hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP r hInside hExit
  have hF:(pulledPhases d 1 Θ).Finite:=pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)
  have hL:∀u∈pulledPhases d 1 Θ,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen B1:=(actual_puzzle_region_open_bounded hd hc.1 hF (fun _ hu=>hu.1) hL (R/(d:ℝ)^1)).1
  have hZo:IsOpen Z:=hBo.connectedComponentIn
  have hzZ:criticalOrbit d c r∈Z:=mem_connectedComponentIn (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR r 1)
  have hzV:criticalOrbit d c r∉V:=by
    intro hStar
    have hAll:V⊆Z:=by
      apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hZo ⟨criticalOrbit d c r,hStar,hzZ⟩
      rintro w ⟨hwCl,hwV⟩
      have hwR:w∈starRegion hd c b R 1:=connectedComponentIn_subset _ _ hwV
      have hwB:w∈B1:=by
        refine ⟨hwR.1,?_⟩
        rintro ⟨u,hu,hRay⟩
        by_cases h:u∈Θ
        · exact disjoint_left.1 hAvoid hwCl ⟨u,h,hRay⟩
        · exact hwR.2 ⟨u,⟨hu,h⟩,hRay⟩
      obtain ⟨y,hyw,hyz⟩:=mem_closure_iff.1 hwCl _ hBo.connectedComponentIn (mem_connectedComponentIn hwB)
      rw [show Z=connectedComponentIn B1 y from connectedComponentIn_eq hyz,←connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hwB
    have hbZ:b∈Z:=hAll (fixedStar_props hd hc hb hR 1).1
    have hbB:b∈B1:=connectedComponentIn_subset _ _ hbZ
    obtain ⟨u,hu,_,_,_⟩:=hDiv
    have hFu:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2 hu
    have hPu:u∈pulledPhases d 1 Θ:=⟨hu.1,by simpa only [pow_one] using hFu⟩
    exact hbB.2 ⟨u,hPu,Or.inr hu.2⟩
  intro hC
  have he:1+(r-1)=r:=by omega
  have hMap:=fixedStar_iterate_map hd hc hb hR 1 (r-1)
  have heC:((criticalIter d c)^[r-1]) c=criticalOrbit d c r:=by
    calc
      _=((criticalIter d c)^[r-1]) ((criticalIter d c)^[1] 0):=by rw [iterate_one,PolynomialCovering.criticalIter_zero (by omega:0<d)]
      _=criticalOrbit d c r:=by rw [←iterate_add_apply,show r-1+1=r by omega];rfl
  exact hzV (heC ▸ hMap (he.symm ▸ hC))

end GeneralMultibrot.ActualRepellingFixedStar
