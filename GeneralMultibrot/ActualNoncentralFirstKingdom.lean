/-
Concrete first noncentral kingdom data, selected intrinsically from
the actual critical puzzle itinerary (without numeric rotation
labels). Both normalized paired models have the same first
noncentral time and genuine compactly nested first kingdoms, or
neither has such a departure. No a priori modulus conclusion.
-/
module
public import GeneralMultibrot.ActualFirstKingdomStrictNesting
public import GeneralMultibrot.ActualUniqueDividingFixedPoint
public import GeneralMultibrot.ActualCharacteristicValueRecurrence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualFirstHitCriticalBranch
open GeneralMultibrot.ActualPrimitiveFirstKingdomCompact GeneralMultibrot.ActualFirstKingdomStrictNesting
open GeneralMultibrot.ActualUniqueDividingFixedPoint GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualRelativeModelItinerary GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualNoncentralFirstKingdom
set_option maxHeartbeats 3500000

def centralPiece {d:ℕ} (hd:2≤d) (c b:ℂ) (R:ℝ) (m:ℕ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (pulledPhases d m (actualLandedPhases d hd c b)) (R/(d:ℝ)^m)) 0

def NoncentralHit {d:ℕ} (hd:2≤d) (c b:ℂ) (R:ℝ) (r:ℕ):Prop:=
  criticalOrbit d c r∈centralPiece hd c b R 0∧criticalOrbit d c r∉centralPiece hd c b R 1

def departurePiece {d:ℕ} (hd:2≤d) (c b:ℂ) (R:ℝ) (r:ℕ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) (criticalOrbit d c r)

/-- Genuine first noncentral kingdom: its actual polynomial branch
to the actual departure component is degree d and proper, source
nice and bounded, closure strictly inside central depth one. -/
def NoncentralKingdomData {d:ℕ} (hd:2≤d) (c b:ℂ) (R:ℝ) (r:ℕ):Prop:=
  let U:=firstKingdom hd c b R r
  let V:=departurePiece hd c b R r
  IsOpen U∧IsPreconnected U∧Bornology.IsBounded U∧(0:ℂ)∈U∧
  closure U⊆centralPiece hd c b R 1∧
  Disjoint (closure U) (completeRaySet hd c (pulledPhases d r (actualLandedPhases d hd c b)))∧
  ((criticalIter d c)^[r] '' U=V)∧
  (∀z∈U,cycleMultiplier d c z r=0↔z=0)∧
  (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
  (∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[r] z=w}=d)∧
  (∀j:ℕ,Disjoint ((criticalIter d c)^[j] '' frontier U) U)

/-- Minimal actual noncentral hit is enough for the true geometric
kingdom branch and strict nesting. No relative-angle tuning. -/
theorem actual_minimal_noncentral_kingdom {d r:ℕ} (hd:2≤d) (hr:0<r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0<R)
    (hHit:NoncentralHit hd c b R r) (hFirst:∀j<r,¬NoncentralHit hd c b R j):
    NoncentralKingdomData hd c b R r:=by
  let Θ:=actualLandedPhases d hd c b
  let B0:=puzzleRegion hd c Θ R
  let B1:=puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ))
  let U0:=centralPiece hd c b R 0
  let U1:=centralPiece hd c b R 1
  let V:=departurePiece hd c b R r
  have hΘ0:pulledPhases d 0 Θ=Θ:=by
    ext u
    simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
  have hU0:U0=connectedComponentIn B0 0:=by
    change connectedComponentIn (puzzleRegion hd c (pulledPhases d 0 Θ) (R/(d:ℝ)^0)) 0=connectedComponentIn B0 0
    rw [hΘ0,pow_zero,div_one]
  have hU1:U1=connectedComponentIn B1 0:=by
    change connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ)^1)) 0=connectedComponentIn B1 0
    rw [pow_one]
  have hFwd:MapsTo (fun u:ℂ=>u^d) Θ Θ:=by
    intro u hu
    have he:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at he
    exact ⟨by simp [norm_pow,hu.1],he⟩
  have hNest:B1⊆B0:=by simpa [B0,B1,hΘ0] using actual_depth_puzzle_region_nested hd c hFwd hR 0
  have hIn:criticalOrbit d c r∈U0:=hHit.1
  have hOut:criticalOrbit d c r∉U1:=hHit.2
  have hrB1:criticalOrbit d c r∈B1:=by
    simpa [B1] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR r 1
  have hrV:criticalOrbit d c r∈V:=mem_connectedComponentIn hrB1
  have hV0:V⊆U0:=by
    rw [hU0,connectedComponentIn_eq (hU0 ▸ hIn)]
    exact connectedComponentIn_mono _ hNest
  have hTargetFirst:∀j<r,criticalOrbit d c j∉V:=by
    intro j hj h
    have hJout:criticalOrbit d c j∉U1:=by
      intro hj0
      have he:connectedComponentIn B1 (criticalOrbit d c j)=U1:=(connectedComponentIn_eq (hU1 ▸ hj0)).symm.trans hU1.symm
      have he':V=connectedComponentIn B1 (criticalOrbit d c j):=connectedComponentIn_eq h
      exact hOut (he ▸ (he' ▸ hrV))
    exact hFirst j hj ⟨hV0 h,hJout⟩
  obtain ⟨q,hq,A,B,hG,hB1,hAP,hAM,hcS⟩:=actual_repelling_dividing_fixed_characteristic hd hc.1 hb.periodic.2 (hc.2.1 b 1 hb.periodic) hDiv
  obtain ⟨C,D,hCrit,hD1,h0,hCP,hDP,hBij⟩:=actual_characteristic_to_critical_bijective hd hq hc.1 hb.periodic.2
    (hc.2.1 b 1 hb.periodic) hG hB1 hcS hAP hAM
  have hU0Gap:=actual_central_depth_zero_eq_critical_gap hd hc.1 hR hCrit hD1 h0
  have hInside:criticalOrbit d c r∈gapSector hd c b C D:=((hU0.trans hU0Gap) ▸ hIn :
    criticalOrbit d c r∈sectorBelow hd c C D R b).1
  have hCompact:closure (firstKingdom hd c b R r)⊆U1:=
    hU1.symm ▸ actual_noncentral_first_kingdom_closure_inside hd hr hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP
      hInside (fun h=>hOut (hU1.symm ▸ h))
  obtain ⟨hUo,hUc,hUb,h0U,hImage,hSkip,hProper,hCritPt,hDegree,hNice⟩:=
    actual_first_kingdom_degree_d hd hr hc hb hR hTargetFirst
  have hAvoid:=actual_first_kingdom_closure_avoids_immediate_parent_cut hd hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP
    hInside (fun h=>hOut (hU1.symm ▸ h))
  exact ⟨hUo,hUc,hUb,h0U,hCompact,hAvoid,hImage,hCritPt,hProper,hDegree,hNice⟩

/-- Both normalized models have a first genuine noncentral kingdom
at the same r, or neither has a noncentral departure. Selection
depends only on the checked common actual relative tableau. -/
theorem actual_pair_models_first_noncentral_kingdom {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (S:StrongPairedReturn d hd a b n):
    ∃Ca:ModelChart S.base.left,∃Cb:ModelChart S.base.right,
      ∃x∈littleFill S.base.left.L,∃y∈littleFill S.base.right.L,
      (∀r:ℕ,NoncentralHit hd Ca.a (Ca.J x) 1 r↔NoncentralHit hd Cb.a (Cb.J y) 1 r)∧
      ((∀r:ℕ,¬NoncentralHit hd Ca.a (Ca.J x) 1 r)∨
        ∃r:ℕ,0<r∧NoncentralHit hd Ca.a (Ca.J x) 1 r∧NoncentralHit hd Cb.a (Cb.J y) 1 r∧
          (∀j<r,¬NoncentralHit hd Ca.a (Ca.J x) 1 j∧¬NoncentralHit hd Cb.a (Cb.J y) 1 j)∧
          NoncentralKingdomData hd Ca.a (Ca.J x) 1 r∧NoncentralKingdomData hd Cb.a (Cb.J y) 1 r):=by
  classical
  obtain ⟨Ca,Cb,x,hx,y,hy,q,hq,hxp,hyp,hxP,hyP,hDivA,hDivB,hIt⟩:=
    actual_pair_straightened_models_common_relative_itinerary hd ha hb hCut S
  have hTable(m r:ℕ):criticalOrbit d Ca.a r∈centralPiece hd Ca.a (Ca.J x) 1 m↔
    criticalOrbit d Cb.a r∈centralPiece hd Cb.a (Cb.J y) 1 m:=by
    have hR:0<(1:ℝ)/(d:ℝ)^m:=by positivity
    have e:=(actual_normalized_critical_puzzle_height hd Ca.ha hxP m 0 r hR one_pos).trans
      ((hIt m 0 r).trans (actual_normalized_critical_puzzle_height hd Cb.ha hyP m 0 r one_pos hR))
    simpa only [centralPiece,criticalOrbit_zero] using e
  have hCommon(r:ℕ):NoncentralHit hd Ca.a (Ca.J x) 1 r↔NoncentralHit hd Cb.a (Cb.J y) 1 r:=by
    simp only [NoncentralHit,hTable 0 r,hTable 1 r]
  refine ⟨Ca,Cb,x,hx,y,hy,hCommon,?_⟩
  by_cases h:∃r:ℕ,NoncentralHit hd Ca.a (Ca.J x) 1 r
  · let r:=Nat.find h
    have hrA:NoncentralHit hd Ca.a (Ca.J x) 1 r:=Nat.find_spec h
    have hrB:NoncentralHit hd Cb.a (Cb.J y) 1 r:=(hCommon r).1 hrA
    have hr:0<r:=by
      by_contra! h0
      have he:r=0:=by omega
      rw [he] at hrA
      apply hrA.2
      rw [criticalOrbit_zero]
      exact mem_connectedComponentIn (by
        simpa only [centralPiece,criticalOrbit_zero] using actual_criticalOrbit_avoids_fixed_depth_cut hd Ca.ha hxP.periodic.2 one_pos 0 1)
    have hEarlier(j:ℕ)(hj:j<r):¬NoncentralHit hd Ca.a (Ca.J x) 1 j:=fun he=>
      (not_le_of_gt hj) (Nat.find_min' h he)
    have hEarlierB(j:ℕ)(hj:j<r):¬NoncentralHit hd Cb.a (Cb.J y) 1 j:=fun he=>hEarlier j hj ((hCommon j).2 he)
    exact Or.inr ⟨r,hr,hrA,hrB,fun j hj=>⟨hEarlier j hj,hEarlierB j hj⟩,
      actual_minimal_noncentral_kingdom hd hr Ca.ha hxP hDivA one_pos hrA hEarlier,
      actual_minimal_noncentral_kingdom hd hr Cb.ha hyP hDivB one_pos hrB hEarlierB⟩
  · exact Or.inl (not_exists.mp h)

end GeneralMultibrot.ActualNoncentralFirstKingdom
