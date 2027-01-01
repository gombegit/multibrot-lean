/- Genuine primitive finite-prefix residue exclusion. The exact first
return time and all trapped return iterates are the only additional
inputs; no tuning or general parameter straightening injectivity. -/
module
public import GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
public import GeneralMultibrot.ActualPrimitivePrincipalCensus
public import GeneralMultibrot.ActualNiceFirstReturnBranches
public import GeneralMultibrot.ActualNonreturnValueBranches
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualNiceFirstReturnBranches GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualHybridMarkedPreimagePhases
namespace GeneralMultibrot.ActualPrimitivePrefixResidue
set_option maxHeartbeats 2300000

/-- Nonmultiple iterates of the trapped first-return branch stay outside
its actual older central puzzle V. This uses the true nice-boundary
first-return theorem, not merely pairwise disjoint child filled sets. -/
theorem actual_trapped_primitive_residues_excluded {d r D:ℕ}(hd:2≤d)(hr:0<r)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (D+1)))
      (completeRaySet hd c (pulledPhases d D (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (D+1))
    (hMin:∀ i : ℕ, 0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (D+1))
    (hTrap:∀j:ℕ,criticalOrbit d c (r*j)∈centralPiece hd c b R (D+1+r)):
    ∀j:ℕ,¬r∣j → criticalOrbit d c j∉centralPiece hd c b R (D+1):=by
  obtain ⟨L,hV,hU,hComp,_,hVb,_,_,_⟩:=actual_primitive_central_first_return_branch hd hr hc hb hR hShield hRet hMin
  have hNice:∀i:ℕ,Disjoint ((criticalIter d c)^[i] '' frontier L.V) L.V:=by
    rw [hV]
    exact actual_fixed_central_piece_nice hd hc hb hR
  have h0V:0∈L.V:=by rw [hV];simpa only [centralPiece,orbitPiece,criticalOrbit_zero] using orbitPiece_mem hd hc hb hR (D+1) 0
  have hAvoid:= (actual_nice_first_return_component hd hr c L.Vopen hVb hNice h0V
    (hV.symm ▸ hRet) (fun i hi hir=>hV.symm ▸ hMin i hi hir)).2
  intro j hj hJ
  let i:=j%r
  let k:=j/r
  have hi : 0 < i :=Nat.pos_of_ne_zero (fun he=>hj (Nat.dvd_of_mod_eq_zero he))
  have hir : i < r :=Nat.mod_lt _ hr
  have hEq:j=i+r*k:=(Nat.mod_add_div j r).symm
  have hK:criticalOrbit d c (r*k)∈L.U:=hU.symm ▸ hTrap k
  have hImg:criticalOrbit d c j∈((criticalIter d c)^[i]) '' L.U:=by
    refine ⟨criticalOrbit d c (r*k),hK,?_⟩
    rw [criticalOrbit,criticalOrbit,←iterate_add_apply,←hEq]
  have hOutside:criticalOrbit d c j∉closure L.V:=hAvoid i hi hir (hComp ▸ hImg)
  exact hOutside (subset_closure (hV.symm ▸ hJ))

/-- The primitive selected first return in the retained SAME relative
chart gives a finite physical phase set excluding every nonmultiple
old-period critical iterate, modulo the new relative period. -/
theorem actual_shared_primitive_residue_physical_cut {d n r:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n}{C:SharedRelativeCharts S}{R R':ℝ}
    (T:PrincipalState C R R')(hr:0<r)(hMin:SharedMinimalReturn T r)(hTrap:SharedTrapped T r):
    ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d (n*(T.1+1)) (actualLandedPhases d hd a C.x)∧
      ∀j:ℕ,¬r∣j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
  have hEx:=actual_trapped_primitive_residues_excluded hd hr C.Ca.ha C.hxMod T.2.hR
    T.2.avoidA hMin.1 (fun i hi hir=>(hMin.2.2 i hi hir).1) hTrap.1
  obtain ⟨X,hX,hEq,hIt⟩:=actual_shared_relative_physical_itinerary hd ha hb hCut C (T.1+1)
    (show 0<R/(d:ℝ)^(T.1+1) by have:=T.2.hR;positivity)
  refine ⟨X,hX,?_,?_⟩
  · intro u hu
    rw [hEq] at hu
    obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
    exact ⟨hunit,hpow.symm ▸ hv⟩
  · intro j hj h
    have hm:= (hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
    exact hEx j hj (by simpa only [centralPiece,criticalOrbit_zero] using hm)

end GeneralMultibrot.ActualPrimitivePrefixResidue
