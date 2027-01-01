/- Exact actual ordinary access partition of the chosen relative
fine palette, including all integer translates and literal
finiteness of nontrivial contact gaps of every cusp-free path.
Local mark bound is d^t times the actual next relative period,
not the absolute period or full degree of the large return.
Reconstructed proof source, kernel recheck pending. -/
module
public import GeneralMultibrot.ActualALRelativeFineMarks
public import GeneralMultibrot.ActualDLReducedLocalDegree
public import GeneralMultibrot.CanonicalActualSewnRayFamilyGaps

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualSewnRayFamilyGaps GeneralMultibrot.CanonicalActualSewnFullSystemGaps
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualFineLocalRayCount
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualSelectedDiskCapture
noncomputable section
open GeneralMultibrot.ActualMarkedPreimageIsolation (iterate_preimage_bounded)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(t:ℕ)
    (U:RelativeFineTimeData A M t)

/-- Actual literal fine contact partition in the canonical sewn
system. The same marks are used for every representative. -/
structure ArbitraryTimeFineMarkAtlas where
  num:Fin U.P.m→ℕ
  r:Fin U.P.m→ℕ→ℝ
  pos:∀l,0<num l
  bound:∀l,num l≤d^t*T'.relative (i+1)
  lt:∀l k,k<num l → r l k<r l (k+1)
  per:∀l,r l (num l)=r l 0+1
  exactMarks:∀l x,x∈actualSewnRealRayMarks hd c (relativePhysicalFineMarks A M R U.P l)
    (A.time.A t).H (U.S.refl l)↔∃k:Fin (num l),∃m:ℤ,x=r l k+m
  finiteGaps:
    let B:=A.time.A t
    let K:=U.P.D
    let Mk:=relativePhysicalFineMarks A M R U.P
    ∀γ:C(I,ℂ),(∀t,γ t∈B.D)→(∀t,γ t∉B.H '' (⋃l,Mk l))→
      {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃l,B.H '' K l))∧
        ¬∃ l:Fin U.P.m,∃ β:ProperIdealPath (U.S.h (some l)) 0 0 univ univ,
          γ st.1∈B.H '' K l∧γ st.2∈B.H '' K l∧
          (∀t∈Ioo (0:I) 1,U.S.P (some l) (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
          ∃k:Fin (num l),∃n:ℤ,(β.path 0).re∈Ioo (r l k+n) (r l (k+1)+n)∧
            (β.path 1).re∈Ioo (r l k+n) (r l (k+1)+n)}.Finite

theorem actual_AL_arbitrary_time_fine_mark_atlas (hc:c∈RepellingInfinite d)(hVb:IsBounded V):
    Nonempty (ArbitraryTimeFineMarkAtlas A M R t U):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let B:=A.time.A t
  let K:=U.P.D
  let Mk:=relativePhysicalFineMarks A M R U.P
  let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
  let X:=B.D\B.H '' (⋃l,K l)
  have hGeom(l:Fin U.P.m):=actual_AL_relative_fine_mark_data A M R U.P hc l
  have hYb:IsBounded (G.Y V t):=(iterate_preimage_bounded hd c _ hVb).subset (preimage_mono sdiff_subset)
  have hAvoid:G.Y V t⊆(G.K t)ᶜ:=by
    intro z hz hzK
    have he:=connectedComponentIn_subset _ _ hzK
    exact hz.2 (mem_iUnion.mpr ⟨_,he⟩)
  have hX:X=physicalDomain B.D (fun l=>B.H '' K l):=by dsimp only [X];rw [image_iUnion];rfl
  have hSys:Sys X (physicalF B.D (fun l=>B.H '' K l)) U.S.P U.S.h:=by rw [hX];exact U.S.S
  have hU(l:Fin U.P.m):UniversalEnd X (𝓝ˢ (B.H '' K l)) (U.S.θ l) (U.S.P (some l)) (U.S.h (some l)):=by
    rw [hX];exact U.S.Uend l
  have hMeet:∀{l k:Fin U.P.m},l≠k→K l∩K k⊆⋃j,Mk j:=by
    intro l k he z hz
    exact (disjoint_left.1 (U.P.disjoint he) hz.1 hz.2).elim
  obtain ⟨num,r,hMarks,hGap⟩:=actual_sewn_ray_family_finite_gaps hd hc.1 B hYb hAvoid (G.K_geometry t).1
    K Mk some U.P.sub U.P.compact U.P.conn U.P.full U.P.nontrivial
    (fun l=>(hGeom l).1) (fun l=>(hGeom l).2.1) hMeet hSys U.S.ext hU U.S.refl
    (fun l=>(hGeom l).2.2.2.2.1) (fun l=>(hGeom l).2.2.2.2.2.1) (fun l=>(hGeom l).2.2.2.2.2.2.2.2)
  have hBound(l:Fin U.P.m):(actualRayLandingPairs hd c (Mk l)).ncard≤d^t*T'.relative (i+1):=by
    let k:=U.P.index l
    let y:=R.anchor k
    have hy:ExactPeriodicPoint d c y (n*towerPeriod 1 T'.relative (i+1)):=by
      dsimp only [y];rw [R.b_eq];exact exact_periodic_shift R.yExact _
    have hReg:y∉criticalValueSet d c (n*t):=not_mem_criticalValueSet_iff.2 (fun u _ _=>
      (critical_orbit_cannot_meet_preperiodic hc (m:=0) hy.1
        (by simpa [orbitPoint] using hy.periodic.2) u).symm)
    let g:=criticalIter d A.support.a
    let z:ℂ:=g^[k.val] M.New.y
    have hModelPer:ExactPeriodicPoint d A.support.a z M.New.oldPeriod:=exact_periodic_shift M.New.per _
    have hRegM:z∉criticalValueSet d A.support.a t:=not_mem_criticalValueSet_iff.2 (fun u _ _=>
      (critical_orbit_cannot_meet_preperiodic A.support.ha (m:=0) hModelPer.1
        (by simpa [orbitPoint] using hModelPer.periodic.2) u).symm)
    let V₀:Set ℂ:={v:ℂ|g^[t] v=z}
    have hV:V₀.Finite:=actual_iterate_fiber_finite hd A.support.a z t
    have hInc:A.support.J '' Mk l⊆V₀:=by
      rw [(hGeom l).2.2.2.2.2.2.1]
      exact fun w hw=>hw.2
    have hFib:(Mk l).ncard≤d^t:=by
      calc
        _=(A.support.J '' Mk l).ncard:=(A.support.J.injective.injOn.ncard_image).symm
        _≤V₀.ncard:=ncard_le_ncard hInc hV
        _=d^t:=by change Nat.card {v:ℂ//g^[t] v=z}=d^t;exact iterate_fiber_natCard (by omega) A.support.a t z hRegM
    have hRay:=actual_regular_inverse_ray_pairs_card (t:=n*t) hd hc hy (M:=Mk l) (fun z hz=>hz.2)
    rw [hRay,R.portrait]
    exact Nat.mul_le_mul_right _ hFib
  exact ⟨⟨num,r,fun l=>(hMarks l).1,fun l=>(hMarks l).2.1.trans (hBound l),
    fun l=>(hMarks l).2.2.1,fun l=>(hMarks l).2.2.2.1,fun l=>(hMarks l).2.2.2.2,hGap⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
