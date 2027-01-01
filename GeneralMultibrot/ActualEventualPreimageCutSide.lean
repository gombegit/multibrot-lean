/-
Protected eventual marked endpoints cannot co-land with any
preperiodic cut vertex whose eventual exact cycle has a different
period. Their complete marked-open-side incidence relative to any
such actual co-landing pair therefore transfers. This applies to
the depth-m cut vertices of an actual old little return, not just its
periodic initial divider.
-/
module
public import GeneralMultibrot.ActualEventualMarkedSurvivorTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
namespace GeneralMultibrot.ActualEventualPreimageCutSide
set_option maxHeartbeats 3000000

theorem exact_eventual_period_later {d m n p:ℕ} {c z:ℂ}
    (h:ExactPeriodicPoint d c (orbitPoint d c z m) p) (hmn:m≤n):
    ExactPeriodicPoint d c (orbitPoint d c z n) p:=by
  have e:=exact_periodic_shift h (n-m)
  rw [←orbitPoint_add,Nat.sub_add_cancel hmn] at e
  exact e

/-- A collision of any actual orbit indices would force their later
exact eventual cycle periods to agree. -/
theorem actual_distinct_eventual_cycles_disjoint {d m n p q:ℕ} {c z w:ℂ}
    (hz:ExactPeriodicPoint d c (orbitPoint d c z m) p)
    (hw:ExactPeriodicPoint d c (orbitPoint d c w n) q) (hne:p≠q):
    ∀i j:ℕ,orbitPoint d c z i≠orbitPoint d c w j:=by
  intro i j h
  let k:=m+n
  have hZ:=exact_eventual_period_later hz (show m≤k+i from by dsimp [k];omega)
  have hW:=exact_eventual_period_later hw (show n≤k+j from by dsimp [k];omega)
  have he:orbitPoint d c z (k+i)=orbitPoint d c w (k+j):=by
    calc
      orbitPoint d c z (k+i)=orbitPoint d c (orbitPoint d c z i) k:=orbitPoint_add d c z k i
      _=orbitPoint d c (orbitPoint d c w j) k:=congrArg (fun t=>orbitPoint d c t k) h
      _=orbitPoint d c w (k+j):=(orbitPoint_add d c w k j).symm
  rw [he] at hZ
  exact hne (hZ.2.symm.trans hW.2)

/-- Actual same physical open side for an eventual marked point and
all its iterates, relative to an earlier genuine preperiodic vertex
of different exact eventual period. The three phase horizons are
combined by taking a common preperiod and a common multiple. -/
theorem actual_protected_eventual_mark_preimage_side {d m r h s i p j q:ℕ} (hd:2≤d)
    (hr:0<r) (hs:0<s)
    {a b z w x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d m r)
    (hz:ExactPeriodicPoint d a (orbitPoint d a z i) p)
    (hx:ExactPeriodicPoint d a (orbitPoint d a x j) q) (hne:p≠q)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d h s) (hB:phaseAngle B∈eventualPhaseSet d h s)
    (k:ℕ):
    orbitPoint d a z k∈gapSector hd a x A B↔orbitPoint d b w k∈gapSector hd b y A B:=by
  let N:=r*s
  let M:=max m h
  let v:=u^(d^k)
  have hN:0<N:=Nat.mul_pos hr hs
  have huE:u∈eventualPhaseSet d M N:=by
    have e:=eventualPhaseSet_period_mul hu s
    exact eventualPhaseSet_of_early_periodicity (le_max_left _ _) e.1 e.2
  have hv:v∈eventualPhaseSet d M N:=eventualPhaseSet_pow_forward huE k
  have hLift(t:ℂ)(ht:t∈eventualPhaseSet d h s):t∈eventualPhaseSet d M N:=by
    have e:t∈eventualPhaseSet d h N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul ht r
    exact eventualPhaseSet_of_early_periodicity (le_max_right _ _) e.1 e.2
  have hvA:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza
  have hvB:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb
  have hAvoid:orbitPoint d a z k≠x:=by
    simpa [orbitPoint] using actual_distinct_eventual_cycles_disjoint hz hx hne k 0
  have hNA:¬ActualColand d hd a (phaseAngle A) v:=by
    rintro ⟨w',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hAa))
  have hNB:¬ActualColand d hd a (phaseAngle B) v:=by
    rintro ⟨w',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hBa))
  have he:=actual_shared_ray_pair_marked_endpoint_side hd hN ha hb hCut hAB hB1 hAa hBa hAb hBb
    (hLift _ hA) (hLift _ hB) hv hNA hNB
  rwa [landingPoint_eq hvA,landingPoint_eq hvB] at he

end GeneralMultibrot.ActualEventualPreimageCutSide
