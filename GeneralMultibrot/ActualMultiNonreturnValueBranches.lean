/- All positive critical-value pieces, above the actual absolute
nonreturn depth, have true degree-one pullback branches. -/
module
public import GeneralMultibrot.ActualMultiStarEscape
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualMultiNonreturnValueBranches
set_option maxHeartbeats 1800000

def multiOrbitPiece {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n j:ℕ):Set ℂ:=
  multiPiece hd c Q R n (criticalOrbit d c j)

theorem multiOrbitPiece_mem {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0 < R)(n j:ℕ):criticalOrbit d c j∈multiOrbitPiece hd c Q R n j:=
  mem_connectedComponentIn (multi_critical_orbit_mem_region hd hQ hc hR n j)

theorem multiOrbitPiece_open {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    (R:ℝ)(n j:ℕ):IsOpen (multiOrbitPiece hd c Q R n j):=
  (multiRegion_open_bounded hd hQ hc.1 R n).1.connectedComponentIn

theorem multiOrbitPiece_bounded {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    (R:ℝ)(n j:ℕ):Bornology.IsBounded (multiOrbitPiece hd c Q R n j):=
  (multiRegion_open_bounded hd hQ hc.1 R n).2.subset (connectedComponentIn_subset _ _)

theorem nonreturn_multiOrbitPiece_excludes_zero {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R)(hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)
    {n j:ℕ}(hn:N≤n)(hj:0<j):0∉multiOrbitPiece hd c Q R n j:=by
  intro hz
  have hEq:multiOrbitPiece hd c Q R n j=multiPiece hd c Q R n 0:=connectedComponentIn_eq hz
  have hIn:criticalOrbit d c j∈multiPiece hd c Q R n 0:=hEq ▸ multiOrbitPiece_mem hd hQ hc hR n j
  exact hNo j hj (multiPiece_antitone hd hQ hc hR hn hIn)

theorem actual_multi_nonreturn_value_branch_bijective {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R)(hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)(k:ℕ):
    ∀j:ℕ,0 < j → BijOn ((criticalIter d c)^[k]) (multiOrbitPiece hd c Q R (N+k) j)
      (multiOrbitPiece hd c Q R N (j+k)):=by
  induction k with
  | zero=>intro j hj;simpa only [iterate_zero,Nat.add_zero] using bijOn_id (multiOrbitPiece hd c Q R N j)
  | succ k ih=>
    intro j hj
    have hNo0:=nonreturn_multiOrbitPiece_excludes_zero hd hQ hc hR hNo (show N≤N+k+1 by omega) hj
    have hStep:BijOn (criticalIter d c) (multiOrbitPiece hd c Q R (N+k+1) j) (multiOrbitPiece hd c Q R (N+k) (j+1)):=
      (multiOrbit_step hd hQ hc hR (N+k) j).2.1 hNo0
    have hNext:=ih (j+1) (by omega)
    have hComp:=hNext.comp hStep
    simpa only [iterate_succ,show N+k.succ=N+k+1 by omega,show j+k.succ=j+1+k by omega] using hComp

end GeneralMultibrot.ActualMultiNonreturnValueBranches
