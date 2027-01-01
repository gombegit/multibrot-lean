/- The two ACTUAL raw band censuses have a common real shift,
not one independent integer choice at each band endpoint.
Equality of the distinct model circular left phases is promoted
using their exact increasing rank order in the literal sector;
the actual same-band power equations fix the right-end shift.
All d bands, including intermediate preperiodic vertices, remain. -/
module
public import GeneralMultibrot.ActualB13RawRankCensus
public import GeneralMultibrot.ActualB13RankPhaseOrderAlignment
public import GeneralMultibrot.ActualB13ActualRankLandingOrder
@[expose] public section
noncomputable section
open Set Function Complex Filter Topology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_paired_raw_census_integer_alignment {d n:ℕ}(hd:2≤d)
    {a b x y:ℂ}{A B A' B' H H':ℝ}{Q W Q' W':Set ℂ}
    (R:RawRankCensus hd a n x A B H Q W)(R':RawRankCensus hd b n y A' B' H' Q' W')
    (hB:B<A+1)(hB':B'<A'+1)
    (hAB:A<B)(hAB':A'<B')
    (hA:phaseAngle A=phaseAngle A')(hBphase:phaseAngle B=phaseAngle B')
    (hLeft:∀i:Fin d,∃j:Fin d,phaseAngle (R.Uall i)=phaseAngle (R'.Uall j)):
    ∃k:ℤ,A'=A+k∧B'=B+k ∧∀i:Fin d,
      R'.Uall i=R.Uall i+k∧R'.Vall i=R.Vall i+k:=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hA.symm
  have hBshift:B'=B+k:=by
    obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hBphase.symm
    have h1:(-1:ℝ)<(l:ℝ)-(k:ℝ):=by linarith
    have h2:(l:ℝ)-(k:ℝ)<1:=by linarith
    have h1':(-1:ℤ)<l-k:=by exact_mod_cast h1
    have h2':l-k<1:=by exact_mod_cast h2
    have he:l=k:=by omega
    simpa only[he] using hl
  have hUB(i:Fin d):R.Uall i∈Icc A B:=⟨(R.bounds i).1,(R.bounds i).2.1.le.trans (R.bounds i).2.2⟩
  have hVB(i:Fin d):R'.Uall i∈Icc (A+(k:ℤ)) (B+(k:ℤ)):=by
    rw[←hk,←hBshift]
    exact ⟨(R'.bounds i).1,(R'.bounds i).2.1.le.trans (R'.bounds i).2.2⟩
  have hPhase(i:Fin d):∃j:Fin d,phaseAngle (R.Uall i+(k:ℤ))=phaseAngle (R'.Uall j):=by
    rw[phaseAngle_add_int];exact hLeft i
  have hU:=actual_rank_phase_order_alignment (α:=(k:ℝ)) hB R.Uall R'.Uall R.sorted R'.sorted hUB hVB hPhase
  have hD:0<(d:ℝ)^n:=by positivity
  have hV:=actual_aligned_raw_band_right_end hD hk hBshift R.Uall R.Vall R'.Uall R'.Vall R.k R'.k
    R.left R.right R'.left R'.right hU
  exact ⟨k,hk,hBshift,fun i=>⟨(hU i).symm,(hV i).symm⟩⟩

/-- A true target landed ray on ANY member of the selected
actual d-fiber is enough. At that regular rank vertex, the same
true return phase singles out its left ray, before rank order
assigns the exact ordinal. -/
theorem actual_paired_raw_census_from_landed_fiber {d n:ℕ}(hd:2≤d)
    {a b x y:ℂ}(hb:b∈multibrotSet d)
    {A B A' B' H H':ℝ}{Q W Q' W':Set ℂ}
    (R:RawRankCensus hd a n x A B H Q W)(R':RawRankCensus hd b n y A' B' H' Q' W')
    (hB:B<A+1)(hB':B'<A'+1)(hAB:A<B)(hAB':A'<B')
    (hA:phaseAngle A=phaseAngle A')(hBphase:phaseAngle B=phaseAngle B')
    (hReg:∀j:Fin d,cycleMultiplier d b (R'.v j) n≠0)
    (hRight:∀i:Fin d,∃j:Fin d,R.Uall i∈landingAngles d hd b (R'.v j)):
    ∃k:ℤ,A'=A+k∧B'=B+k∧∀i:Fin d,
      R'.Uall i=R.Uall i+k∧R'.Vall i=R.Vall i+k:=by
  have hLeft(i:Fin d):∃j:Fin d,phaseAngle (R.Uall i)=phaseAngle (R'.Uall j):=by
    obtain ⟨j,hj⟩:=hRight i
    have hPow:phaseAngle (R.Uall i)^(d^n)=phaseAngle (R'.Uall j)^(d^n):=by
      rw[actual_rank_real_deck_power (R.left i),actual_rank_real_deck_power (R'.left j),hA]
    exact ⟨j,landing_power_injective hd (globalChart d hd) hb (hReg j) (norm_phaseAngle _) (norm_phaseAngle _)
      hj (R'.vLand j) hPow⟩
  exact actual_paired_raw_census_integer_alignment hd R R' hB hB' hAB hAB' hA hBphase hLeft

/-- No extra regularity premise on any selected preperiodic rank:
the actual nonpreperiodic critical orbit rules out critical
points along every preperiodic finite return prior to y. -/
theorem actual_paired_raw_census_repelling_target {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y:ℂ}(hb:b∈RepellingInfinite d)(hy:(criticalIter d b)^[n] y=y)
    {A B A' B' H H':ℝ}{Q W Q' W':Set ℂ}
    (R:RawRankCensus hd a n x A B H Q W)(R':RawRankCensus hd b n y A' B' H' Q' W')
    (hB:B<A+1)(hB':B'<A'+1)(hAB:A<B)(hAB':A'<B')
    (hA:phaseAngle A=phaseAngle A')(hBphase:phaseAngle B=phaseAngle B')
    (hRight:∀i:Fin d,∃j:Fin d,R.Uall i∈landingAngles d hd b (R'.v j)):
    ∃k:ℤ,A'=A+k∧B'=B+k∧∀i:Fin d,
      R'.Uall i=R.Uall i+k∧R'.Vall i=R.Vall i+k:=by
  have hReg(j:Fin d):cycleMultiplier d b (R'.v j) n≠0:=by
    have hZ:(criticalIter d b)^[n] (R'.v j)=y:=(R'.vFiber ▸ mem_range_self j).2
    have hper:orbitPoint d b (orbitPoint d b (R'.v j) n) n=orbitPoint d b (R'.v j) n:=by
      change (criticalIter d b)^[n] ((criticalIter d b)^[n] (R'.v j))=(criticalIter d b)^[n] (R'.v j)
      rw[hZ,hy]
    have hAvoid:=preperiodic_orbit_misses_critical hb hn hper
    intro he
    obtain ⟨i,hi,h0⟩:=(cycleMultiplier_eq_zero_iff hd b (R'.v j) n).1 he
    exact hAvoid i h0
  exact actual_paired_raw_census_from_landed_fiber hd hb.1 R R' hB hB' hAB hAB' hA hBphase hReg hRight

end GeneralMultibrot.ActualNormalizedFilledEnd
