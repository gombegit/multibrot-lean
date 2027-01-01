/- Native return data on the SAME already chosen earlier cap
and old ring. The selected inflated fine compact is the whole
original periodic inverse component; hence its exact regular
fiber count is d^s (not just a coarse absolute degree bound).
The additional ring and calibration are selected once before
the raw two-depth test and retained for the completed contact.
-/
module
public import GeneralMultibrot.ActualB13SelectedNativeEarlierReturn
public import GeneralMultibrot.ActualDLH4SameSourceReturnGerm
public import GeneralMultibrot.ActualFineIslandReturnPeriod
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualPeriodicPhysicalEndTower
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualPeriodicPhysicalEndTower
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_H4_native_return_from_exact_stage
    {d base:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gn:StageCyclicData T j)(hc:c∈RepellingInfinite d)
    (s:ℕ)(k:Fin (towerPeriod base T.q (j+1)))
    {Y K Ephys:Set ℂ}(Aprev:FilledEnd Y K)
    (hE:Ephys=connectedComponentIn
      (((criticalIter d c)^[towerPeriod base T.q (j+1)*s])⁻¹'actualFlower Gn.R.L k)
      ((criticalIter d c)^[k.val] Gn.y))
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)(hEf:IsPreconnected Ephysᶜ)
    (hBE:actualFlower Gn.R.L k⊆Ephys)(hEK:Ephys⊆K)
    (Aold:RingCoordinates Aprev.D (Aprev.H ''actualFlower Gn.R.L k)):
    ∃Anew:RingCoordinates Aprev.D (Aprev.H ''Ephys),
      Nonempty (NativeReturnData (d:=d) (t:=towerPeriod base T.q (j+1)*s) (e:=d^s) (c:=c)
        Aprev Anew Aold):=by
  classical
  let p:=towerPeriod base T.q (j+1)
  let B:=actualFlower Gn.R.L
  let w:ℂ:=(criticalIter d c)^[k.val] Gn.y
  have hw:w∈B k:=Gn.anchor k
  have hPer:ExactPeriodicPoint d c w p:=exact_periodic_shift Gn.per _
  have hNo:∀n:ℕ,criticalOrbit d c n≠w:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPer.1
    (by simpa [orbitPoint] using hPer.periodic.2)
  have hReg:w∉criticalValueSet d c (p*s):=
    not_mem_criticalValueSet_iff.2 (fun n _ _=>(hNo n).symm)
  have hRet:((finRotate p:Fin p→Fin p)^[s*p]) k=k:=
    actual_full_cycle_iterate_return (finRotate p) (actual_finRotate_full_cycle Gn.per.1) s k
  obtain ⟨i₀,hi₀⟩:=Gn.cv
  have hBconn(k:Fin p):IsConnected (B k):=
    ⟨(Gn.nontrivial k).nonempty,Gn.conn k⟩
  have hCount:=actual_periodic_fine_full_cycle_degree hd c (finRotate p) B Gn.compact hBconn
    Gn.full Gn.nontrivial Gn.disjoint Gn.maps hi₀ (actual_finRotate_full_cycle Gn.per.1)
    s k (x:=w) (w:=w) hw (hRet.symm ▸ hw) (by simpa only[Nat.mul_comm] using hReg)
  rw[hRet,Nat.mul_comm s p,←hE] at hCount
  have hEn:Ephys.Nontrivial:=(Gn.nontrivial k).mono hBE
  have hCon:IsConnected Ephys:=⟨hEn.nonempty,hEp⟩
  have hHfull:IsPreconnected (Aprev.H ''Ephys)ᶜ:=by
    rw[←Aprev.H.image_compl]
    exact hEf.image _ Aprev.H.continuous.continuousOn
  have hHV:Aprev.H ''Ephys⊆Aprev.D:=((image_mono hEK).trans Aprev.HC.le).trans Aprev.CD
  obtain ⟨Anew⟩:=actual_ring_coordinates_exists Aprev.Dopen Aprev.Dsimply Aprev.Dbounded
    (hEc.image Aprev.H.continuous) (hEp.image _ Aprev.H.continuous.continuousOn)
    hHfull (hEn.image Aprev.H.injective) hHV
  have hMaps:MapsTo ((criticalIter d c)^[p*s]) (B k) (B k):=by
    rw[Nat.mul_comm p s]
    simpa only[hRet] using actual_cycle_iterate_maps (finRotate p) B Gn.maps (s*p) k
  exact ⟨Anew,actual_H4_same_source_local_return_data hd Aprev hEc hCon hEf hEn
    (Gn.compact k) (hBconn k) (Gn.full k) (Gn.nontrivial k) hEK (hBE.trans hEK)
    (hMaps hw) hE hw hReg (by positivity) hCount Anew Aold⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
