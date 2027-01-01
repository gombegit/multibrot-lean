/- Before the raw two-depth decision, choose one actual native
stage packet from the selected earlier physical palette.
Every component of the packet uses the same primary low
coarse/fine phase: actual original absolute return, earlier cap,
both native rings, exact d^s return calibration, true fine
end filter and double-sewn palette. The entire construction is
independent of positivity of the selected gap. -/
module
public import GeneralMultibrot.ActualB13H4NativeReturnFromExactStage
public import GeneralMultibrot.ActualB13H4SelectedNativeFineEnd
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower (MarkedReturn)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_H4_selected_native_stage_packet
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    (X:ActualRecordPhysicalProfile T M)(hED:∀z,E.chart z=parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(hb:∀n,T.q n≤b)
    {j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}(Sel:ActualFixedLagSelectedRecord X j i Par)
    (s:ℕ)(hs:s≤10*b)(hShort:s≤4*T.q (j+i+2)+10)
    (Fine:RelativeFineTimeData Sel.A Sel.Rel (s*towerPeriod 1 Sel.T'.relative (i+1)))
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1))):
    let tLag:=s*towerPeriod 1 Sel.T'.relative (i+1)
    let W:=max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j)
      (actualShiftedModelWidth M (j+i+2))
    let Gp:=X.G (j+i)
    let Gn:=X.G (j+i+1)
    let Ga:=X.G (j+i+2)
    let t:=towerPeriod 1 T.q (j+i+2)*s
    let F:=(criticalIter d c)^[t]
    let Bbase:=relativeCoarsePhysical Sel.A Sel.Rel k
    let V:=F⁻¹'{z:ℂ|greenPotential d c z<1}
    let L:=F⁻¹'(⋃r,actualFlower Gp.R.L r)
    let R₀:=Sel.A.time.A tLag
    ∃k':Fin (towerPeriod 1 T.q (j+i+2)),Bbase=actualFlower Gn.R.L k'∧
    ∃r:Fin (towerPeriod 1 T.q (j+i+1)),Bbase⊆actualFlower Gp.R.L r∧
    let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
    ∃Aprev:FilledEnd (F⁻¹'flowerComplement Gp.R.L 1) B,
    ∃Ret:MarkedReturn Aprev (X.marked (j+i) r) F (d^(s*T.q (j+i+1))),
    ∃ν:Fin Fine.P.m,Fine.P.index ν=k∧
    let Ephys:=Fine.P.D ν
    Bbase⊆Ephys∧Ephys⊆B∧
    Ephys=connectedComponentIn (F⁻¹'actualFlower Gn.R.L k') ((criticalIter d c)^[k'.val] Gn.y)∧
    IsCompact Ephys∧IsPreconnected Ephys∧
    physicalF R₀.D (actualSewnFineHole Sel.A Sel.Rel tLag Fine) (some ν)=𝓝ˢ (R₀.H ''Ephys)∧
    ∃Aold:RingCoordinates Aprev.D (Aprev.H ''actualFlower Gn.R.L k'),
      Aold.h⁻¹≤(degreeMax d b:ℝ)*W∧
      ((X.marked (j+i) r).h)⁻¹≤W∧((X.marked (j+i+2) Ga.center).h)⁻¹≤W∧
    ∃Anew:RingCoordinates Aprev.D (Aprev.H ''Ephys),
    ∃N:NativeReturnData (d:=d) (t:=t) (e:=d^s) (c:=c) Aprev Anew Aold,
      Nonempty (CoherentDoubleSewnPalette R₀ Aprev V L):=by
  classical
  dsimp only
  have hTime:towerPeriod 1 T.q (j+i+2)*s=s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1):=by
    rw[show j+i+2=(j+i+1)+1 by omega,towerPeriod]
    ring
  rw[hTime]
  obtain ⟨k',hk',r,hr,Aprev,⟨Ret⟩,hB,⟨ν,hν,hBE,hEB⟩,Aold,hOld,hPrev,hNext,hPal⟩:=
    actual_selected_physical_earlier_cap_budget X hED hc hb Sel s hs hShort Fine k
  obtain ⟨hE,hEc,hEp,hBase',hN⟩:=
    actual_selected_H4_native_fine_end Sel s Fine k ν hν k' hk' hBE
  rw[hTime] at hE
  have hEf:IsPreconnected (Fine.P.D ν)ᶜ:=Fine.P.full ν
  -- Keep the old ring on the literal ORIGINAL Gn phase.
  -- The native wrappers require exactly this compact; transport
  -- only the equal physical set index, preserving its height.
  have hOldEq: (Aprev.H ''relativeCoarsePhysical Sel.A Sel.Rel k)=
      Aprev.H ''actualFlower (X.G (j+i+1)).R.L k':=congrArg (Set.image Aprev.H) hk'
  let Aold':RingCoordinates Aprev.D (Aprev.H ''actualFlower (X.G (j+i+1)).R.L k'):=hOldEq ▸ Aold
  obtain ⟨Anew,⟨N'⟩⟩:=actual_H4_native_return_from_exact_stage (X.G (j+i+1)) hc s k'
    Aprev (by simpa only[hTime] using hE) hEc hEp hEf hBase' hEB Aold'
  have hHeight:
      ∀(P Q:Set ℂ)(hEq:P=Q)(R:RingCoordinates Aprev.D P),
        ((hEq ▸ R):RingCoordinates Aprev.D Q).h=R.h:=by
    intro P Q hEq R
    cases hEq
    rfl
  have hOld':Aold'.h⁻¹≤(degreeMax d b:ℝ)*
      max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j)
        (actualShiftedModelWidth M (j+i+2)):=by
    have hH:Aold'.h=Aold.h:=hHeight _ _ hOldEq Aold
    rw[hH]
    exact hOld
  let N:NativeReturnData (d:=d) (t:=s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1))
    (e:=d^s) (c:=c) Aprev Anew Aold':=
      Eq.mp (congrArg (fun n : ℕ => NativeReturnData (d:=d) (t:=n)
        (e:=d^s) (c:=c) Aprev Anew Aold') hTime) N'
  exact ⟨k',hk',r,hr,Aprev,Ret,ν,hν,hBE,hEB,hE,hEc,hEp,hN,Aold',hOld',hPrev,hNext,Anew,N,hPal⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
