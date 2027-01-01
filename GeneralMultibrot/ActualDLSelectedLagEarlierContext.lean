/-
The actual H1-selected current physical base flower, lying
inside the original selected lag central flower, determines
the earlier whole original cap and the double-sewn surface.
Its true earlier physical parent is selected by compact
connectedness, not by an angular index assumption. The
same absolute time is used for both inverse palettes.
No hypothesis on the full lagged return degree.
Source-only pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLCoherentDoubleSewnPalette
public import GeneralMultibrot.ActualDLStageEarlierPhaseReservoir
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- The exact selected H1 base flower and its original lag
membership suffice for the simultaneous earlier original cap
and double sewing, with a true lag-independent earlier
peripheral budget and chosen original-phase target end. -/
theorem actual_selected_lag_earlier_context
    {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{l j:ℕ}
    (Gl:StageCyclicData T l)(Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(hlj:l≤j)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈multibrotSet d)
    (k:Fin (towerPeriod base T.q (j+2)))
    (hBase:actualFlower Gn.R.L k⊆Gl.K 0)
    (s b lagTime:ℕ)(hs:s≤10*b)(hq:T.q (j+1)≤b)
    (hTime:towerPeriod base T.q (l+1)*lagTime=s*T.q (j+1)*towerPeriod base T.q (j+1))
    (R:FilledEnd (Gl.Y {z:ℂ|greenPotential d c z<1} lagTime) (Gl.K lagTime))
    (A:∀i:Fin (towerPeriod base T.q (j+1)),FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    {M:ℝ}(hM:0≤M)(hWidth:(A Gp.center).h⁻¹≤M):
    let t:=s*T.q (j+1)*towerPeriod base T.q (j+1)
    let F:ℂ→ℂ:=(criticalIter d c)^[t]
    let V:=F⁻¹'{z:ℂ|greenPotential d c z<1}
    let L:=F⁻¹'(⋃i,actualFlower Gp.R.L i)
    let Bbase:=actualFlower Gn.R.L k
    ∃i:Fin (towerPeriod base T.q (j+1)), Bbase⊆actualFlower Gp.R.L i∧
      let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L i) ((criticalIter d c)^[i.val] Gp.y)
      ∃A₀:FilledEnd (F⁻¹'flowerComplement Gp.R.L 1) B,
        Nonempty (MarkedReturn A₀ (A i) F (d^(s*T.q (j+1))))∧Bbase⊆B∧
        ∃Ring:RingCoordinates A₀.D (A₀.H ''Bbase),
          Ring.h⁻¹≤(d:ℝ)^(10*b*b)*M∧Nonempty (CoherentDoubleSewnPalette R A₀ V L):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod base T.q (l+1)
  let m:=s*T.q (j+1)
  let t:=m*n
  let f:=criticalIter d c
  let F:=f^[t]
  let V₀:Set ℂ:={z:ℂ|greenPotential d c z<1}
  let V:=F⁻¹'V₀
  let P:=actualFlower Gp.R.L
  let Q:=actualFlower Gl.R.L
  let L:=F⁻¹'(⋃i,P i)
  let Bbase:=actualFlower Gn.R.L k
  obtain ⟨i,hParent,_⟩:=actual_stage_phase_flower_parent hE Gp Gn (by omega) k
  let a:=f^[i.val] Gp.y
  let B:=connectedComponentIn (F⁻¹'P i) a
  obtain ⟨A₀,Ret,hBbase,Ring,hBound⟩:=actual_stage_earlier_phase_prefix_reservoir Gp Gn hc A s b hs hq hM hWidth k i hParent
  have hBaseOld:Bbase⊆Q Gl.center:=by unfold Q;rw [←Gl.baseCap];exact hBase
  obtain ⟨z,hz⟩:=(Gn.nontrivial k).nonempty
  have hPi:P i⊆Q Gl.center:=actual_finite_closed_partition_member Gl.compact (fun _ _ h=>Gl.disjoint _ _ h)
    (Gp.conn i) ((subset_iUnion P i).trans (actual_stage_cyclic_union_nested hE Gl Gp hlj))
    (show (P i∩Q Gl.center).Nonempty from ⟨z,hParent hz,hBaseOld hz⟩)
  have hPphase:((finRotate n:Fin n→Fin n)^[t]) i=i:=
    GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate n) (GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gp.per.1) m i
  have hPmap:MapsTo F (P i) (P i):=by
    simpa only [hPphase] using actual_cycle_iterate_maps (finRotate n) P Gp.maps t i
  have ha:F a∈P i:=hPmap (Gp.anchor i)
  have hPcap:P i⊆B:=(Gp.conn i).subset_connectedComponentIn (Gp.anchor i) hPmap
  have hQphase:((finRotate p:Fin p→Fin p)^[t]) Gl.center=Gl.center:=by
    have ht : p * lagTime = t := hTime
    rw [←ht, Nat.mul_comm p lagTime]
    exact GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate p) (GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gl.per.1) lagTime Gl.center
  have hQmap:MapsTo F (Q Gl.center) (Q Gl.center):=by
    simpa only [hQphase] using actual_cycle_iterate_maps (finRotate p) Q Gl.maps t Gl.center
  have hZero:F 0∈Q Gl.center:=hQmap Gl.centerZero
  have hKlag:Gl.K lagTime=connectedComponentIn (F⁻¹'Q Gl.center) 0:=by
    rw [Gl.K_eq,hTime]
  have hQcap:Q Gl.center⊆Gl.K lagTime:=by
    rw [hKlag]
    exact (Gl.conn Gl.center).subset_connectedComponentIn Gl.centerZero hQmap
  have hBpre:B⊆F⁻¹'Q Gl.center:=(connectedComponentIn_subset _ _).trans (preimage_mono hPi)
  have hzB:z∈B:=hBbase hz
  have hzK:z∈Gl.K lagTime:=hQcap (hBaseOld hz)
  have hBsub:B⊆Gl.K lagTime:=by
    have he:Gl.K lagTime=connectedComponentIn (F⁻¹'Q Gl.center) z:=
      hKlag.trans (connectedComponentIn_eq (hKlag ▸ hzK))
    rw [he]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzB hBpre
  have hRY:Gl.Y V₀ lagTime=F⁻¹'flowerComplement Gl.R.L 1:=by
    have hD:flowerComplement Gl.R.L 1=V₀\⋃i,Q i:=by
      ext w
      simp [flowerComplement,outer,V₀,Q,not_le]
    rw [hD]
    change (f^[p*lagTime])⁻¹'(V₀\⋃i,Q i)=_
    rw [hTime]
  have hC:=actual_stage_coherent_double_sewn_palette Gl Gp hlj hE hc t Gl.center i
    hZero ha hKlag (show B=connectedComponentIn (F⁻¹'P i) a from rfl) hBsub R A₀ hRY rfl
  exact ⟨i,hParent,A₀,Ret,hBbase,Ring,hBound,hC⟩

end GeneralMultibrot.ActualALMeasuredSelection
