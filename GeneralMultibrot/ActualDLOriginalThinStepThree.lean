/-
True original Step 3: locate the two already selected thin
obstacles in the COMPLETE next-stage inverse palette of the
old physical cap. The other-island crossing widths are charged
to the chosen next original peripheral ends, which belong to
the *actual* DL common reservoir max(old+lag,next), not to an
independently assumed record at the current level. Only the
old physical relative degree e is paid. Source-only recovery.
-/
module
public import GeneralMultibrot.ActualDLOriginalThinWavePalette
public import GeneralMultibrot.ActualDLActualThinStepThreePair
public import GeneralMultibrot.ActualDLStageEarlierPhaseReservoir
@[expose] public section
noncomputable section
open Set Function Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDLActualThinStepThreePair GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4300000

local notation "Ipar" => Ioo (0:ℝ) 1

/-- The chosen true next-stage marked ends are retained by
literal reindexing (all chart coordinates unchanged). Every
earlier periodic flower meets the true later periodic family:
follow one actual postcritical orbit, not an assumed angular
surjection. -/
theorem actual_original_thin_step_three {d base:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (Tr:OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i))
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈multibrotSet d)
    (s:ℕ){K Ephys:Set ℂ}{x:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gp.R.L i) x)
    (hx:((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) x∈actualFlower Gp.R.L i)
    (V:OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (R:MarkedReturn A₀ Bprev ((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) (d^(s*T.q (j+1))))
    (Bnext:∀j:Fin (towerPeriod base T.q (j+3)),FilledEnd (flowerComplement Ga.R.L 1) (actualFlower Ga.R.L j))
    {M:ℝ}(hM:(Bnext Ga.center).h⁻¹≤M):
    let t:=towerPeriod base T.q (j+2)*s
    let er:=d^(s*T.q (j+1))
    ∃κ:Type,∃hκ:Fintype κ,∃J:κ→Set ℂ,∃thin:Fin 2→κ,
      (∀a,IsCompact (J a)∧IsConnected (J a)∧IsPreconnected (J a)ᶜ∧(J a).Nontrivial)∧
      Pairwise (fun a b=>Disjoint (J a) (J b))∧
      (⋃a,J a)=K∩((criticalIter d c)^[t])⁻¹'(⋃l,actualFlower Ga.R.L l)∧
      thin 0≠thin 1∧(∀v,J (thin v)=V.E v)∧
      ∀v:Fin 2,width volume (actualOtherIslandFamily A₀.D (fun a=>A₀.H ''J a) (thin v))≤ENNReal.ofReal ((er:ℝ)*M):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let m:=towerPeriod base T.q (j+3)
  let t:=p*s
  let er:=d^(s*T.q (j+1))
  let f:=criticalIter d c
  let B:=actualFlower Gp.R.L
  let B':Fin m→Set ℂ:=actualFlower Ga.R.L
  let b':Fin m→ℂ:=fun j=>f^[j.val] Ga.y
  let U:Set ℂ:={z|greenPotential d c z<1}
  have hG₀:flowerComplement Gp.R.L 1=U\⋃j,B j:=by
    ext z
    simp [flowerComplement,ActualOldStarCells.outer,U,B,not_le]
  have hG₁:flowerComplement Ga.R.L 1=U\⋃j,B' j:=by
    ext z
    simp [flowerComplement,ActualOldStarCells.outer,U,B',not_le]
    intro _
    exact Iff.rfl
  let A':FilledEnd ((f^[t])⁻¹'(U\⋃j,B j)) K:=reindexFilled (congrArg (fun W:Set ℂ=>(f^[t])⁻¹'W) hG₀) rfl A₀
  let D':FilledEnd (U\⋃j,B j) (B i):=reindexFilled hG₀ rfl Bprev
  let Ret:MarkedReturn A' D' (f^[t]) er:=reindexMarkedReturn (congrArg (fun W:Set ℂ=>(f^[t])⁻¹'W) hG₀) rfl hG₀ rfl R
  let BN(j:Fin m):FilledEnd (U\⋃j,B' j) (B' j):=reindexFilled hG₁ rfl (Bnext j)
  have hD:∀j,(BN j).h⁻¹≤M:=by
    intro j
    have he:=actual_stage_all_phase_reservoir Ga Bnext hM j
    simpa only [BN,reindexFilled_h] using he
  have hParent(j':Fin m):∃i':Fin n,B' j'⊆B i':=by
    obtain ⟨i',hi',_⟩:=actual_stage_phase_flower_parent hED Gp Ga (by omega:j≤j+2) j'
    exact ⟨i',hi'⟩
  choose idx hIdx using hParent
  obtain ⟨i₀,hic⟩:=Gp.cv
  obtain ⟨i₁,hic'⟩:=Ga.cv
  have hMeet:∀i':Fin n,(B i'∩⋃j,B' j).Nonempty:=by
    intro i'
    obtain ⟨v,hv,_⟩:=GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gp.per.1 i₀ i'
    refine ⟨f^[v.val] c,?_,?_⟩
    · exact hv ▸ actual_cycle_iterate_maps (finRotate n) B Gp.maps v.val i₀ hic
    · exact mem_iUnion.2 ⟨((finRotate m:Fin m→Fin m)^[v.val]) i₁,
        actual_cycle_iterate_maps (finRotate m) B' Ga.maps v.val i₁ hic'⟩
  have hCV:criticalValueSet d c t⊆⋃j,B' j:=
    actual_periodic_union_contains_critical_values hd c (finRotate m) B' Ga.maps hic' t
  have hBU:∀i':Fin n,B i'⊆U:=by
    intro i' z hz
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (Gp.global i' hz)]
    norm_num
  obtain ⟨κ,hκ,J,l,thin,hJ,hDis,hAll,hThin,hNames,hWidth⟩:=
    actual_two_thin_step_three_budgets hd hc B B' b' Gp.compact
      (fun j=>⟨(Gp.nontrivial j).nonempty,Gp.conn j⟩) Gp.full Gp.nontrivial
      (fun _ _ h=>Gp.disjoint _ _ h) Ga.compact
      (fun j=>⟨(Ga.nontrivial j).nonempty,Ga.conn j⟩) Ga.full Ga.nontrivial
      (fun _ _ h=>Ga.disjoint _ _ h) Ga.anchor idx hIdx hMeet (show (0:ℝ)<1 by norm_num) hBU hCV hx hK A' D' Ret
      V.E (fun _=>V.target) (fun v=>(V.geom v).2.2.2.2.1.nonempty)
      (fun v=>(V.physicalIn v).2.trans inter_subset_left) V.disj V.comp BN hD
  exact ⟨κ,hκ,J,thin,hJ,hDis,hAll,hThin,fun v=>(hNames v).1,
    fun v=>by simpa only [A',reindexFilled_D,reindexFilled_H] using hWidth v⟩

end GeneralMultibrot.ActualALMeasuredSelection
