/- One actual relative lagged complete measured diagram with
the exact entire positive-width census. This is the SAME
original coarse system for escape-average, AL masks, and
DL/H4 selected source labels. The old truncated-list interface
is retained separately. Source recovery awaiting checks. -/
module
public import GeneralMultibrot.ActualALRelativeCoarseAtlas
public import GeneralMultibrot.ActualALCompleteFixedDiagram

@[expose] public section
open Set Filter Topology Complex Function Bornology MeasureTheory
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualALCompleteFixedDiagram
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

theorem actual_AL_relative_complete_fixed_diagram :
    let p:=towerPeriod 1 T'.relative (i+1)
    let B:=A.time.A 0
    let S:=M.marked.B.S
    ∃ (m:ℕ)(a:Fin m→Arc S.P S.h)(D:MeasuredCanonicalFamily S.S a),
      m≤14*p∧Fintype.card {k:Fin m//0<D.X k}+3≤3*p∧
      (∀j k,j≠k→¬(a j).Rel S.S.pos (a k))∧
      (∀b:Arc S.P S.h,2<b.wid→∃k,b.Rel S.S.pos (a k)∧0<D.X k)∧
      (∀e,∑k,incid a k e*D.X k≤1/S.h e)∧
      (∑e,(1/S.h e-∑k,incid a k e*D.X k))≤53*p∧
      ∃Mfull:∀k,FullMarkedFlower S.S (a k),(∀k,D.R k=(Mfull k).M.R)∧
        (∀k x,x∈Ioo 0 (D.X k)→∀O∈physicalF B.D (fun l=>B.H '' relativeCoarsePhysical A M l) (a k).e,
          (D.q k)⁻¹'O∈𝓝[Bx (D.X k)] (x:ℂ))∧
        ∀k x,x∈Ioo 0 (D.X k)→∀O∈physicalF B.D (fun l=>B.H '' relativeCoarsePhysical A M l) (a k).f,
          (D.q k)⁻¹'O∈𝓝[Bx (D.X k)] ((x:ℂ)+I):=by
  intro p B S
  let K:=relativeCoarsePhysical A M
  have hConn(k:Fin p):IsPreconnected (B.H '' K k):=(M.marked.coarse.conn k).image _ B.H.continuous.continuousOn
  have hFull(k:Fin p):IsPreconnected (B.H '' K k)ᶜ:=by
    rw [←Set.image_compl_eq B.H.bijective]
    exact (M.marked.coarse.full k).image _ B.H.continuous.continuousOn
  have hNon(k:Fin p):(B.H '' K k).Nontrivial:=by
    obtain ⟨x,hx,y,hy,hxy⟩:=M.marked.coarse.nontrivial k
    exact ⟨B.H x,mem_image_of_mem _ hx,B.H y,mem_image_of_mem _ hy,fun he=>hxy (B.H.injective he)⟩
  exact actual_complete_fixed_diagram (actualRelativeCoarseHoles A M) S B.Dbounded B.Dsimply hConn hFull hNon

end GeneralMultibrot.ActualALMeasuredSelection
