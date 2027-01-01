/- Exact actual physical matched half paths, embedded into the
same lagged fine and target sewn charts. The positive return
and inclusion both land in the original selected host, while
the fine half lies in the full punctured native system. No
independent physical lifts replace these paths. -/
module
public import GeneralMultibrot.ActualDLH4RelativeMatchedHalfHost
public import GeneralMultibrot.ActualDLH4LiteralSewnHalfTransport
public import GeneralMultibrot.ActualDLH4ActualCanonicalTargetStarSections
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualPhaseAFlowerGrowth
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3800000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "n" => towerPeriod base T.q (j+1)
local notation "J" => A.support.J

theorem actual_H4_literal_matched_sewn_half_actual
    (s:ℕ)(Lt:LagEmbeddedDisk A (s*p))(D:RelativeFineTimeData A M (s*p))
    (k:Fin p)(l:Fin D.P.m)
    (hBase:relativeCoarsePhysical A M k⊆D.P.D l)(hIdx:D.P.index l=k)
    {x y β:ℂ}(hx:x∈D.P.D l)(hy:y∈relativeCoarsePhysical A M k)(hβ:β∈G.K 0)
    (Γ:Path x β)(Λ:Path y β)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∉D.P.D l)
    (hRet:∀t:I,((criticalIter d c)^[n*(s*p)]) (Γ t)=Λ t)
    (hΛ:∀t∈Ioo (0:I) 1,Λ t∈((J).symm ''cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k))\relativeCoarsePhysical A M k)
    (hΓV:∀t:I,Γ t∈(A.time.A (s*p)).V)
    (hΛV:∀t:I,Λ t∈(A.time.A 0).V)
    (hΓO:∀t:I,(A.time.A (s*p)).H (Γ t)∈Lt.O A)
    (hΛO:∀t:I,(A.time.A 0).H (Λ t)∈L₀.O A):
    let W:=(Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)))\(A.time.A 0).H ''relativeCoarsePhysical A M k
    (∀t:I,D.R.G ((A.time.A (s*p)).H (Γ t))=(A.time.A 0).H (Λ t))∧
    (∀t∈Ioo (0:I) 1,(A.time.A (s*p)).H (Γ t)∈actualSewnFineDomain A M (s*p) D)∧
    (∀t∈Ioo (0:I) 1,(A.time.A 0).H (Λ t)∈W)∧
    (∀t∈Ioo (0:I) 1,(A.time.incAt 0 (s*p) (Nat.zero_le _)).G
      ((A.time.A (s*p)).H (Γ t))∈W):=by
  dsimp only
  let t:=s*p
  let Bs:=A.time.A t
  let B₀:=A.time.A 0
  let Ω:=(J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k)
  let K:=relativeCoarsePhysical A M k
  let O:=Z.D₀.emb ''Ω
  let W:=O\B₀.H ''K
  obtain ⟨_,_,_,hKO,hWY,_,_,_⟩:=actual_H4_selected_embedded_host A M R U C₀ C₁ L₀ L₁ Z k
  have hReturn:∀r:I,D.R.G (Bs.H (Γ r))=B₀.H (Λ r):=fun r=>
    actual_H4_literal_sewn_half_transport A t L₀ Lt D.R (hΓV r) (hΛV r) (hΓO r) (hΛO r) (hRet r)
  have hΓDisk:∀r:I,Γ r∈lagPhysicalDisk A t:=by
    intro r
    have he:=Lt.bij.mapsTo (hΓO r)
    rw [show Bs.Q (Bs.H (Γ r))=Γ r from Bs.QH (hΓV r)] at he
    exact he
  have hΛW:∀r∈Ioo (0:I) 1,B₀.H (Λ r)∈W:=by
    intro r hr
    have he:Z.D₀.emb (Λ r)=B₀.H (Λ r):=by
      exact (congrArg (fun w => Z.D₀.emb w) (show B₀.Q (B₀.H (Λ r))=Λ r from B₀.QH (hΛV r)).symm).trans (Z.D₀.inv _ (hΛO r))
    refine ⟨he ▸ mem_image_of_mem _ (hΛ r hr).1,?_⟩
    rintro ⟨w,hw,hwEq⟩
    exact (hΛ r hr).2 ((B₀.H.injective hwEq) ▸ hw)
  have hFine:∀r∈Ioo (0:I) 1,Bs.H (Γ r)∈actualSewnFineDomain A M t D:=by
    intro r hr
    refine ⟨Lt.subO A (hΓO r),?_⟩
    intro hBad
    obtain ⟨q,hq⟩:=mem_iUnion.1 hBad
    obtain ⟨w,hw,he⟩:=hq
    have hEq:w=Γ r:=Bs.H.injective he
    have hFw:((criticalIter d c)^[n*t]) w∈relativeCoarsePhysical A M (D.P.index q):=D.P.maps q hw
    rw [hEq,hRet] at hFw
    exact (hWY (hΛW r hr)).2 (mem_image_of_mem _ (mem_iUnion.2 ⟨_,hFw⟩))
  have hxΩ:x∈Ω:=actual_H4_periodic_fine_whole_host A M s D k l hBase hIdx hx
  have hyΩ:y∈Ω:=by
    have hModel:J y∈actualFlower (M.S (i+1)).P.L k:=M.packet.Cimg k ▸ mem_image_of_mem _ hy
    have hIn:actualFlower (M.S (i+1)).P.L k⊆cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k):=
      (actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per
        (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
        (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub k).2.2.2.2.2.2
    exact ⟨J y,hIn hModel,(J).symm_apply_apply _⟩
  have hΓΩ:∀r∈Ioo (0:I) 1,Γ r∈Ω:=
    actual_H4_relative_matched_source_half_host A M s k Γ Λ hxΩ hyΩ hΓDisk hRet
      (fun r hr=>(hΛ r hr).1)
  refine ⟨hReturn,hFine,hΛW,?_⟩
  intro r hr
  let inc:=A.time.incAt 0 t (Nat.zero_le _)
  have hIO:inc.G (Bs.H (Γ r))∈L₀.O A:=
    (actual_H4_any_time_embedded_inclusion A t Lt L₀).1 (hΓO r)
  have he:inc.G (Bs.H (Γ r))=Z.D₀.emb (Γ r):=by
    exact (Z.D₀.inv _ hIO).symm.trans (congrArg (fun w => Z.D₀.emb w)
      ((inc.rel _ (Lt.subO A (hΓO r))).trans (Bs.QH (hΓV r))))
  have hOff:=actual_H4_actual_inclusion_domain A M t D (hFine r hr)
  exact ⟨he.symm ▸ mem_image_of_mem _ (hΓΩ r hr),
    fun hK=>hOff.2 (image_mono (subset_iUnion (relativeCoarsePhysical A M) k) hK)⟩

end GeneralMultibrot.ActualALMeasuredSelection
