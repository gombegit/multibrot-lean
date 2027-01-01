/- The literal periodic inflated fine palette component containing
the selected base flower has its ENTIRE normalized compact in
the same ORIGINAL complete open dynamic host. The positive
return maps it to that base flower, and the complete old cuts
nest under every whole relative period. No clipped annular cut
invariance or false K_t ⊆ K₀ assumption. Source only. -/
module
public import GeneralMultibrot.ActualDLH4TrueOldHostNesting
public import GeneralMultibrot.ActualDLH4AnyTimeEmbeddedInclusion
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
@[expose] public section
open Set Function Topology Complex Filter
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "g" => criticalIter d A.support.a
local notation "J" => A.support.J

theorem actual_H4_periodic_fine_whole_host
    (s:ℕ)(D:RelativeFineTimeData A M (s*p))(k:Fin p)(l:Fin D.P.m)
    (hE:actualFlower M.packet.Child.L (M.packet.r k)⊆D.P.D l)
    (hIdx:D.P.index l=k):
    D.P.D l⊆(J).symm '' cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k):=by
  let Ω:=cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)
  let B:=actualFlower (M.S (i+1)).P.L k
  let E':=J '' D.P.D l
  have hB:B⊆Ω:=(actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub k).2.2.2.2.2.2
  have hBE:B⊆E':=by
    unfold B
    rw [←M.packet.Cimg k]
    exact image_mono hE
  have hMap:MapsTo (g^[s*p]) E' B:=by
    intro z hz
    have hz':z∈D.P.L l:=D.P.image l ▸ hz
    rw [(D.P.modelComp l).2] at hz'
    have hRet := connectedComponentIn_subset _ _ hz'
    change (g^[s*p]) z∈J '' actualFlower M.packet.Child.L (M.packet.r (D.P.index l)) at hRet
    rwa [hIdx,M.packet.Cimg k] at hRet
  have hConn:IsPreconnected E':=(D.P.conn l).image J (J).continuous.continuousOn
  obtain ⟨w,hw⟩:=(M.marked.coarse.nontrivial k).nonempty
  have hwB:J w∈B:=by unfold B;rw[←M.packet.Cimg k];exact mem_image_of_mem J hw
  have hWhole:E'⊆Ω:=actual_H4_inflated_compact_original_host (M.Z i).cell A.support.ha
    (lagModelHeight_pos A) k s hConn (hBE hwB) (hB hwB) hB hMap
  intro z hz
  exact ⟨J z,hWhole (mem_image_of_mem _ hz),(J).symm_apply_apply _⟩

/-- Exact low strip of the original fine canonical system, not a
new AF or a physical subcompact. Its entire image under the same
all-time sewn inclusion is in the selected original phase host. -/
theorem actual_H4_periodic_fine_native_low_host
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (s:ℕ)(Lt:LagEmbeddedDisk A (s*p))(D:RelativeFineTimeData A M (s*p))
    (k:Fin p)(l:Fin D.P.m)
    (hE:actualFlower M.packet.Child.L (M.packet.r k)⊆D.P.D l)
    (hIdx:D.P.index l=k):
    ∃r∈Ioo 0 (D.S.h (some l)),∀z∈S r,
      (A.time.incAt 0 (s*p) (Nat.zero_le _)).G (D.S.P (some l) z)∈
      (Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X
        (lagModelHeight A) ((M.Z i).cell.sample k)))\((A.time.A 0).H ''relativeCoarsePhysical A M k):=by
  have hAF:AF (actualSewnFineDomain A M (s*p) D)
      (𝓝ˢ ((A.time.A (s*p)).H '' D.P.D l)) (D.S.P (some l)) (D.S.h (some l)):=
    (D.S.Uend l).af
  exact actual_H4_any_time_low_host A M R U C₀ C₁ L₀ L₁ Z (s*p) Lt D k hAF
    (D.P.sub l) (actual_H4_periodic_fine_whole_host A M s D k l hE hIdx)

end GeneralMultibrot.ActualALMeasuredSelection
