/- Direct actual selected relative phase / absolute original
Fat half-reference assembly, with the common physical open
neighborhood chosen before any paths. The same literal fine
hole, lag chart, marked return and old host are retained.
The short/long proof uses this for each near/far phase. -/
module
public import GeneralMultibrot.ActualDLH4CommonParentMaterialsBeforeReference
public import GeneralMultibrot.ActualDLH4LiteralPeriodicFineFullComponent
public import GeneralMultibrot.ActualDLH4RelativeParentPhaseHost
public import GeneralMultibrot.ActualDLH4FatReferenceHalfActual
public import GeneralMultibrot.ActualDLH4LiteralMatchedSewnHalfActual
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5000000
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
local notation "g" => criticalIter d A.support.a

theorem actual_H4_actual_phase_sewn_reference_half
    (hc:c∈RepellingInfinite d)
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (s:ℕ)(hs:0<s)(Lt:LagEmbeddedDisk A (s*p))(D:RelativeFineTimeData A M (s*p))
    (k:Fin p)(k':Fin (towerPeriod base T.q (j+i+2)))
    (hk':k'.val=(M.packet.r k).val)
    (hBaseEq:relativeCoarsePhysical A M k=actualFlower Gn.R.L k')
    (l:Fin D.P.m)(hBase:relativeCoarsePhysical A M k⊆D.P.D l)(hIdx:D.P.index l=k)
    {x:↥(M.Z i).X}
    (hx:x.val=g^[k.val] (M.Z i).cell.y)
    (hFat:(J).symm x.val=(F.C k').H.symm F.β)
    (hFr:x.val∈frontier (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k)))
    {W:Set ℂ}(hW:IsOpen W)(hCW:(F.C k').K⊆W)(hC0:(F.C k').K⊆G.K 0)
    (hWt:W⊆(A.time.A (s*p)).V)(hW0:W⊆(A.time.A 0).V)
    (hEmbT:MapsTo (A.time.A (s*p)).H W (Lt.O A))
    (hEmb0:MapsTo (A.time.A 0).H W (L₀.O A)):
    let B:=relativeCoarsePhysical A M k
    let Ephys:=D.P.D l
    let C:=F.C k'
    let Fat:=F.fat k'
    let z:=C.H.symm F.β
    let O:=(Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)))\(A.time.A 0).H ''B
    ∃Γ:Path (C.H.symm (Fat.V (s+1)).x) z,
      ∃Λ:Path (C.H.symm (Fat.V 1).x) z,
      C.H.symm (Fat.V (s+1)).x∈Ephys\B∧C.H.symm (Fat.V 1).x∈B∧
      (∀r:I,D.R.G ((A.time.A (s*p)).H (Γ r))=(A.time.A 0).H (Λ r))∧
      (∀r∈Ioo (0:I) 1,(A.time.A (s*p)).H (Γ r)∈actualSewnFineDomain A M (s*p) D)∧
      (∀r∈Ioo (0:I) 1,(A.time.A 0).H (Λ r)∈O)∧
      (∀r∈Ioo (0:I) 1,(A.time.incAt 0 (s*p) (Nat.zero_le _)).G
        ((A.time.A (s*p)).H (Γ r))∈O)∧
      (∀r:I,0<r→Γ r∈W∧Λ r∈W)∧
      (∀r:I,0<r→Γ r∈C.H.symm ''(Fat.V 1).reg∧Λ r∈C.H.symm ''(Fat.V 1).reg)∧
      InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
  classical
  dsimp only
  let B:=relativeCoarsePhysical A M k
  let Ephys:=D.P.D l
  let C:=F.C k'
  let Fat:=F.fat k'
  let β:=C.H.symm F.β
  let Ω:=(J).symm ''cell d hd A.support.a (M.Z i).X
    (lagModelHeight A) ((M.Z i).cell.sample k)
  let pabs:=towerPeriod base T.q (j+i+2)
  have hq:2≤T.q (j+i+2):=(T.stage (j+i+2)).S.q_ge
  have hTime:n*(s*p)=pabs*s:=by unfold pabs;rw [actual_DL_relative_absolute_period A M];ring
  have hEabs:∃z∈Ephys,Ephys=connectedComponentIn (((criticalIter d c)^[pabs*s])⁻¹'actualFlower Gn.R.L k') z:=by
    obtain ⟨z,hz⟩:=(D.P.nontrivial l).nonempty
    have he:=actual_H4_literal_fine_full_component A M (s*p) D k l hIdx hz
    change Ephys=connectedComponentIn (((criticalIter d c)^[n*(s*p)])⁻¹'B) z at he
    unfold B at he
    rw [hBaseEq,hTime] at he
    exact ⟨z,hz,he⟩
  obtain ⟨z,hz,hE⟩:=hEabs
  have hBase':actualFlower Gn.R.L k'⊆Ephys:=hBaseEq ▸ hBase
  obtain ⟨hEP,hBP,hImg,hInv,hConj⟩:=actual_H4_fat_model_full_inverse F k' hq hE hBase'
    (Gn.compact k') (Gn.conn k') (Gn.nontrivial k').nonempty
  obtain ⟨hΩ,hHost,hβFr⟩:=actual_H4_relative_parent_phase_host A M Gp Gn F k hx k' hk' hFat
    (lagModelHeight_pos A) hFr
  have hBΩ:B⊆Ω:=by
    intro w hw
    have hm:J w∈actualFlower (M.S (i+1)).P.L k:=M.packet.Cimg k ▸ mem_image_of_mem _ hw
    have hIn:actualFlower (M.S (i+1)).P.L k⊆cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k):=
      (actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
        (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
        (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub k).2.2.2.2.2.2
    exact ⟨J w,hIn hm,(J).symm_apply_apply _⟩
  have hβOut:β∉actualFlower Gn.R.L k':=by
    intro hb
    have hm:β∈B:=by unfold B;rw [hBaseEq];exact hb
    have hi:β∈interior Ω:=by unfold Ω;rw[hΩ.isOpen.interior_eq];exact hBΩ hm
    exact disjoint_left.1 disjoint_interior_frontier hi hβFr
  obtain ⟨Γ,Λ,hRet,hΛ,hΓ,hW',hV,hΓi,hΛi⟩:=actual_H4_fat_reference_half_actual
    Gn.per.1 hq hs hc F k' hE hBase' (Gn.compact k') (Gn.conn k') (Gn.nontrivial k').nonempty
    hΩ hW hCW hHost hβFr hβOut
  have hBi:C.H ''B=⋃r:Fin (T.q (j+i+2)),(criticalIter d F.a)^[r.val] ''littleFill F.L.L:=by
    unfold B
    rw [hBaseEq]
    simpa only [(F.ctx k').2.2.2] using! Fat.bushImage
  have hOld:C.H.symm (Fat.V 1).x∈B:=by
    obtain ⟨w,hw,he⟩:=(hBi.symm ▸ Fat.firstMem)
    rw [←he,C.H.symm_apply_apply]
    exact hw
  have hNew:C.H.symm (Fat.V (s+1)).x∈Ephys:=by
    have hNewM:((criticalIter d F.a)^[s]) (Fat.V (s+1)).x∈C.H ''actualFlower Gn.R.L k':=by
      rw [←hBaseEq,hBi]
      have h:=connectedComponentIn_subset _ _ (Fat.noncut s).1
      exact h
    obtain ⟨w,hw,he⟩:=(hImg.symm ▸ hNewM : (Fat.V (s+1)).x∈C.H '' Ephys)
    rw [←he,C.H.symm_apply_apply]
    exact hw
  have hNewOut:C.H.symm (Fat.V (s+1)).x∉B:=by
    intro h
    have hM:C.H (C.H.symm (Fat.V (s+1)).x)∈C.H ''B:=mem_image_of_mem _ h
    rw [C.H.apply_symm_apply,hBi] at hM
    have hRmem:(Fat.V (s+1)).x∈Fat.R s:=by
      have he:(Fat.V (s+1)).x∈Fat.R s∩Fat.R (s+1):=
        (Fat.Rtouch s).symm ▸ mem_singleton _
      exact he.1
    have he:=Fat.Rbush s hs ⟨hM,hRmem⟩
    exact Fat.different s (mem_singleton_iff.1 he).symm
  have hΓW:∀r:I,Γ r∈W:=by
    intro r
    by_cases hr:0<r
    · exact (hW' r hr).1
    · have hr0:r=0:=le_antisymm (le_of_not_gt hr) r.2.1
      rw [hr0,Γ.source]
      exact hCW (hEP hNew)
  have hΛW:∀r:I,Λ r∈W:=by
    intro r
    by_cases hr:0<r
    · exact (hW' r hr).2
    · have hr0:r=0:=le_antisymm (le_of_not_gt hr) r.2.1
      rw [hr0,Λ.source]
      exact hCW (hBP (hBaseEq ▸ hOld))
  have hβ:C.H.symm F.β∈G.K 0:=by
    have hf:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
    obtain ⟨w,hw,he⟩:=(C.Himg.symm ▸ hf:F.β∈C.H '' C.K)
    rw [←he,C.H.symm_apply_apply]
    exact hC0 hw
  have hRet':∀r:I,((criticalIter d c)^[n*(s*p)]) (Γ r)=Λ r:=by rw [hTime];exact hRet
  obtain ⟨hR,hFine,hΛs,hInc⟩:=actual_H4_literal_matched_sewn_half_actual A M R U C₀ C₁ L₀ L₁ Z s Lt D k l
    hBase hIdx hNew hOld hβ Γ Λ hΓ hRet'
    (fun r hr=>by rw [hBaseEq];exact hΛ r hr)
    (fun r=>hWt (hΓW r)) (fun r=>hW0 (hΛW r))
    (fun r=>hEmbT (hΓW r)) (fun r=>hEmb0 (hΛW r))
  exact ⟨Γ,Λ,⟨hNew,hNewOut⟩,hOld,hR,hFine,hΛs,hInc,hW',hV,hΓi,hΛi⟩

end GeneralMultibrot.ActualALMeasuredSelection
