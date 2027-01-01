/- At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4LagSpecific
public import GeneralMultibrot.ActualDLH4ActualPhaseSewnReferenceHalf
public import GeneralMultibrot.ActualB13H4SelectedNewestFatRoots
public import GeneralMultibrot.ActualB13H4SelectedReferenceInputs
public import GeneralMultibrot.ActualB13H4ArbitraryLagEmbeddedInclusion
public import GeneralMultibrot.ActualDLH4NativeMeasuredCenter
public import GeneralMultibrot.ActualB13H4CommonFineArcFromProperSquares
public import GeneralMultibrot.ActualB13H4LagH1UnorderedStarPair
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
public import GeneralMultibrot.ActualB13H4SameSheetProperSlide
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ParameterRaysCore
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
local notation "b₀" => Sel.selection.a k
local notation "P₀" => Tst.S.S.P
local notation "h₀" => Tst.S.S.h
local notation "Q₀" => Sel.Rel.marked.B.S.P
local notation "k₀" => Sel.Rel.marked.B.S.h
local notation "Fret" => Tst.S.R.G
local notation "Inc" => GeneralMultibrot.ActualNestedFilledEndInclusion.NestedInclusion.G (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _))
local notation "Xf" => actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S

variable (L:ActualH4LagSpecific Sel s ht Tst Gap)
variable (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R)
local notation "B" => Sel.A.time.A 0
local notation "Bt" => Sel.A.time.A (s*p)
local notation "w" => Sel.selection.H1.J.D₀.emb (Sel.A.support.J.symm Sel.selection.x.val)
local notation "zc" => GeneralMultibrot.ActualALMeasuredSelection.FixedClassSheetRegistry.z (Tst.At.fixed L.v) L.sheet
local notation "knear" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "kfar" => Sel.selection.selected.Ref.ref.Dmod.arc.f

/-- A physical Fat half and its actual target half on TWO fixed
sewn charts. The center values are literally the earlier selected
sheet center and old star center. Keep physical paths to form
the actual H4 native rings, not just their homotopy classes. -/
structure ActualH4LagFatHalf
    (phase:Fin p)(u:Fin Tst.S.P.m)
    (kabs:Fin (towerPeriod 1 T.q (j+i+2))) where
  phaseExact:kabs.val=(Sel.Rel.packet.r phase).val
  BaseEq:relativeCoarsePhysical Sel.A Sel.Rel phase=actualFlower (X.G (j+i+1)).R.L kabs
  inflated:relativeCoarsePhysical Sel.A Sel.Rel phase⊆Tst.S.P.D u
  index:Tst.S.P.index u=phase
  Γ:Path ((F.C kabs).H.symm ((F.fat kabs).V (s+1)).x) ((F.C kabs).H.symm F.β)
  Λ:Path ((F.C kabs).H.symm ((F.fat kabs).V 1).x) ((F.C kabs).H.symm F.β)
  Γstart:(F.C kabs).H.symm ((F.fat kabs).V (s+1)).x∈
    Tst.S.P.D u \ relativeCoarsePhysical Sel.A Sel.Rel phase
  Λstart:(F.C kabs).H.symm ((F.fat kabs).V 1).x∈relativeCoarsePhysical Sel.A Sel.Rel phase
  Γsewn:Path ((Bt).H ((F.C kabs).H.symm ((F.fat kabs).V (s+1)).x)) zc
  Λsewn:Path ((B).H ((F.C kabs).H.symm ((F.fat kabs).V 1).x)) w
  Γsew:∀r:I,Γsewn r=(Bt).H (Γ r)
  Λsew:∀r:I,Λsewn r=(B).H (Λ r)
  ret:∀r:I,Fret (Γsewn r)=Λsewn r
  source:∀r:I,0<r→Γsewn r∈Xf
  target:∀r∈Ioo (0:I) 1,Λsewn r∈
    ((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
      (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample phase)))\((B).H ''relativeCoarsePhysical Sel.A Sel.Rel phase)
  inc:∀r∈Ioo (0:I) 1,Inc (Γsewn r)∈
    ((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
      (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample phase)))\((B).H ''relativeCoarsePhysical Sel.A Sel.Rel phase)
  mat:Set ℂ
  matInT:mat⊆(Bt).V
  matIn0:mat⊆(B).V
  matPath:∀r:I,0<r→Γ r∈mat∧Λ r∈mat
  Γreg:∀r:I,0<r→Γ r∈(F.C kabs).H.symm ''((F.fat kabs).V 1).reg
  Λreg:∀r:I,0<r→Λ r∈(F.C kabs).H.symm ''((F.fat kabs).V 1).reg
  Γinj:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)
  Λinj:InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)

theorem actual_H4_lag_specific_sewn_fat_center
    (kabs:Fin (towerPeriod 1 T.q (j+i+2)))
    (hFat:Sel.A.support.J.symm (R).x.val=(F.C kabs).H.symm F.β)
    (hC0:(F.C kabs).K⊆(X.G j).K 0):
    (Bt).H ((F.C kabs).H.symm F.β)=zc∧(B).H ((F.C kabs).H.symm F.β)=w:=by
  classical
  let z:= (F.C kabs).H.symm F.β
  have hm:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
  have hzK:z∈(F.C kabs).K:=by
    obtain ⟨u,hu,he⟩:=((F.C kabs).Himg.symm ▸ hm : F.β∈(F.C kabs).H ''(F.C kabs).K)
    dsimp only [z]
    rw[←he,(F.C kabs).H.symm_apply_apply];exact hu
  have hz0:z∈(X.G j).K 0:=hC0 hzK
  have hzt:z∈(X.G j).K (s*p):=(X.G j).nested_caps (Nat.zero_le _) hz0
  have hΦ0:(B).H z∈(R).H1.L₀.O Sel.A:=(R).H1.L₀.cap ((B).HC ▸ mem_image_of_mem _ hz0)
  have hΦt:(Bt).H z∈L.Lt.O Sel.A:=L.Lt.cap ((Bt).HC ▸ mem_image_of_mem _ hzt)
  have hzD:z∈lagPhysicalDisk Sel.A 0:=by
    have h:=(R).H1.L₀.bij.mapsTo hΦ0
    have he : (B).Q ((B).H z) = z := (B).QH ((B).KV hz0)
    rwa [he] at h
  have hD : Sel.A.support.J.symm (R).x.val ∈ lagPhysicalDisk Sel.A 0 := by
    rw [hFat]
    exact hzD
  have hwO:w∈(R).H1.L₀.O Sel.A:=by
    rw[←(R).H1.J.D₀.target]
    exact (R).H1.J.D₀.emb.map_source ((R).H1.J.D₀.source.symm ▸ hD)
  have hw:(B).H z=w:=(R).H1.L₀.bij.injOn hΦ0 hwO
    (((B).QH ((B).KV hz0)).trans (by rw[(R).H1.J.D₀.rel _ hD];exact hFat.symm))
  have hg:=((Tst.At.fixed L.v).geometry L.sheet)
  have hzX:zc∈Xf:=by
    have hh:=connectedComponentIn_subset _ _ ((Set.ext_iff.mp hg.2.2.1 _).mp hg.1)
    exact hh.1
  have hzRet:Fret zc=w:=by simpa only[L.refX] using hg.2.1
  have hzLt:zc∈L.Lt.O Sel.A:=by
    have hR:=actual_AL_lag_embedded_return_exact_at Sel.A («k»:=0) (s:=s*p) («l»:=s*p)
      (Nat.zero_add _).symm L.Lt (R).H1.L₀ Tst.S.R
    rw [←hR.1]
    refine ⟨hzX.1, ?_⟩
    change Fret zc ∈ (R).H1.L₀.O Sel.A
    rw [hzRet]
    exact hwO
  have hzQ:(Bt).Q zc=z:=by
    apply Sel.A.support.J.injective
    change Sel.A.support.J ((Bt).Q zc)=Sel.A.support.J z
    exact L.center.symm.trans ((Sel.A.support.J.apply_symm_apply _).symm.trans (congrArg Sel.A.support.J hFat))
  exact ⟨L.Lt.bij.injOn hΦt hzLt (((Bt).QH ((Bt).KV hzt)).trans hzQ.symm),hw⟩

theorem actual_H4_lag_specific_fat_half
    (hc:c∈RepellingInfinite d)(hs:0<s)
    (phase:Fin p)(u:Fin Tst.S.P.m)(kabs:Fin (towerPeriod 1 T.q (j+i+2)))
    (hk:kabs.val=(Sel.Rel.packet.r phase).val)
    (hBaseEq:relativeCoarsePhysical Sel.A Sel.Rel phase=actualFlower (X.G (j+i+1)).R.L kabs)
    (hBase:relativeCoarsePhysical Sel.A Sel.Rel phase⊆Tst.S.P.D u)(hIdx:Tst.S.P.index u=phase)
    (hx:(R).x.val=(criticalIter d Sel.A.support.a)^[phase.val] (Sel.Rel.Z i).cell.y)
    (hFat:Sel.A.support.J.symm (R).x.val=(F.C kabs).H.symm F.β)
    (hFr:(R).x.val∈frontier (cell d hd Sel.A.support.a (Sel.Rel.Z i).X (lagModelHeight Sel.A)
      ((Sel.Rel.Z i).cell.sample phase)))
    {W:Set ℂ}(hW:IsOpen W)(hCW:(F.C kabs).K⊆W)(hC0:(F.C kabs).K⊆(X.G j).K 0)
    (hWt:W⊆(Bt).V)(hW0:W⊆(B).V)
    (hEmbT:MapsTo (Bt).H W (L.Lt.O Sel.A))(hEmb0:MapsTo (B).H W ((R).H1.L₀.O Sel.A)):
    ∃H:ActualH4LagFatHalf Sel s ht Tst Gap L F phase u kabs,H.mat=W:=by
  classical
  obtain ⟨Γ,Λ,hΓ0,hΛ0,hRet,hFine,hOld,hInc,hW',hReg,hΓinj,hΛinj⟩:=
    actual_H4_actual_phase_sewn_reference_half Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J hc (X.G (j+i)) (X.G (j+i+1)) F s hs L.Lt Tst.S
      phase kabs hk hBaseEq u hBase hIdx hx hFat hFr hW hCW hC0 hWt hW0 hEmbT hEmb0
  obtain ⟨hz,wz⟩:=actual_H4_lag_specific_sewn_fat_center Sel s ht Tst Gap L F kabs hFat hC0
  let Γs:Path ((Bt).H ((F.C kabs).H.symm ((F.fat kabs).V (s+1)).x)) zc:=
    ⟨⟨(Bt).H∘Γ,(Bt).H.continuous.comp Γ.continuous⟩,by simp only [ContinuousMap.coe_mk, Function.comp_apply, Γ.source],
      by simp only [ContinuousMap.coe_mk, Function.comp_apply, Γ.target, hz]⟩
  let Λs:Path ((B).H ((F.C kabs).H.symm ((F.fat kabs).V 1).x)) w:=
    ⟨⟨(B).H∘Λ,(B).H.continuous.comp Λ.continuous⟩,by simp only [ContinuousMap.coe_mk, Function.comp_apply, Λ.source],
      by simp only [ContinuousMap.coe_mk, Function.comp_apply, Λ.target, wz]⟩
  have hCenterX:zc∈Xf:=by
    have hg:=((Tst.At.fixed L.v).geometry L.sheet)
    exact (connectedComponentIn_subset _ _ ((Set.ext_iff.mp hg.2.2.1 _).mp hg.1)).1
  have hSource:∀r:I,0<r→Γs r∈Xf:=by
    intro r hr
    by_cases h:r=1
    · rw[h,Γs.target];exact hCenterX
    · exact hFine r ⟨hr,lt_of_le_of_ne r.property.2 h⟩
  exact ⟨⟨hk,hBaseEq,hBase,hIdx,Γ,Λ,hΓ0,hΛ0,Γs,Λs,fun _=>rfl,fun _=>rfl,
      hRet,hSource,hOld,hInc,W,hWt,hW0,hW',fun r hr=>(hReg r hr).1,fun r hr=>(hReg r hr).2,hΓinj,hΛinj⟩,rfl⟩

/-- One literal Fat near/far phase pair at both tested depths. -/
structure ActualH4FatRootData where
  near:Fin (towerPeriod 1 T.q (j+i+2))
  far:Fin (towerPeriod 1 T.q (j+i+2))
  nearIndex:near.val=(Sel.Rel.packet.r knear).val
  farIndex:far.val=(Sel.Rel.packet.r kfar).val
  nearRoot:(R).x.val=(criticalIter d Sel.A.support.a)^[(knear).val] (Sel.Rel.Z i).cell.y
  farRoot:(R).x.val=(criticalIter d Sel.A.support.a)^[(kfar).val] (Sel.Rel.Z i).cell.y
  nearFat:Sel.A.support.J.symm (R).x.val=(F.C near).H.symm F.β
  farFat:Sel.A.support.J.symm (R).x.val=(F.C far).H.symm F.β

theorem actual_H4_fat_root_data_exists (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d):
    Nonempty (ActualH4FatRootData Sel F):=by
  obtain ⟨kn,kf,hkn,hkf,hn,hf,hN,hF⟩:=actual_H4_selected_record_both_fat_phase_roots Sel hED hc F
  exact ⟨⟨kn,kf,by simpa only [(R).selected.Ref.ref.modE] using hkn,
    by simpa only [(R).selected.Ref.ref.modF] using hkf,by simpa only [(R).selected.Ref.ref.modE] using hn,
    by simpa only [(R).selected.Ref.ref.modF] using hf,hN,hF⟩⟩

variable (Droot:ActualH4FatRootData Sel F)

/-- The two literal physical half paths and their source/target
sewings from the same selected native stage data and same Fat. -/
structure ActualH4LagFatPair where
  near:ActualH4LagFatHalf Sel s ht Tst Gap L F knear L.lo Droot.near
  far:ActualH4LagFatHalf Sel s ht Tst Gap L F kfar L.hi Droot.far

theorem actual_H4_lag_fat_pair_from_material_neighborhood
    (hc:c∈RepellingInfinite d)(hs:0<s)(hNon:(TL).Nonempty)
    {W:Set ℂ}(hW:IsOpen W)
    (hCW:(F.C Droot.near).K∪(F.C Droot.far).K⊆W)
    (hC0:(F.C Droot.near).K∪(F.C Droot.far).K⊆(X.G j).K 0)
    (hWt:W⊆(Bt).V)(hW0:W⊆(B).V)
    (hEmbT:MapsTo (Bt).H W (L.Lt.O Sel.A))(hEmb0:MapsTo (B).H W ((R).H1.L₀.O Sel.A)):
    ∃P:ActualH4LagFatPair Sel s ht Tst Gap L F Droot,P.near.mat=W∧P.far.mat=W:=by
  classical
  let Gn:=X.G (j+i+1)
  have hPhase(idx:Fin p)(u:Fin (towerPeriod 1 T.q (j+i+2)))(hu:u.val=(Sel.Rel.packet.r idx).val):
      relativeCoarsePhysical Sel.A Sel.Rel idx=actualFlower Gn.R.L u:=by
    obtain ⟨v,hv,hEq⟩:=actual_DL_relative_selected_stage_flower Sel.A Sel.Rel Gn idx
    have he:v=u:=Fin.ext (hv.trans hu.symm)
    exact he ▸ hEq
  obtain ⟨lo,hi,hSub₀,hSub₁,hIdx₀,hIdx₁,hPick⟩:=actual_selected_record_primary_fine_gaps Sel (s*p) ht Tst Gap
  obtain ⟨x,hx⟩:=hNon
  let x₀:TL:=⟨x,hx⟩
  have hLo:L.lo=lo:=(L.labels x₀).1.symm.trans (hPick x₀).1
  have hHi:L.hi=hi:=(L.labels x₀).2.symm.trans (hPick x₀).2.1
  have hIdxN:Tst.S.P.index L.lo=knear:=by
    rw[hLo]
    apply Fin.ext
    rw[hIdx₀,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (knear).isLt]
  have hIdxF:Tst.S.P.index L.hi=kfar:=by
    rw[hHi]
    apply Fin.ext
    rw[hIdx₁,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (kfar).isLt]
  let Ref:=L.canonicalRef Sel s ht Tst Gap
  obtain ⟨r₀,hr₀⟩:=Ref.host0
  obtain ⟨r₁,hr₁⟩:=Ref.host1
  have hFr₀:(R).x.val∈frontier (cell d hd Sel.A.support.a (Sel.Rel.Z i).X (lagModelHeight Sel.A)
      ((Sel.Rel.Z i).cell.sample knear)):=by
    have h:Ref.x.val∈frontier (cell d hd Sel.A.support.a (Sel.Rel.Z i).X (lagModelHeight Sel.A)
      ((Sel.Rel.Z i).cell.sample Ref.near)):=hr₀ ▸ (((R).H1.C Ref.near).b r₀).2.2
    simpa only [Ref, L.canonicalRef_x Sel s ht Tst Gap,L.canonicalRef_near Sel s ht Tst Gap] using h
  have hFr₁:(R).x.val∈frontier (cell d hd Sel.A.support.a (Sel.Rel.Z i).X (lagModelHeight Sel.A)
      ((Sel.Rel.Z i).cell.sample kfar)):=by
    have h:Ref.x.val∈frontier (cell d hd Sel.A.support.a (Sel.Rel.Z i).X (lagModelHeight Sel.A)
      ((Sel.Rel.Z i).cell.sample Ref.far)):=hr₁ ▸ (((R).H1.C Ref.far).b r₁).2.2
    simpa only [Ref, L.canonicalRef_x Sel s ht Tst Gap,L.canonicalRef_far Sel s ht Tst Gap] using h
  obtain ⟨HN,hNmat⟩:=actual_H4_lag_specific_fat_half Sel s ht Tst Gap L F hc hs knear L.lo Droot.near
    Droot.nearIndex (hPhase _ _ Droot.nearIndex) (hLo.symm ▸ hSub₀) hIdxN Droot.nearRoot Droot.nearFat hFr₀
    hW (subset_union_left.trans hCW) (subset_union_left.trans hC0) hWt hW0 hEmbT hEmb0
  obtain ⟨HF,hFmat⟩:=actual_H4_lag_specific_fat_half Sel s ht Tst Gap L F hc hs kfar L.hi Droot.far
    Droot.farIndex (hPhase _ _ Droot.farIndex) (hHi.symm ▸ hSub₁) hIdxF Droot.farRoot Droot.farFat hFr₁
    hW (subset_union_right.trans hCW) (subset_union_right.trans hC0) hWt hW0 hEmbT hEmb0
  exact ⟨⟨HN,HF⟩,hNmat,hFmat⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
