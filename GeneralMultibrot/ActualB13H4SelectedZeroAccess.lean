/- A zero-split access for the same selected earlier raw leaf and the
already fixed coherent double-sewn palette. This is a source-level
repair; it adds no assumptions. Pending kernel elaboration. -/
module
public import GeneralMultibrot.ActualB13H4NamedPrefixAfterRawDecision
public import GeneralMultibrot.ActualB13H4SelectedDomainExclusions
public import GeneralMultibrot.ActualALSelectedRawPhysicalPrefix
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualDLH4RawZeroLaggedMiddleAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
attribute [local instance] selectedPeriodNonzero
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
local notation "a" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel

theorem actual_H4_selected_zero_access_on_chosen_palette
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    {V L Ephys B:Set ℂ}
    {Y:Set ℂ}(Aprev:FilledEnd Y B)
    (Pal:CoherentDoubleSewnPalette (Sel.A.time.A t) Aprev V L)
    (hBE:Kb a⊆Ephys)(hEB:Ephys⊆B)
    (RetL:Set ℝ)(hRet:RetL⊆TL)(x:RetL)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩)
    (hZero:Gap.st.1=0)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{h':κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YC N' Q h')
    (α:Arc P h)(β:Arc Q h'){F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P α.e) (Q β.e) F (h α.e) (h' β.e))
    (MR:MarkedFlower HT β)
    (hx:x.val∈Ioo 0 (MR.R.W-2))
    (hBase:∀w∈FoliatedRectangleFlow.Bx (MR.R.W-2),(R).D.q k w=Q β.e (MR.R.Φ (w+1)))
    (hYS:YS⊆(Sel.A.time.A t).D\(Sel.A.time.A t).H ''Ephys)
    (MidRaw:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      LiteralLaggedMiddle (N:=N) (YS:=YS)
        (v:=fun v:ℝ=>actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
          (Set.projIcc 0 1 zero_le_one v))
        C₁ MR (Gap.st.1:ℝ))

:
    ∃z∈Kb a,z∈Ephys∧∃r₀∈Ipar,∃q:ℂ,∃Γ:Path (Aprev.H z) q,
      (∀u:I,Γ u∈Aprev.H '' Aprev.V)∧
      (∀u:I,0<u→Γ u∈Aprev.D\(Aprev.H ''Ephys))∧
      (∀u∈Ipar,Aprev.Q (Γ.extend u)=(Sel.A.time.A t).Q (P α.e ((actualProperPath MidRaw.β).extend (r₀*u))))∧
      (∀u∈Ipar,Aprev.Q (Γ.extend u)=(Sel.A.time.A 0).Q (Q β.e (MR.R.Φ (linePt x.val (r₀*u*MidRaw.t)+1)))):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  let ell:(R).Good:=⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩
  let v:=actualSelectedDepthPath Sel.A ht ((R).Leaf ell).γ ((R).Leaf ell).γmem
  obtain ⟨_,hv,hproj,z,hz,w,hw,h0,h1⟩:=
    actual_AL_raw_selected_earlier_leaf Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf ell (R).rectEq
      (actual_selected_record_whole_reserve Sel) a (R).selected.Ref.ref.Dmod.arc.f
      (R).selected.Ref.near (R).selected.Ref.far
  have hBK:B⊆(X.G j).K t:=fun z hz=>Pal.oldCap.symm ▸ (Pal.earlierSub hz).1
  have hZ:(Gap.st.1:ℝ)=0:=by
    simpa using congrArg (fun v:I=>(v:ℝ)) hZero
  obtain ⟨Mid,hβ,hMidT⟩:=
    actual_H4_reindex_raw_middle_literal (N:=N) C₁ MR
      (v':=v∘Set.projIcc 0 1 zero_le_one) (s':=0) rfl hZ.symm MidRaw
  have hProj:∀u∈Ipar,(Sel.A.time.incAt 0 t (Nat.zero_le _)).G
      (v (Set.projIcc 0 1 zero_le_one u))=Q β.e (MR.R.Φ (linePt x.val u+1)):=by
    intro u hu
    let τ:I:=⟨u,hu.1.le,hu.2.le⟩
    rw[show Set.projIcc 0 1 zero_le_one u=τ from projIcc_of_mem _ τ.property]
    exact (hproj τ ⟨hu.1,hu.2⟩).trans
      (hBase _ (GeneralMultibrot.CanonicalQuadCore.bx_pt hx hu))
  have hzE:z∈Ephys:=hBE hz
  obtain ⟨r₀,hr₀,q,Γ,hEmb,hOff,hNew,hOld⟩:=
    actual_H4_raw_zero_lagged_middle_access
      (Sel.A.time.A t) (Sel.A.time.A 0) (Sel.A.time.incAt 0 t (Nat.zero_le _))
      Aprev (actual_depth_exterior_disjoint (G:=X.G j) (V:={z:ℂ|greenPotential d c z<1}) t)
      (hEB.trans hBK) hEB hBE v hv hz h0 HS HT α β C₁ MR hx hYS Mid hProj
  refine ⟨z,hz,hzE,r₀,hr₀,q,Γ,hEmb,hOff,?_,?_⟩
  · rw [hβ] at hNew
    exact hNew
  · simpa only [hMidT] using hOld

end GeneralMultibrot.ActualNormalizedFilledEnd
