/-  At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4ActualCommonFineArcFromSelectedReference
public import GeneralMultibrot.ActualB13H4ArbitraryLagEmbeddedInclusion
public import GeneralMultibrot.ActualDLH4NativeMeasuredCenter
public import GeneralMultibrot.ActualB13H4CommonFineArcFromProperSquares
public import GeneralMultibrot.ActualB13H4LagH1UnorderedStarPair
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
public import GeneralMultibrot.ActualB13H4SameSheetProperSlide
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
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
open GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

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

theorem actual_H4_common_selected_star_center_pin
    (s:ℕ)(ht:s*p≤l)
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s)
    (Lt:LagEmbeddedDisk Sel.A (s*p))
    (v:Tst.At.Used)(e:Fin (d^(s*p)))(hk:v.val.val=k)
    (hz:(R).x.val=(Sel.A.support.J∘(Sel.A.time.A (s*p)).Q) ((Tst.At.fixed v).z e))
    (a:Arc Tst.S.S.P Tst.S.S.h)
    (C:MarkedCoverIso (Tst.S.S.P a.e) (Sel.Rel.marked.B.S.P ((R).a k).e) Tst.S.R.G
      (Tst.S.S.h a.e) (Sel.Rel.marked.B.S.h ((R).a k).e))
    (β:C(I,ℂ))
    (hβW:∀r∈Ioo (0:I) 1,β r∈(Tst.At.fixed v).W e)
    (hβG:∀r:I,Tst.S.R.G (β r)=(Tst.At.ref v).ξs r)
    (ζ:ProperIdealPath (Sel.Rel.marked.B.S.h ((R).a k).e) 0 (Sel.Rel.marked.B.S.h ((R).a k).e) univ ((R).a k).J)
    (hζ:∀r∈Ioo (0:I) 1,Sel.Rel.marked.B.S.P ((R).a k).e (ζ.path r)=Tst.S.R.G (β r))
    (βa:ProperIdealPath (Tst.S.S.h a.e) 0 (Tst.S.S.h a.e) univ a.J)
    (hRet:∀r∈Ioo (0:I) 1,C.T (βa.path r)=ζ.path r)
    (hPhys:∀r∈Ioo (0:I) 1,Tst.S.S.P a.e (βa.path r)=β r):
    let Ref:=Tst.At.ref v
    let Δ:=actualStarDisk (Sel.Rel.Z i).cell (R).H1.C Ref.x
    let Ω:=(R).H1.J.D₀.emb '' (Sel.A.support.J.symm '' Δ)
    let w:=(R).H1.J.D₀.emb (Sel.A.support.J.symm Ref.x.val)
    let z:=(Tst.At.fixed v).z e
    ∃Lstar:ℂ→ℂ,DifferentiableOn ℂ Lstar Ω∧
      MapsTo Lstar Ω (CanonicalQuadCore.S (Sel.Rel.marked.B.S.h ((R).a k).e))∧
      (∀x∈Ω,Sel.Rel.marked.B.S.P ((R).a k).e (Lstar x)=x)∧
      (∀r∈Ioo (0:I) 1,Lstar ((Tst.At.ref v).ξs r)=ζ.path r)∧
      Tst.S.S.P a.e (C.R (Lstar w))=z∧
      (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G z=w:=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro Ref Δ Ω w z
  let b:=(R).a k
  let P:=Tst.S.S.P
  let Q:=Sel.Rel.marked.B.S.P
  let B:=Sel.A.time.A 0
  let Bt:=Sel.A.time.A (s*p)
  let J₀:=Sel.A.support.J
  let W:=(Tst.At.fixed v).W e
  obtain ⟨hΩo,hΩs,hΩb,hwΩ,hΩL,hΩY,D,u,hu,huEq⟩:=
    actual_AL_lag_H1_physical_star_chart Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.C Ref.x Ref.ξm Ref.ξs Ref.star Ref.embed
  have hΩm:Ω⊆physicalDomain B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx):=by
    rw[actual_AL_lag_H1_target_domain_eq Sel.A Sel.Rel]
    exact hΩY
  let r₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have hr₀:r₀∈Ioo (0:I) 1:=by
    change (0:ℝ) < 1/2 ∧ 1/2 < (1:ℝ)
    norm_num
  let x₀:=Ref.ξs r₀
  have hξ(r:I)(hr:r∈Ioo (0:I) 1):Ref.ξs r∈Ω:=by
    rw[Ref.embed r hr]
    exact mem_image_of_mem _ (mem_image_of_mem _ (Ref.star r hr))
  have hx₀:x₀∈Ω:=hξ r₀ hr₀
  obtain ⟨L,Ld,Lm,Le,La⟩:=(Sel.Rel.marked.B.S.S.af b.e).lift (ball (0:ℂ) 1)
    isOpen_ball (convex_ball _ _) D.φ D.φd (fun x hx=>hΩm (D.φb.mapsTo hx))
    (D.ψ x₀) (D.ψb.mapsTo hx₀) (ζ.path r₀) (ζ.interior r₀ hr₀)
    (((hζ _ hr₀).trans (hβG r₀)).trans (D.left _ hx₀).symm)
  let Lstar:=L∘D.ψ
  have Lsd:DifferentiableOn ℂ Lstar Ω:=Ld.comp D.ψd D.ψb.mapsTo
  have Lsm:MapsTo Lstar Ω (CanonicalQuadCore.S (Sel.Rel.marked.B.S.h b.e)):=Lm.comp D.ψb.mapsTo
  have Lse(x:ℂ)(hx:x∈Ω):Q b.e (Lstar x)=x:=(Le _ (D.ψb.mapsTo hx)).trans (D.left _ hx)
  have hLs:∀r∈Ioo (0:I) 1,Lstar (Ref.ξs r)=ζ.path r:=by
    refine (Sel.Rel.marked.B.S.S.af b.e).uniq isPreconnected_Ioo
      (Lsd.continuousOn.comp Ref.ξs.continuous.continuousOn hξ) ζ.path.continuous.continuousOn
      (Lsm.comp hξ) (fun r hr=>?_ ) hr₀ La
    exact (Lse _ (hξ r hr)).trans ((hζ r hr).trans (hβG r)).symm
  have hGeom:=(Tst.At.fixed v).geometry e
  have hW:W=connectedComponentIn (actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S∩Tst.S.R.G⁻¹'Ω) z:=hGeom.2.2.1
  have hAt:P a.e (C.R (Lstar x₀))∈W:=by
    dsimp only [x₀, P]
    rw[hLs _ hr₀,←hRet _ hr₀,C.RT _ (βa.interior _ hr₀),hPhys _ hr₀]
    exact hβW _ hr₀
  have hPin:P a.e (C.R (Lstar w))=z:=by
    simpa using actual_H4_rebased_selected_star_center Tst.S.S.S Sel.Rel.marked.B.S.S a b C
      hΩs.isPathConnected.isConnected.isPreconnected Lsd.continuousOn Lsm Lse (0:ℤ) hx₀ hwΩ hW
      (by simpa using hAt) hGeom.2.2.2.1
  have hzS:z∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S∩Tst.S.R.G⁻¹'Ω:=
    connectedComponentIn_subset _ z ((Set.ext_iff.mp hW z).mp hGeom.1)
  have hzLt:z∈Lt.O Sel.A:=by
    have hReturn:=actual_AL_lag_embedded_return_exact_at Sel.A («k»:=0) (s:=s*p) («l»:=s*p)
      (Nat.zero_add _).symm Lt (R).H1.L₀ Tst.S.R
    rw [←hReturn.1]
    exact ⟨hzS.1.1,hΩL hzS.2⟩
  have hIncO:=(actual_H4_arbitrary_lag_embedded_inclusion Sel.A (s*p) (R).H1.L₀ Lt).1 hzLt
  have hFix:((criticalIter d Sel.A.support.a)^[s*p]) (R).x.val=(R).x.val:=by
    have hP:((criticalIter d Sel.A.support.a)^[p]) (R).x.val=(R).x.val:=((Sel.Rel.Z i).cell.oldFullReturn _ (R).x.property).1
    have hA:∀v:ℕ,(((criticalIter d Sel.A.support.a)^[p])^[v]) (R).x.val=(R).x.val:=by
      intro v
      induction v with
      | zero=>rfl
      | succ v ih=>rw[iterate_succ_apply',ih,hP]
    rw[Nat.mul_comm,iterate_mul,hA]
  have hRefx:Ref.x.val=(R).x.val:=by
    have h:=hGeom.2.2.2.2.2
    rw[←hz,hFix] at h
    exact h.symm
  have hQw:B.Q w=J₀.symm Ref.x.val:=by
    have hIn:J₀.symm Ref.x.val∈lagPhysicalDisk Sel.A 0:=by
      have hx:= (actual_AL_lag_H1_model_star_in_disk Sel.A Sel.Rel (R).H1.C Ref.x).2
        (actual_AL_lag_H1_model_star_in_disk Sel.A Sel.Rel (R).H1.C Ref.x).1
      change J₀ (J₀.symm Ref.x.val)∈lagModelDisk Sel.A 0
      rwa[J₀.apply_symm_apply]
    exact (R).H1.J.D₀.rel _ hIn
  have hQz:Bt.Q z=J₀.symm Ref.x.val:=by
    apply J₀.injective
    change J₀ (Bt.Q z)=J₀ (J₀.symm Ref.x.val)
    rw[J₀.apply_symm_apply,hRefx]
    exact hz.symm
  have hInc:(Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G z=w:=
    (R).H1.L₀.bij.injOn hIncO (hΩL hwΩ)
      (((Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).rel _ hzS.1.1).trans (hQz.trans hQw.symm))
  exact ⟨Lstar,Lsd,Lsm,Lse,hLs,hPin,hInc⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
