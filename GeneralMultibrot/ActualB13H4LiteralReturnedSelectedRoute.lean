/-  At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13SelectedRecordPrimaryFineGap
public import GeneralMultibrot.ActualB13H4LagH1UnorderedStarPair
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
public import GeneralMultibrot.ActualB13H4SameSheetProperSlide
public import GeneralMultibrot.ParameterRaysCore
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
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local instance literalReturnedSelectedRoutePeriodNonzero : NeZero (towerPeriod 1 Sel.T'.relative (i+1)) :=
  ⟨by have := Sel.hp; omega⟩
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_literal_returned_selected_route
    (s:ℕ)(ht:s*p≤l)
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩)
    (hNo:∀x:TL,(k,x.val)∉Tst.Test.corner):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let a:=(R).a k
    ∀x:TL,∃v:Tst.At.Used,∃e:Fin (d^(s*p)),v.val.val=k∧
      (R).x.val=(Sel.A.support.J∘(Sel.A.time.A (s*p)).Q) ((Tst.At.fixed v).z e)∧
      ∃β:C(I,ℂ),(∀r,β r∈(Sel.A.time.A (s*p)).D)∧
        β 0∈actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S (Gap x).lo∧
        β 1∈actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S (Gap x).hi∧
        (∀r∈Ioo (0:I) 1,β r∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S)∧
        (∀r∈Ioo (0:I) 1,β r∈(Tst.At.fixed v).W e)∧
        (∀r:I,Tst.S.R.G (β r)=(Tst.At.ref v).ξs r)∧
        (∀r:↥(Ioo (0:ℝ) 1),β ⟨r.val,r.property.1.le,r.property.2.le⟩=((Tst.At.fixed v).βstar e r:ℂ))∧
        (∃H:I×↥(Ioo (0:ℝ) 1)→actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S,
          IsProperMap H∧(∀r:↥(Ioo (0:ℝ) 1),(H (0,r):ℂ)=
            (literalGap (actualSelectedDepthPath Sel.A ht
              ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
              ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st)
                ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
          ∀r:↥(Ioo (0:ℝ) 1),(H (1,r):ℂ)=β ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
      ∃α:ProperIdealPath (Sel.Rel.marked.B.S.h a.e) 0 (Sel.Rel.marked.B.S.h a.e) univ a.J,
      ∀r∈Ioo (0:I) 1,Sel.Rel.marked.B.S.P a.e (α.path r)=
        Tst.S.R.G ((literalGap (actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st) r):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro a x
  let ℓ:(R).Good:=⟨(k,x.val),((R).selected.sub x.property).1.1⟩
  let st:=(Gap x).st
  let γ:=actualSelectedDepthPath Sel.A ht ((R).Leaf ℓ).γ ((R).Leaf ℓ).γmem
  let Ref:=(R).selected.Ref.ref
  let e₀:=Ref.Dmod.arc.e
  let f₀:=Ref.Dmod.arc.f
  obtain ⟨il,ih,hSub₀,hSub₁,hPhase₀,hPhase₁,hPrimary⟩:=
    actual_selected_record_primary_fine_gaps Sel (s*p) ht Tst Gap
  have hr₀:Tst.S.P.index il=e₀:=by
    apply Fin.ext
    rw[hPhase₀,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp [Nat.add_mod]
    exact Nat.mod_eq_of_lt e₀.isLt
  have hr₁:Tst.S.P.index ih=f₀:=by
    apply Fin.ext
    rw[hPhase₁,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp [Nat.add_mod]
    exact Nat.mod_eq_of_lt f₀.isLt
  have hAt:=Tst.At.pathEq ℓ
  have hst:st∈actualContactGaps ((Tst.At.γ ℓ.val)⁻¹'
      (⋃q:Fin Tst.S.P.m,actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S q)):=hAt.symm ▸ (Gap x).contact
  have hNC:ℓ.val∉cornerBadOriented (X:=actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S)
      (F:=Tst.S.R.G) (R).a (R).D (R).Mrect (R).Wset Tst.initial.Lift (R).Good Tst.At.Reg0:=by
    rw[←Tst.cornerEq];exact hNo x
  have hLink:=Tst.Tag.jointRoute ℓ.val ⟨ℓ.property,hNC⟩ st hst
  rw[(Gap x).tag] at hLink
  obtain ⟨hg,hs,v,hRoute⟩:=hLink
  let Name:DepthGapIndex Sel.A Sel.Rel Sel.P Sel.Z Sel.B (R).D (s*p) ht (R).initial (R).returns Tst.S (R).Good (R).Leaf:=
    ⟨ℓ,⟨st,hs⟩⟩
  let Ch:=Tst.At.Choice Name
  have hFix:((criticalIter d Sel.A.support.a)^[s*p]) (R).x.val=(R).x.val:=by
    have hP:((criticalIter d Sel.A.support.a)^[p]) (R).x.val=(R).x.val:=((Sel.Rel.Z i).cell.oldFullReturn _ (R).x.property).1
    have hA:∀v:ℕ,(((criticalIter d Sel.A.support.a)^[p])^[v]) (R).x.val=(R).x.val:=by
      intro v
      induction v with
      | zero=>rfl
      | succ v ih=>rw[iterate_succ_apply',ih,hP]
    rw[Nat.mul_comm,iterate_mul,hA]
  cases hChoice:Ch.kind with
  | inl P0=>
    have hc:=hChoice
    dsimp[Ch,Name] at hc
    simp only [hc] at hRoute
  | inr Q0=>
    have hc:=hChoice
    dsimp[Ch,Name] at hc
    simp only [hc] at hRoute
    let Q:=Q0.2
    obtain ⟨hInW,hSameKey,Rt,hz,hCenter,hRegion,hRef,hBeta,u,hud,hum,hRel,x₀,y₀,hx₀,hy₀,hxlim,hylim,hPath⟩:=hRoute
    have hK:Q.k=v.val.val:=congrArg Subtype.val hSameKey
    have hX:(Tst.At.ref v).x=(R).x:=by
      apply Subtype.ext
      have h:=((Tst.At.fixed v).geometry Rt.sheet).2.2.2.2.2
      rw[←hz,hFix] at h
      exact h.symm
    obtain ⟨Aref,hAr⟩:=actual_AL_canonical_reference_of_occurrence Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.W (R).H1.C (R).a (R).Mrect Q Ch.full
    have hQr:Q.Ref.x=(R).x:=by
      have hCast:{k₀ k₁:Fin _}→(he:k₀=k₁)→
          (A:CanonicalStarReference Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
            (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.C (R).a k₀)→(he ▸ A).x=A.x:=by
        intro _ _ he A
        cases he
        rfl
      have hSame:=actual_AL_canonical_star_unique Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
        (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.C (R).a Aref (hK.symm ▸ Tst.At.ref v)
      exact hAr.symm.trans (hSame.trans ((hCast hK.symm (Tst.At.ref v)).trans hX))
    let Kf:=fun i:Fin Tst.S.P.m=>actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S i
    have hDis:Pairwise (Disjoint on Kf):=fun i j hne=>
      Set.disjoint_image_of_injective (Sel.A.time.A (s*p)).H.injective (Tst.S.P.disjoint hne)
    have hc₀:Ch.lo=il:=by
      by_contra hne
      have hmem:γ st.1∈Kf Ch.lo:=by simpa [literalGap,actualContactSubpath] using! Ch.at0
      have hGap:γ st.1∈Kf il:=(hPrimary x).1 ▸ (Gap x).at0
      exact disjoint_left.1 (hDis hne) hmem hGap
    have hc₁:Ch.hi=ih:=by
      by_contra hne
      have hmem:γ st.2∈Kf Ch.hi:=by simpa [literalGap,actualContactSubpath] using! Ch.at1
      have hGap:γ st.2∈Kf ih:=(hPrimary x).2.1 ▸ (Gap x).at1
      exact disjoint_left.1 (hDis hne) hmem hGap
    obtain ⟨hNe,hLow,hHigh,_,_⟩:=actual_AL_canonical_gap_fine_labels Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.W (R).H1.C (R).a (R).Mrect Q Ch.full
    have hPair:(Q.Ref.Dmod.arc.e=e₀∧Q.Ref.Dmod.arc.f=f₀) :=by
      rw[Q.Ref.modE,Q.Ref.modF]
      cases hr:Q.rev
      · have hl:Q.low=il:=by rw[Q.low_eq];simpa[hr] using hc₀
        have hh:Q.high=ih:=by rw[Q.high_eq];simpa[hr] using hc₁
        have he:Q.near=Q.Ref.D.arc.e:=by simpa[hr] using Q.near_eq
        have hf:Q.far=Q.Ref.D.arc.f:=by simpa[hr] using Q.far_eq
        exact ⟨he.symm.trans (hLow.symm.trans (hl.symm ▸ hr₀)),
          hf.symm.trans (hHigh.symm.trans (hh.symm ▸ hr₁))⟩
      · have hl:Q.low=ih:=by rw[Q.low_eq];simpa[hr] using hc₁
        have hh:Q.high=il:=by rw[Q.high_eq];simpa[hr] using hc₀
        have he:Q.far=Q.Ref.D.arc.e:=by simpa[hr] using Q.far_eq
        have hf:Q.near=Q.Ref.D.arc.f:=by simpa[hr] using Q.near_eq
        exact ⟨he.symm.trans (hHigh.symm.trans (hh.symm ▸ hr₀)),
          hf.symm.trans (hLow.symm.trans (hl.symm ▸ hr₁))⟩
    have hEqClass:=actual_AL_lag_H1_same_star_pair_eqv Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.C Sel.hp (R).H1.W Ref Q.Ref e₀
      ((R).selected.Ref.star.trans hQr.symm) hPair.1 hPair.2
    have hWhole:((R).a k).Rel Sel.Rel.marked.B.S.S.pos ((R).a Q.k):=
      by
        have hEq:=(R).selected.Ref.same.symm.trans hEqClass
        rcases Q.wholeRel with h | h
        · exact Or.inl (hEq.trans h)
        · exact Or.inr (hEq.trans h)
    have hk:k=Q.k:=by
      by_contra hne
      exact (R).nonrepeat _ _ hne hWhole
    have hNear:Q.near=e₀:=Option.some.inj (Q.e_eq.symm.trans (hk ▸ (R).selected.Ref.near))
    have hFar:Q.far=f₀:=Option.some.inj (Q.f_eq.symm.trans (hk ▸ (R).selected.Ref.far))
    have hRev:Q.rev=false:=by
      cases h:Q.rev
      · rfl
      · have hl:Q.low=ih:=by rw[Q.low_eq];simpa[h] using hc₁
        have he:e₀=f₀:=hNear.symm.trans (hLow.symm.trans (hl.symm ▸ hr₁))
        exact (hNe (hNear.trans (he.trans hFar.symm))).elim
    have hArc:(R).a Q.k=(R).a k:=congrArg (R).a hk.symm
    have hCastPath:∀{a₀ a₁:Arc Sel.Rel.marked.B.S.P Sel.Rel.marked.B.S.h},a₀=a₁→
        ∀α₀:ProperIdealPath (Sel.Rel.marked.B.S.h a₀.e) 0 (Sel.Rel.marked.B.S.h a₀.e) univ a₀.J,
        ∃α₁:ProperIdealPath (Sel.Rel.marked.B.S.h a₁.e) 0 (Sel.Rel.marked.B.S.h a₁.e) univ a₁.J,
            ∀r,α₁.path r=α₀.path r:=by
      intro a₀ a₁ h α₀
      cases h
      exact ⟨α₀,fun _=>rfl⟩
    obtain ⟨α,hα⟩:=hCastPath hArc Q.α
    have hl:Q.low=(Gap x).lo:=(by simpa[hRev] using Q.low_eq : Q.low=Ch.lo).trans (hc₀.trans (hPrimary x).1.symm)
    have hh:Q.high=(Gap x).hi:=(by simpa[hRev] using Q.high_eq : Q.high=Ch.hi).trans (hc₁.trans (hPrimary x).2.1.symm)
    have hIn:∀r∈Ioo (0:I) 1,Rt.β r∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S:=by
      intro r hr
      have hv:=Rt.βinterior r hr
      rw[Rt.regionExact] at hv
      exact (connectedComponentIn_subset _ _ hv).1
    let w:(R).Wset:=⟨Q.k,hInW⟩
    let g:=orientedLiteralGap (R).D Tst.initial.Lift ℓ.val (realGap st) Q.rev
    have hFcont:Continuous Tst.S.f.restrict:=Tst.S.cover.continuous
    obtain ⟨L,hL,hL0,hL1⟩:=actual_H4_same_sheet_proper_slide (R).a (R).Mrect (R).Wset Tst.Bsheet
      Tst.S.f hFcont w Rt.sheet Q.wide
      (fun C hC hCY=>⟨actual_AL_lag_H1_target_compact_avoid Sel.A Sel.Rel C hC hCY ((R).a w.val).e,
        actual_AL_lag_H1_target_compact_avoid Sel.A Sel.Rel C hC hCY ((R).a w.val).f⟩)
      hud hum hx₀ hy₀ hxlim hylim hPath
    obtain ⟨A,hA,hA0,hA1⟩:=(Tst.At.fixed v).anchor Rt.sheet
    have hSeam:∀r:↥(Ioo (0:ℝ) 1),(A (0,r):ℂ)=Tst.Bsheet.Q w Rt.sheet
        (((((R).Mrect w.val).M.R.W/2:ℝ):ℂ)+(r.val:ℂ)*Complex.I):=by
      intro r
      rw[hA0 r,show w=v.val from hSameKey]
    have hL0':∀r:↥(Ioo (0:ℝ) 1),(L (0,r):ℂ)=(literalGap γ st) ⟨r.val,r.property.1.le,r.property.2.le⟩:=by
      intro r
      rw[hL0 r]
      have hh:=Ch.affine Q.rev ⟨r.val,r.property.1.le,r.property.2.le⟩ r.property
      change g r.val = _
      dsimp only [g]
      rw [hRev]
      simpa [Ch,Name,γ,st,hRev,actualALOrientPath,actualALOrientTime] using! hh.symm
    have hA1':∀r:↥(Ioo (0:ℝ) 1),(A (1,r):ℂ)=Rt.β ⟨r.val,r.property.1.le,r.property.2.le⟩:=fun r=>
      (congrArg Subtype.val (hA1 r)).trans (hBeta r).symm
    obtain ⟨H,hH,hH0,hH1⟩:=actual_H4_join_same_sheet_anchor L A hL hA hL0' hL1 hSeam hA1'
    refine ⟨v,Rt.sheet,hK.symm.trans hk.symm,hz,Rt.β,Rt.βmem,hl ▸ Rt.βlow,
      hh ▸ Rt.βhigh,hIn,fun r hr=>hRegion ▸ Rt.βinterior r hr,hRef,hBeta,⟨H,hH,hH0,hH1⟩,α,fun r hr=>?_⟩
    rw [hα r]
    dsimp only [a]
    rw [←hArc]
    simpa [Ch,Name,hRev,actualALOrientPath,actualALOrientTime,a,γ,st] using Q.literal r hr

end GeneralMultibrot.ActualNormalizedFilledEnd
