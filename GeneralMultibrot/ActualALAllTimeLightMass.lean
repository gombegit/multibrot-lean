/- True AL5.4 charge of an arbitrary (possibly nonmeasurable)
set of original measured labels whose literal complete source
leaf contains one actual nonwide nonhop time piece. The source
inclusion need not be proper or injective; W3 is spent there,
and W4 is spent only on the genuine relative d^t proper return.
Recovery source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALAllTimePieceReturn
public import GeneralMultibrot.ActualALInnerLightLiteral
public import GeneralMultibrot.CanonicalActualLightGapProjection
public import GeneralMultibrot.ActualALCoherentLeafCompletion

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory unitInterval
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualSortedDeckIndex
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualLightGapProjection
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3800000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_AL_sorted_padded_bounds {ι:Type*}{b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀i j,j<num i → r i j<r i (j+1))(hper:∀i,r i (num i)=r i 0+1):
    (∀i j,r i 0≤paddedLo (b:=b) num r i j)∧
      ∀i j,paddedHi (b:=b) num r i j≤r i 0+1:=by
  have hMono(i:ι){u v:ℕ}(hu:u≤v)(hv:v≤num i):r i u≤r i v:=by
    rcases lt_or_eq_of_le hu with h|h
    · exact (actual_sorted_mark_strict (r i) (hr i) hv h).le
    · rw [h]
  constructor
  · intro i j
    by_cases hj:j.val<num i
    · simpa [paddedLo,hj] using hMono i (Nat.zero_le j.val) hj.le
    · rw [paddedLo,if_neg hj,hper];linarith
  · intro i j
    by_cases hj:j.val<num i
    · simpa [paddedHi,hj,hper] using hMono i (show j.val+1≤num i by omega) le_rfl
    · rw [paddedHi,if_neg hj,hper]

def allTimeLightConstant(p b:ℕ):ℝ≥0∞:=
  ENNReal.ofReal (65*(p:ℝ))+(15*(b:ℝ≥0∞)+1)+
    (6*(p:ℝ≥0∞))*(6+45*(b:ℝ≥0∞)^2)

variable {d base b₀:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b₀}(M:RelativeLagModel A i T')



variable {l t:ℕ}(R:AllTimePieceReturn A M l t)
  (B:MarkedSystem (A.time.A (l-t)).D (fun k=>(A.time.A (l-t)).H ''relativeCoarsePhysical A M k))
  {b:ℕ}(num:Option (Fin (towerPeriod 1 T'.relative (i+1)))→ℕ)(r:Option (Fin (towerPeriod 1 T'.relative (i+1)))→ℕ→ℝ)
  {m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
  (D:MeasuredCanonicalFamily M.marked.B.S.S a)
  (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)

/-- Exact definition of the bad labels, on the original measured
canonical rectangle family and the same actual initial lift. -/
def ActualTimeLightBad {b:ℕ}:Set (Fin m×ℝ):= by
  exact {ell|ell∈Lv D.X∧∃γ:C(I,ℂ),∃hγ:∀u,γ u∈(A.time.A l).D,
    (∀u∈Ipar,linePt ell.2 u∈(L ell.1).Good)∧
    (∀u∈Ioo (0:I) 1,γ u=(L ell.1).endpoint (linePt ell.2 (u:ℝ)))∧
    ∃st∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t)),
      ∃k:IntrinsicClass B.P B.h b,
        InnerEssentialClass num r k∧k∉ActualGlobalIntrinsicWide (paddedLo num r) (paddedHi num r)∧
        actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) k
          (actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R (literalGap γ st)
            (fun u=>hγ (Icc.convexComb st.1 st.2 u)))}

/-- One actual time-light mask costs at most p*b times the true
relative degree d^t times the fixed physical local light bound.
No hypothesis of measurable bad sets or of a truncated winding
list, and no global physical projection injectivity. -/
theorem actual_AL_all_time_light_mass (hb:0<b)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    (hh:∀e:Fin (towerPeriod 1 T'.relative (i+1)),B.h (some e)≤1)
    {m₀:ℕ}(a₀:Fin m₀→Arc B.P B.h)(J:Finset (Fin m₀))
    (hneq:∀i j,i≠j→¬(a₀ i).Rel B.S.pos (a₀ j))(hJ:J.card≤3*(towerPeriod 1 T'.relative (i+1)))
    (hdef:∀e:Fin (towerPeriod 1 T'.relative (i+1)),1/B.h (some e)-∑k∈J,incid a₀ k (some e)*(a₀ k).ell≤53*(towerPeriod 1 T'.relative (i+1))):
    lm D.X (ActualTimeLightBad (b:=b) A M R B num r D L)≤
      ((towerPeriod 1 T'.relative (i+1)):ℝ≥0∞)*(b:ℝ≥0∞)*(d^t:ℕ)*allTimeLightConstant (towerPeriod 1 T'.relative (i+1)) b:=by
  let S:=B.S
  let ℐ:=Fin (towerPeriod 1 T'.relative (i+1))×Fin b
  let E:=ActualTimeLightBad (b:=b) A M R B num r D L
  let Γ(i:ℐ):Set (Curve Ipar ℂ):={γ|
    ActualNontrivialLightPath S (paddedLo (b:=b) num r) (paddedHi num r) (some i.1) γ∨
    ActualPeripheralLightPath S num r (some i.1) i.2 γ}
  have hYE:R.Y=physicalDomain (A.time.A (l-t)).D
      (fun k=>(A.time.A (l-t)).H ''relativeCoarsePhysical A M k):=by
    dsimp [AllTimePieceReturn.Y,relativeCoarseUnion]
    rw [image_iUnion]
    rfl
  have hYo:IsOpen (physicalDomain (A.time.A (l-t)).D
      (fun k=>(A.time.A (l-t)).H ''relativeCoarsePhysical A M k)):=hYE ▸ R.Yopen
  obtain ⟨hL,hU⟩:=actual_AL_sorted_padded_bounds (b:=b) num r hr hper
  have hΓ(i₁:ℐ):width volume (Γ i₁)≤allTimeLightConstant (towerPeriod 1 T'.relative (i+1)) b:=by
    exact actual_AL_complete_light_side_width S num r hr hper hYo a₀ J (some i₁.1)
      hneq hJ (hdef i₁.1) (hh i₁.1) (fun e=>r e 0) hL hU i₁.2 (Γ i₁) (fun _ h=>h)
  let f:Fin ((towerPeriod 1 T'.relative (i+1))*b)≃ℐ:=(finCongr (show (towerPeriod 1 T'.relative (i+1))*b=Fintype.card ℐ by simp [ℐ])).trans (Fintype.equivFin ℐ).symm
  let Iota:NestedInclusion (A.time.A l) (A.time.A 0):=A.time.incAt 0 l (Nat.zero_le l)
  have hId:DifferentiableOn ℂ Iota.G R.X:=Iota.diff.mono sdiff_subset
  have hGd:DifferentiableOn ℂ R.R.G R.X:=R.R.diff.mono sdiff_subset
  have hLoss:=actual_light_bad_mass_of_smooth_gaps D E (fun _ he=>he.1)
    (fun _:Fin ((towerPeriod 1 T'.relative (i+1))*b)=>R.X) (fun _=>R.Xopen)
    (fun _=>Iota.G) (fun _=>R.R.G) (fun _=>hId)
    (fun _ z hz=>Iota.regular z hz.1) (fun _=>hGd) (fun _=>R.regular)
    (fun _=>continuousOn_iff_continuous_restrict.mp hId.continuousOn)
    (fun _=>continuousOn_iff_continuous_restrict.mp hGd.continuousOn)
    (fun _=>d^t) (fun _=>pow_pos (by omega:0<d) _)
    (fun _ w=>R.fiber_bound A M w) (fun i=>Γ (f i)) (fun _=>allTimeLightConstant (towerPeriod 1 T'.relative (i+1)) b) (fun i=>hΓ (f i))
  have hTest:∀ell∈E,∃i:Fin ((towerPeriod 1 T'.relative (i+1))*b),∃s a:ℝ,a≠0∧MapsTo (fun u:ℝ=>s+u*a) Ipar Ipar∧
      ∃(β:ℝ→ℂ)(βd:DifferentiableOn ℝ β Ipar)(βm:MapsTo β Ipar R.X),
      (∀u∈Ipar,Iota.G (β u)=leaf D ell (s+u*a))∧
      smoothCurve (R.R.G∘β) (hGd.continuousOn.comp βd.continuousOn βm)∈Γ (f i):=by
    intro ell he
    obtain ⟨hLv,γ,hγ,hGood,hExact,st,hst,k,hClass,hSmall,hRep⟩:=he
    let u:ℝ:=st.1
    let a:ℝ:=(st.2:ℝ)-(st.1:ℝ)
    have ha:0<a:=sub_pos.mpr hst.2.2.1
    have hTm:MapsTo (fun s:ℝ=>u+s*a) Ipar Ipar:=by
      intro s hs
      have hlo:(st.1:ℝ)<u+s*a:=lt_add_of_pos_right _ (mul_pos hs.1 ha)
      have hhi:u+s*a<(st.2:ℝ):=by
        calc
          _ < u+a:=add_lt_add_right (mul_lt_of_lt_one_left ha hs.2) _
          _ = (st.2:ℝ):=by dsimp only [u,a]; ring
      exact ⟨lt_of_le_of_lt st.1.2.1 hlo,hhi.trans_le st.2.2.2⟩
    let A' := L ell.1
    let β:ℝ→ℂ:=fun s=>A'.endpoint (linePt ell.2 (u+s*a))
    have hAdm:MapsTo (fun s:ℝ=>linePt ell.2 (u+s*a)) Ipar A'.Good:=fun s hs=>hGood _ (hTm hs)
    have hBd:DifferentiableOn ℂ A'.endpoint A'.Good:=A'.actual_partial_lift_open_holomorphic.2.2.1
    have hβd:DifferentiableOn ℝ β Ipar:=(hBd.restrictScalars ℝ).comp (by unfold linePt;fun_prop) hAdm
    let δ:=literalGap γ st
    let η:=actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R δ
      (fun s=>hγ (Icc.convexComb st.1 st.2 s))
    have hLink(s:I)(hs:s∈Ioo (0:I) 1):δ s=β (s:ℝ):=by
      have hmid:=actual_contact_affine_mem_open hst.2.2.1 hs
      have hh:Icc.convexComb st.1 st.2 s∈Ioo (0:I) 1:=
        ⟨st.1.2.1.trans_lt hmid.1,hmid.2.trans_le st.2.2.2⟩
      change γ (Icc.convexComb st.1 st.2 s)=_
      rw [hExact _ hh]
      change A'.endpoint (linePt ell.2 ((Icc.convexComb st.1 st.2 s:I):ℝ))=
        A'.endpoint (linePt ell.2 (u+(s:ℝ)*a))
      rw [Icc.coe_convexComb]
      apply congrArg A'.endpoint
      apply congrArg (linePt ell.2)
      dsimp only [u,a]; ring
    have hβm:MapsTo β Ipar R.X:=by
      intro s hs
      let s':I:=⟨s,hs.1.le,hs.2.le⟩
      change β (s':ℝ) ∈ R.X
      rw [←hLink s' hs]
      exact (R.literal_gap A M γ hγ st hst).2.1 s' hs
    have hFd:DifferentiableOn ℂ (R.R.G∘A'.endpoint) A'.Good:=
      R.R.diff.comp hBd A'.actual_partial_lift_open_holomorphic.2.2.2.1
    have hC1:=actual_AL_affine_holomorphic_piece_C1 A'.actual_partial_lift_open_holomorphic.1 hFd
      (x:=ell.2) (p:=u) (a:=a) (by
        simpa [mul_comm] using hAdm)
    have hηd:DifferentiableOn ℝ (R.R.G∘β) Ipar:=(hGd.restrictScalars ℝ).comp hβd hβm
    have hηC:ContinuousOn (deriv (R.R.G∘β)) Ipar:=by
      simpa [β,Function.comp_def,mul_comm] using hC1.2
    have hηLink(s:I)(hs:s∈Ioo (0:I) 1):η s=(R.R.G∘β) (s:ℝ):=
      congrArg R.R.G (hLink s hs)
    have hp:=actual_AL_literal_smooth_inner_light_class S num r hηd hηC η hηLink k hRep hSmall hClass
    have hEq:∀s∈Ipar,Iota.G (β s)=leaf D ell (u+s*a):=fun s hs=>(A'.endpoint_maps_eq (hAdm hs)).2
    rcases hp with ⟨e,hp⟩|⟨e,s,hp⟩
    · refine ⟨f.symm (e,⟨0,hb⟩),u,a,ha.ne',hTm,β,hβd,hβm,hEq,?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inl hp
    · refine ⟨f.symm (e,s),u,a,ha.ne',hTm,β,hβd,hβm,hEq,?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inr hp
  have h:=hLoss hTest
  simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using h

end GeneralMultibrot.ActualALMeasuredSelection
