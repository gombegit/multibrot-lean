/- S5 literal one-piece at its actual selected rotation time.
The unique actual cross-island gap has the original primary
endpoint islands, with their true rotated target names.
All other contacts may be infinite; exact compact order,
not a finite contact list, proves the result. The returned
class is the actual wide F class given by the SAME early
literal invariant. Source-only. -/
module
public import GeneralMultibrot.ActualALRotationLiteralPrimaryNames
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALCanonicalGapFineLabels
public import GeneralMultibrot.CanonicalActualUniqueGapPrefix
public import GeneralMultibrot.ActualALZeroTimeWholeInvariant
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalActualUniqueGapPrefix
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)
    (Q:MeasuredActualH1Family A M P Z B U C₁ hp D L R)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "K₀" => relativeCoarsePhysical A M
variable {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (t:Fin (l+1))(ht:t.val≤l)(S:RelativeFineTimeData A M t.val)
local notation "v" => actualSelectedDepthPath A ht g.γ g.γmem
local notation "K" => fun j:Fin S.P.m=>actualSewnFineHole A M t.val S j
local notation "C" => actualContactGaps (v⁻¹'(⋃ j,K j))
local notation "rot" => ((finRotate p:Fin p→Fin p)^[t.val])

/-- The literal unique nontrivial earlier gap is exactly an
actual wide returned class with the physically rotated source
endpoint names in its ORIGINAL (unreversed) orientation. -/
theorem actual_AL_rotation_unique_literal_gap
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hEarly:t.val+(18*m*b^2+3*(p+1)*b^2)≤l)
    (k₀ k₁:Fin p)(hne:k₀≠k₁)(he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁)
    (st:I×I)(hst:st∈C)
    (hUnique:∀st'∈C,(¬∃j,v st'.1∈K j∧v st'.2∈K j)→st'=st):
    ∃i₀ i₁:Fin S.P.m,
      K₀ k₀⊆S.P.D i₀∧K₀ k₁⊆S.P.D i₁∧
      S.P.index i₀=rot k₀∧S.P.index i₁=rot k₁∧
      v st.1∈K i₀∧v st.2∈K i₁∧
      (∀r, literalGap v st r∈(A.time.A t.val).D)∧
      ∃q:Quotient (actualSideSetoid P₀ h₀ b),Sum.inl q∈Q.F∧
      ∃H:LagCanonicalGap A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C a Mrect t.val S q (literalGap v st) i₀ i₁,
        H.Ref.D.arc.e=rot k₀∧H.Ref.D.arc.f=rot k₁:=by
  obtain ⟨_,_,_,hγ0,hγ1,_⟩:=actual_AL_zero_time_whole_contact A M P Z B D L R g k₀ k₁ he hf
  let Inc:=A.time.incAt t.val l ht
  have hCap(k:Fin p)(r:Icc (0:ℝ) 1)(hr:g.γ r∈(A.time.A l).H ''K₀ k):v r∈(A.time.A t.val).H ''K₀ k:=by
    obtain ⟨z,hz,he⟩:=hr
    have hO:z∈Inc.O:=Inc.KO (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz))
    refine ⟨z,hz,?_⟩
    change (A.time.A t.val).H z=Inc.G (g.γ r)
    rw [←he,Inc.phys z hO]
  obtain ⟨j₀,hj₀,hSub0⟩:=actual_AL_arbitrary_time_primary_palette A M t.val S k₀
  obtain ⟨j₁,hj₁,hSub1⟩:=actual_AL_arbitrary_time_primary_palette A M t.val S k₁
  have h0:v 0∈K j₀:=image_mono hSub0 (hCap k₀ 0 hγ0)
  have h1:v 1∈K j₁:=image_mono hSub1 (hCap k₁ 1 hγ1)
  have hIdxNe:rot k₀≠rot k₁:=((finRotate p).injective.iterate t.val).ne hne
  have hNe:j₀≠j₁:=fun h=>hIdxNe (hj₀.symm.trans ((congrArg S.P.index h).trans hj₁))
  have hKc:∀j:Fin S.P.m,IsClosed (K j):=fun j=>((S.P.compact j).image (A.time.A t.val).H.continuous).isClosed
  have hDis:Pairwise (Disjoint on K):=fun i j hne=>Set.disjoint_image_of_injective (A.time.A t.val).H.injective (S.P.disjoint hne)
  obtain ⟨_,_,hs,ht'⟩:=actual_unique_nontrivial_gap_prefix_suffix K hKc hDis v h0 h1 hst hUnique
  have hTimes:g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val)=v⁻¹' (⋃j,K j):=by
    rw [S.P.sewnUnion]
    exact GeneralMultibrot.ActualNestedTimePieceGapTransport.actual_nested_contact_times (A.time.A l) (A.time.A t.val) Inc (relativeTimeObstacle A M t.val)
      inter_subset_left g.γ g.γmem
  have hst':st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val)):=hTimes.symm ▸ hst
  obtain ⟨_,hMem,_,i₀,i₁,hI0,hI1,hCase⟩:=actual_AL_measured_H1_gap_dispatch A M P Z B U C₁ hp D L R Q Mrect
    hComplete g t ht hEarly S st hst'
  have hEq₀:i₀=j₀:=by
    by_contra hn
    exact disjoint_left.1 (hDis hn) (by simpa [literalGap,actualContactSubpath] using hI0) hs
  have hEq₁:i₁=j₁:=by
    by_contra hn
    exact disjoint_left.1 (hDis hn) (by simpa [literalGap,actualContactSubpath] using hI1) ht'
  subst i₀
  subst i₁
  refine ⟨j₀,j₁,hSub0,hSub1,hj₀,hj₁,hs,ht',hMem,?_⟩
  rcases hCase with hSame | hCan
  · obtain ⟨H⟩:=hSame
    exact (hNe H.same.symm).elim
  · obtain ⟨q,hq,⟨H⟩⟩:=hCan
    obtain ⟨_,hlow,hhigh,_,_⟩:=actual_AL_canonical_gap_fine_labels A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.W Q.C a Mrect H hMem
    refine ⟨q,hq,H,?_,?_⟩
    · cases h:H.rev
      · have hL:H.low=j₀:=by simpa [h] using H.low_eq
        have hN:H.near=H.Ref.D.arc.e:=by simpa [h] using H.near_eq
        exact hN.symm.trans (hlow.symm.trans (hL.symm ▸ hj₀))
      · have hL:H.high=j₀:=by simpa [h] using H.high_eq
        have hN:H.far=H.Ref.D.arc.e:=by simpa [h] using H.far_eq
        exact hN.symm.trans (hhigh.symm.trans (hL.symm ▸ hj₀))
    · cases h:H.rev
      · have hL:H.high=j₁:=by simpa [h] using H.high_eq
        have hN:H.far=H.Ref.D.arc.f:=by simpa [h] using H.far_eq
        exact hN.symm.trans (hhigh.symm.trans (hL.symm ▸ hj₁))
      · have hL:H.low=j₁:=by simpa [h] using H.low_eq
        have hN:H.near=H.Ref.D.arc.f:=by simpa [h] using H.near_eq
        exact hN.symm.trans (hlow.symm.trans (hL.symm ▸ hj₁))

end GeneralMultibrot.ActualALMeasuredSelection
