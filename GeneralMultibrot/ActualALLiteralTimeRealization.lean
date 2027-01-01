/- Exact AL6.1 physical realization at the true one-step surface
from the literal time gap of a complete measured surviving leaf.
Successor gaps are actual affine subgaps of the SAME deepest leaf,
and actual proper-return hop reflection gives the precise source
trivial/hop alternative. Recovery source pending verification. -/
module
public import GeneralMultibrot.ActualALGlobalTimePieces
public import GeneralMultibrot.CanonicalActualALInvariantSet

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualNestedTimePieceGapTransport
open GeneralMultibrot.ActualNestedFilledReturnSquare
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalActualALInvariantSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
  (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
  (B:ActualCoarseAtlas A M P Z)
  (U:RelativeFineTimeData A M 1)(F:ArbitraryTimeFineMarkAtlas A M P 1 U)
  {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
  (D:MeasuredCanonicalFamily M.marked.B.S.S a)
  (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
  (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
local notation "l₀"=>paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)
local notation "u₀"=>paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)
local notation "l₁"=>paddedLo (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r)
local notation "u₁"=>paddedHi (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r)

/-- Each actual time piece gives a true one-step physical
realization whenever its actual global successor pieces are in
the permitted class set. The latter hypothesis is exactly about
the literal original next-time contact gaps, and will be supplied
by their measured good-leaf classification. -/
theorem actual_AL_literal_time_piece_realization (hc:c∈RepellingInfinite d)
    {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (t:Fin (l+1))(ht:t.val<l)(st:I×I)
    (hst:st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val)))
    (x:IntrinsicClass P₀ h₀ b)(X:Finset (IntrinsicClass P₀ h₀ b))
    (hRep:actualIntrinsicPathRep l₀ u₀ x (baseTimePiece A M (R t) g.γ g.γmem st))
    (hNext:∀w∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M (1+t.val))),
      let z:=baseTimePiece A M (R ⟨1+t.val,by omega⟩) g.γ g.γmem w
      actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ z∨
        ∃y∈X,actualIntrinsicPathRep l₀ u₀ y z):
    ActualALRealizes (P:=P₀) (h:=h₀) (Q:=U.S.P) (k:=U.S.h) l₀ u₀ l₁ u₁
      (A.time.A 1) (A.time.A 0) (A.time.incAt 0 1 (by omega)) U.R
      ((A.time.A 1).H ''relativeCoarseUnion A M)
      ((A.time.A 1).H ''relativeTimeObstacle A M 1)
      ((A.time.A 1).H ''relativeTimeCusp A M P 1) x X:=by
  let A₀:=A.time.A (l-t.val)
  let A₁:=A.time.A (l-(1+t.val))
  let B₀:=A.time.A 1
  let B₁:=A.time.A 0
  let J:=A.time.incAt 1 (l-t.val) (by omega)
  let J':=A.time.incAt 0 (l-(1+t.val)) (Nat.zero_le _)
  let W:=A.time.incAt 0 1 (by omega)
  let S:=A.time.retBack (l-(1+t.val)) 1 (l-t.val) (by omega)
  let t':Fin (l+1):=⟨1+t.val,by omega⟩
  let γ:=returnedTimePiece A M (R t) g.γ g.γmem st
  have hγ:∀v,γ v∈A₀.D:=fun v=>(R t).R.maps (g.γmem (Icc.convexComb st.1 st.2 v))
  let δ:=actual_nested_path A₀ B₀ J γ hγ
  have hδ:∀v,δ v∈B₀.D:=fun v=>J.maps (hγ v)
  let C:=relativeCoarseUnion A M
  let K:=relativeTimeObstacle A M 1
  let Mk:=relativeTimeCusp A M P 1
  have hC:C⊆G.K 1:=(relativeCoarseUnion_sub A M).trans (G.nested_caps (by omega))
  have hK:K⊆G.K 1:=inter_subset_left
  have hMk:Mk⊆G.K 1:=inter_subset_left
  have hCap:G.K 1⊆G.K (l-t.val):=G.nested_caps (by omega)
  have hCap':G.K 0⊆G.K (l-(1+t.val)):=G.nested_caps (Nat.zero_le _)
  have hF:MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*1]) (G.K 1) (G.K 0):=
    actual_AL_time_cap_return A (s:=0) (t:=1)
  obtain ⟨_,_,hC₀,hC₁,hI⟩:=(R t).literal_gap A M g.γ g.γmem st hst
  have hNo:∀v,γ v∉A₀.H ''Mk:=fun v=>
    actual_AL_deep_cusp_avoids_returned_marks A M P (s:=1) (by omega) (R t) g.γ g.β
      g.γmem g.project g.noCusp (Icc.convexComb st.1 st.2 v)
  have hδNo:∀v,δ v∉B₀.H ''Mk:=by
    intro v hv
    exact hNo v (J.earlier Mk hMk ▸ (show γ v∈A₀.D∩J.G⁻¹'(B₀.H ''Mk) from ⟨hγ v,hv⟩))
  have hBase:actual_nested_path B₀ B₁ W δ hδ=baseTimePiece A M (R t) g.γ g.γmem st:=by
    ext v
    exact A.time.incAt_comp (Nat.zero_le 1) (by omega:1≤l-t.val) (hγ v)
  have hContact:actualContactGaps (γ⁻¹'(A₀.H ''K))=actualContactGaps (δ⁻¹'(B₀.H ''K)):=
    congrArg actualContactGaps (actual_nested_contact_times A₀ B₀ J K hK γ hγ)
  have hSquare:=actual_nested_filled_return_square A₀ A₁ B₀ B₁ hCap hCap' J J' S U.R
    ⟨0,G.zero_mem 1⟩ hF
  apply actual_deep_piece_realization l₀ u₀ l₁ u₁ A₀ A₁ B₀ B₁ hCap hCap'
    J J' W S U.R ⟨0,G.zero_mem 1⟩ hF C K Mk hC hK hMk γ hγ hC₀ hC₁
    (fun v hv=>(hI v hv).2) hNo x X
  · exact hBase.symm ▸ hRep
  · exact actual_AL_one_step_finite_nontrivial A M P U F δ hδ hδNo
  · intro ab hab
    have hab':ab∈actualContactGaps (δ⁻¹'(B₀.H ''K)):=hContact ▸ hab
    obtain ⟨w,hw,hPath⟩:=(R t).next_piece A M (s:=1) (by omega) S (R t') g.γ g.γmem st hst ab hab
    let z:=baseTimePiece A M (R t') g.γ g.γmem w
    let v:=actual_nested_path A₁ B₁ J'
      (actualReturnPath A₀ A₁ S (literalGap γ ab) (fun u=>hγ (Icc.convexComb ab.1 ab.2 u)))
      (fun u=>S.maps (hγ (Icc.convexComb ab.1 ab.2 u)))
    have hV:v=z:=by
      ext u
      exact congrArg J'.G (congrArg (fun p:C(I,ℂ)=>p u) hPath)
    rcases hNext w hw with hHop|⟨y,hy,hRep'⟩
    · left
      let δ':=literalGap δ ab
      have hδ':∀u,δ' u∈B₀.D:=fun u=>hδ _
      have hδ₀:δ' 0∈B₀.H ''K:=by simpa [δ',literalGap,actualContactSubpath] using hab'.1
      have hδ₁:δ' 1∈B₀.H ''K:=by simpa [δ',literalGap,actualContactSubpath] using hab'.2.1
      have hδI:∀u∈Ioo (0:I) 1,δ' u∉B₀.H ''K:=fun u hu=>
        hab'.2.2.2 _ (actual_contact_affine_mem_open hab'.2.2.1 hu)
      have hδNo':∀u,δ' u∉B₀.H ''Mk:=fun u=>hδNo _
      have hz:∀u∈Ioo (0:I) 1,z u=U.R.G (δ' u):=by
        intro u hu
        have h:=congrArg (fun z:C(I,ℂ)=>z u) hV
        change J'.G (S.G (γ (Icc.convexComb ab.1 ab.2 u)))=z u at h
        exact h.symm.trans ((hSquare (hγ (Icc.convexComb ab.1 ab.2 u))).symm)
      exact actual_AL_one_step_reflect_hop A M P Z U F hc δ' hδ' hδ₀ hδ₁ hδI hδNo' z hz hHop
    · right
      refine ⟨y,hy,?_⟩
      change actualIntrinsicPathRep l₀ u₀ y v
      rw [hV]
      exact hRep'

end GeneralMultibrot.ActualALMeasuredSelection
