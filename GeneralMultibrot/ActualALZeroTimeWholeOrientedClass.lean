/- One original complete measured horizontal leaf is exactly its
whole time-zero contact gap. Its literal analytic upper/lower
class therefore occurs in the SAME early invariant family, and
cannot be replaced by a peripheral/hop. Applying its actual H1
reference gives distinct prescribed physical coarse endpoint
labels. Source-only, pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALZeroTimeWholeInvariant
public import GeneralMultibrot.ActualALIntrinsicWideWholeDispatch

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.ActualNestedTimePieceGapTransport
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
    (B:ActualCoarseAtlas A M P Z)
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "H₀"=>M.marked.B.S.S
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
local notation "B₀"=>A.time.A 0
local notation "Bl"=>A.time.A l
local notation "K₀"=>relativeCoarsePhysical A M
local notation "l₀"=>paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)
local notation "u₀"=>paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)

/- The literal original upper/lower class retains BOTH exact real deck
shifts and the original chosen actual measured whole width >5. -/
theorem actual_AL_zero_time_whole_invariant_side_eqv {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (Mrect:∀k,FullMarkedFlower H₀ (a k))(hR:D.R ell.1=(Mrect ell.1).M.R)
    (k₀ k₁:Fin p)(he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁)
    (F:Finset (IntrinsicClass P₀ h₀ b))
    (hWide:∀x∈F,x∈ActualGlobalIntrinsicWide l₀ u₀)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel (M.marked.B.S.S).pos (a k))
    (hEarly:∀st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M 0)),
      let δ:=baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem st
      actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ δ∨∃x∈F,actualIntrinsicPathRep l₀ u₀ x δ):
    ∃Dsrc:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F∧
      Dsrc.arc.e=some k₀∧Dsrc.arc.f=some k₁∧Dsrc.arc.Eqv (a ell.1)∧5<(Mrect ell.1).M.R.W∧
      actualIntrinsicPathRep l₀ u₀ (Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)) g.β:=by
  obtain ⟨hγ,_,_,_,_,hst⟩:=actual_AL_zero_time_whole_contact A M P Z B D L R g k₀ k₁ he hf
  obtain ⟨α,hα⟩:=actual_AL_whole_measured_proper H₀ D ell.1 (Mrect ell.1) hR g.leafMem g.β hγ
  have hClass:=hEarly (0,1) hst
  change actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ (baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem (0,1))∨
    ∃x∈F,actualIntrinsicPathRep l₀ u₀ x (baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem (0,1)) at hClass
  rw [actual_AL_zero_time_whole_path A M P Z B D L R g] at hClass
  rcases hClass with hHop|⟨x,hX,hRep⟩
  · obtain ⟨e,a,b,n,m,β,_,_,hβ,_⟩:=hHop
    exact False.elim (actual_AL_whole_upper_no_lower_lower H₀ α β (fun r hr=>(hα r hr).trans (hβ r hr).symm))
  cases x with
  | inr E=>
    obtain ⟨n,β,_,_,hβ⟩:=hRep
    exact False.elim (actual_AL_whole_upper_no_lower_lower H₀ α β (fun r hr=>(hα r hr).trans (hβ r hr).symm))
  | inl q=>
    obtain ⟨Dsrc,hq,β,_,hβ,y,_,hβFar⟩:=actual_AL_intrinsic_literal_finite_upper H₀ l₀ u₀ q g.β hRep
    obtain ⟨u,hu⟩:=(a ell.1).up H₀ α.finish.1
    have hTop:α.path 1=((α.path 1).re:ℂ)+h₀ (a ell.1).e*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
    rw [←hTop] at hu
    obtain ⟨hE,hF,n,m,_,_,hDeck⟩:=actual_equal_nontrivial_path_decks H₀ (a ell.1) Dsrc.arc α β
      (fun r hr=>(hα r hr).trans (hβ r hr).symm)
      (hu.comp (actual_AL_terminal_strip_limit α)) (hβFar.comp (actual_AL_terminal_strip_limit β))
    have hEqv:(a ell.1).Eqv Dsrc.arc:=⟨hE,hF,n,m,hDeck⟩
    have hMem:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F:=hq.symm ▸ hX
    obtain ⟨k,hk,hRel⟩:=actual_AL_intrinsic_wide_canonical_dispatch H₀ l₀ u₀ a Mrect hComplete Dsrc (hWide _ hMem)
    have hW:Dsrc.arc.wid=(a k).wid:=Arc.Rel.wid H₀ GeneralMultibrot.CanonicalQuadIntegral.quadMap hRel
    have hWide':5<Dsrc.arc.wid:=by rw [hW,(Mrect k).M.R.wid];exact hk
    have hW₀:(a ell.1).wid=Dsrc.arc.wid:=Arc.Rel.wid H₀ GeneralMultibrot.CanonicalQuadIntegral.quadMap (Or.inl hEqv)
    have hWide₀:5<(Mrect ell.1).M.R.W:=by rw [←(Mrect ell.1).M.R.wid,hW₀];exact hWide'
    exact ⟨Dsrc,hMem,hE.symm.trans he,hF.symm.trans hf,hEqv.symm,hWide₀,hq.symm ▸ hRep⟩

end GeneralMultibrot.ActualALMeasuredSelection
