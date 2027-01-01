/- Actual finite invariant wide-class family of all literal
surviving measured leaves. The recursion is derived from their
actual physical whole time pieces, not a hypothesized finite
successor graph or an independent class registry.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLiteralTimeRealization
public import GeneralMultibrot.CanonicalActualALInvariantSet

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalActualALInvariantSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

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
local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "pruneBound"=>18*m*b^2+3*(p+1)*b^2

/-- Exact membership by an actual original complete good leaf,
its actual complete physical source path, and one literal
contact gap at the given time. The path witness includes the
original real canonical label, preserving original mass data. -/
def ActualTimeClassAt(t:ℕ)(x:IntrinsicClass P₀ h₀ b):Prop:=
  x∈ActualGlobalIntrinsicWide (P:=P₀) (h:=h₀) l₀ u₀∧
    InnerEssentialClass (optionMarkNum Z.num) (optionMarkList Z.r) x∧
    ∃ht:t≤l,∃ell:Fin m×ℝ,∃g:CompleteTimeGoodLeaf A M P Z B D L R ell,
      ∃st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t)),
        actualIntrinsicPathRep l₀ u₀ x
          (baseTimePiece A M (R ⟨t,by omega⟩) g.γ g.γmem st)

/-- One exact class family, simultaneously invariant for all its
actual physical one-step successors, captures EVERY early time
essential piece of every surviving actual measured leaf. No
geometric/analytic invariance premise remains. -/
theorem actual_AL_measured_physical_invariant (hc:c∈RepellingInfinite d)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃j,a'.Rel M.marked.B.S.S.pos (a j)):
    ∃X:Finset (IntrinsicClass P₀ h₀ b),
      (∀x∈X,x∈ActualGlobalIntrinsicWide (P:=P₀) (h:=h₀) l₀ u₀∧
        InnerEssentialClass (optionMarkNum Z.num) (optionMarkList Z.r) x)∧
      (∀x∈X,ActualALRealizes (P:=P₀) (h:=h₀) (Q:=U.S.P) (k:=U.S.h) l₀ u₀ l₁ u₁
        (A.time.A 1) (A.time.A 0) (A.time.incAt 0 1 (by omega)) U.R
        ((A.time.A 1).H ''relativeCoarseUnion A M)
        ((A.time.A 1).H ''relativeTimeObstacle A M 1)
        ((A.time.A 1).H ''relativeTimeCusp A M P 1) x X)∧
      (∀t:Fin (l+1),t.val+pruneBound≤l→∀ell:Fin m×ℝ,
        ∀g:CompleteTimeGoodLeaf A M P Z B D L R ell,
        ∀st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val)),
          let γ:=baseTimePiece A M (R t) g.γ g.γmem st
          actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ γ∨
            ∃x∈X,actualIntrinsicPathRep l₀ u₀ x γ):=by
  classical
  let num:=optionMarkNum Z.num
  let r:=optionMarkList Z.r
  obtain ⟨hL,hU⟩:=actual_AL_sorted_padded_bounds (b:=b) num r (option_marks_strict Z.lt) (option_marks_turn Z.per)
  obtain ⟨W,hW,hWcard⟩:=actual_global_intrinsic_side_list M.marked.B.S.S a hComplete l₀ u₀
    (fun e=>r e 0) hL hU
  let Xt:ℕ→Finset (IntrinsicClass P₀ h₀ b):=
    fun t=>W.filter (ActualTimeClassAt A M P Z B D L R t)
  have hXt(t:ℕ)(x:IntrinsicClass P₀ h₀ b):x∈Xt t↔ActualTimeClassAt A M P Z B D L R t x:=by
    change x∈W.filter _↔_
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hx=>⟨hW.ge hx.1,hx⟩⟩
  have hWide:∀t≤l,∀x∈Xt t,x∈ActualGlobalIntrinsicWide (P:=P₀) (h:=h₀) l₀ u₀∧
      InnerEssentialClass (optionMarkNum Z.num) (optionMarkList Z.r) x:=by
    intro t ht x hx
    exact ⟨((hXt t x).1 hx).1,((hXt t x).1 hx).2.1⟩
  have hStep:∀t<l,∀x∈Xt t,ActualALRealizes (P:=P₀) (h:=h₀) (Q:=U.S.P) (k:=U.S.h) l₀ u₀ l₁ u₁
      (A.time.A 1) (A.time.A 0) (A.time.incAt 0 1 (by omega)) U.R
      ((A.time.A 1).H ''relativeCoarseUnion A M)
      ((A.time.A 1).H ''relativeTimeObstacle A M 1)
      ((A.time.A 1).H ''relativeTimeCusp A M P 1) x (Xt (t+1)):=by
    intro t ht x hx
    obtain ⟨hw,hEss,ht',ell,g,st,hst,hRep⟩:=(hXt t x).1 hx
    let t₀:Fin (l+1):=⟨t,by omega⟩
    let t₁:Fin (l+1):=⟨1+t,by omega⟩
    apply actual_AL_literal_time_piece_realization A M P Z B U F D L R hc g t₀ ht st hst x (Xt (t+1)) hRep
    intro w hw
    have hNext:=actual_AL_good_time_piece_global A M P Z B D L R hc g t₁ w hw
    rcases hNext with hHop|⟨y,hWide,hInner,hR⟩
    · exact Or.inl hHop
    · right
      refine ⟨y,(hXt _ _).2 ⟨hWide,hInner,by omega,ell,g,w,?_,?_⟩,hR⟩
      · simpa only [t₁,t₀,Nat.add_comm 1 t] using hw
      · have htEq:t₁=(⟨t+1,by omega⟩:Fin (l+1)):=Fin.ext (Nat.add_comm 1 t)
        rw [←htEq]
        exact hR
  obtain ⟨X,hX,hFix,hEarly⟩:=actual_AL_finite_invariant_from_physical_realizations M.marked.B.S.S a hComplete
    l₀ u₀ (fun e=>r e 0) hL hU l₁ u₁ (A.time.A 1) (A.time.A 0) (A.time.incAt 0 1 (by omega)) U.R
    ((A.time.A 1).H ''relativeCoarseUnion A M)
    ((A.time.A 1).H ''relativeTimeObstacle A M 1)
    ((A.time.A 1).H ''relativeTimeCusp A M P 1)
    (InnerEssentialClass num r) l Xt hWide hStep
  refine ⟨X,hX,hFix,?_⟩
  intro t ht ell g st hst
  have hC:=actual_AL_good_time_piece_global A M P Z B D L R hc g t st hst
  rcases hC with hHop|⟨x,hWide,hInner,hRep⟩
  · exact Or.inl hHop
  · right
    refine ⟨x,hEarly t.val (by simpa using ht) ((hXt t.val x).2
      ⟨hWide,hInner,by omega,ell,g,st,hst,by simpa using hRep⟩),hRep⟩

end GeneralMultibrot.ActualALMeasuredSelection
