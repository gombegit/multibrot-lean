/- True AL6.1 class of every literal actual time piece of a
complete original measured leaf surviving all local light masks.
The same local proper path is sent by the genuine chosen time
inclusion to the original global marked atlas. Recovery source
pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALAtlasGapAssignment
public import GeneralMultibrot.ActualALOneStepMarkReflection

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.ActualNestedTimePieceGapTransport
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
open GeneralMultibrot.LittleReturnGeometry (littleCycle_subset_filled littleFill mem_littleCycle)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
  (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)

abbrev ActualCoarseAtlas:Type:=
  CoherentCoarseTimeAtlas A.time (relativeCoarsePhysical A M) (relativeCoarseMark A M P)
    M.marked.B.S Z.num Z.r

theorem actual_AL_coherent_coarse_atlas (hc:c∈RepellingInfinite d):
    Nonempty (ActualCoarseAtlas A M P Z):=by
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled G.per.1 A.support.P.L
    (mem_littleCycle.2 ⟨0,G.per.1,z,hz,by simp⟩)
  exact actual_AL_coherent_coarse_time_atlas A.time (relativeCoarsePhysical A M) (relativeCoarseMark A M P)
    M.marked.B.S hc.1 M.pPos M.marked.coarseSub M.marked.coarse.compact M.marked.coarse.conn
    M.marked.coarse.full M.marked.coarse.nontrivial M.marked.coarse.disjoint
    (fun k=>(M.marked.coarseSub k).trans ((A.capSub 0).trans hGlobal))
    (fun k=>singleton_subset_iff.2 (P.bMem k)) Z.num Z.r Z.lt Z.per Z.marks

variable (B:ActualCoarseAtlas A M P Z){l t:ℕ}

def returnedTimePiece (R:AllTimePieceReturn A M l t)(γ:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)
    (st:I×I):C(I,ℂ):=
  actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R (literalGap γ st)
    (fun v=>hγ (Icc.convexComb st.1 st.2 v))

def baseTimePiece (R:AllTimePieceReturn A M l t)(γ:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)
    (st:I×I):C(I,ℂ):=
  actual_nested_path (A.time.A (l-t)) (A.time.A 0) (A.time.incAt 0 (l-t) (Nat.zero_le _))
    (returnedTimePiece A M R γ hγ st) (fun v=>R.R.maps (hγ (Icc.convexComb st.1 st.2 v)))

/-- Actual true inner trivial/hop class remains trivial/hop
under the previously chosen local-to-global inclusion.
The real integer shifts are not lost. -/
theorem ActualCoarseAtlas.hop_image (k:ℕ)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=(A.time.incAt 0 k (Nat.zero_le k)).G (γ t))
    (hHop:InnerTrivialOrHopRep (P:=(B.B k).P) (h:=(B.B k).h) (b:=b)
      (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r k)))
      (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r k))) γ):
    actualTrivialOrHopRep (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
      (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
      (paddedHi (optionMarkNum Z.num) (optionMarkList Z.r)) δ:=by
  let E:(e:Option (Fin (towerPeriod 1 T'.relative (i+1))))→e≠none→EndTransport ((B.B k).P e) (M.marked.B.S.P e)
      (A.time.incAt 0 k (Nat.zero_le k)).G ((B.B k).h e) (M.marked.B.S.h e):=
    fun e=>match e with
    | none=>fun h=>False.elim (h rfl)
    | some i=>fun _=>B.incEnd k i
  have hL:∀e (he:e≠none) (j:Fin b),(E e he).k (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r k)) e j)=
      paddedLo (optionMarkNum Z.num) (optionMarkList Z.r) e j:=by
    intro e he z
    cases e with
    | none=>exact False.elim (he rfl)
    | some i=>exact (B.padded_calibrated A.time (relativeCoarsePhysical A M) (relativeCoarseMark A M P) M.marked.B.S k i b).1 z
  have hU:∀e (he:e≠none) (j:Fin b),(E e he).k (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r k)) e j)=
      paddedHi (optionMarkNum Z.num) (optionMarkList Z.r) e j:=by
    intro e he z
    cases e with
    | none=>exact False.elim (he rfl)
    | some i=>exact (B.padded_calibrated A.time (relativeCoarsePhysical A M) (relativeCoarseMark A M P) M.marked.B.S k i b).2 z
  obtain ⟨e,he,a,a',n,m,α,hα₀,hα₁,hα,hE⟩:=hHop
  exact actual_trivial_or_hop_path_image {e|e≠none} E
    (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r k)))
    (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r k)))
    (paddedLo (optionMarkNum Z.num) (optionMarkList Z.r))
    (paddedHi (optionMarkNum Z.num) (optionMarkList Z.r)) hL hU γ δ hδ e he a a' n m α hα₀ hα₁ hα hE

variable {m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
  (D:MeasuredCanonicalFamily M.marked.B.S.S a)
  (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
  (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

/-- Input to the invariant construction: one actual complete source
leaf, the same actual projected target leaf, and exclusion from
the literal finite cusp and all-time light masks. No path/class
choice is built into this data. -/
structure CompleteTimeGoodLeaf (ell:Fin m×ℝ) where
  leafMem:ell∈Lv D.X
  γ:C(I,ℂ)
  γmem:∀v,γ v∈(A.time.A l).D
  complete:∀v∈Ioo (0:ℝ) 1,linePt ell.2 v∈(L ell.1).Good
  literal:∀v∈Ioo (0:I) 1,γ v=(L ell.1).endpoint (linePt ell.2 (v:ℝ))
  β:C(I,ℂ)
  project:∀v,β v=(A.time.incAt 0 l (Nat.zero_le l)).G (γ v)
  noCusp:∀v,β v∉deepTimeCuspProjection A M P l
  noLight:∀t:Fin (l+1),ell∉ActualTimeLightBad (b:=b) A M (R t) (B.B (l-t.val))
      (optionMarkNum Z.num) (optionMarkList (B.r (l-t.val))) D L

/-- Every time gap of this actual surviving leaf has either the
true global trivial/hop representative, or a genuine actual wide
essential class in the original analytic surface. -/
theorem actual_AL_good_time_piece_global (hc:c∈RepellingInfinite d)
    {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (t:Fin (l+1))(st:I×I)
    (hst:st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val))):
    let δ:=baseTimePiece A M (R t) g.γ g.γmem st
    actualTrivialOrHopRep (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
      (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
      (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) δ∨
    ∃x∈ActualGlobalIntrinsicWide (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
      (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
      (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)),
      InnerEssentialClass (optionMarkNum Z.num) (optionMarkList Z.r) x∧
      actualIntrinsicPathRep
        (paddedLo (optionMarkNum Z.num) (optionMarkList Z.r))
        (paddedHi (optionMarkNum Z.num) (optionMarkList Z.r)) x δ:=by
  intro δ
  let γ:=returnedTimePiece A M (R t) g.γ g.γmem st
  have hδ:∀v∈Ioo (0:I) 1,δ v=(A.time.incAt 0 (l-t.val) (Nat.zero_le _)).G (γ v):=fun _ _=>rfl
  have ht:t.val≤l:=by omega
  have hCls:=actual_AL_time_gap_class A M P Z B hc ht (R t) g.γ g.β g.γmem g.project g.noCusp st hst
  rcases hCls with hHop|⟨x,hInner,hRep⟩
  · exact Or.inl (ActualCoarseAtlas.hop_image A M P Z B _ γ δ hδ hHop)
  · have hW:x∈ActualGlobalIntrinsicWide
        (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r (l-t.val))))
        (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r (l-t.val)))):=by
      by_contra hSmall
      apply g.noLight t
      exact ⟨g.leafMem,g.γ,g.γmem,g.complete,g.literal,st,hst,x,hInner,hSmall,hRep⟩
    exact Or.inr (B.wide_image _ γ δ hδ x hW hInner hRep)

end GeneralMultibrot.ActualALMeasuredSelection
