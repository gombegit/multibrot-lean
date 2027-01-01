/- Dispatch every actual selected literal earlier-depth gap of the
SAME complete measured survivor and SAME measured H1 family.
A lower-lower target (hop or wide nonhop peripheral) gives an
actual same-fine-island lower-lower source witness, with exact
winding. A nontrivial target uses its SAME actual F member and
canonical wide rectangle/reference, tagged with the literal
orientation. Source-only pending kernel revalidation. -/
module
public import GeneralMultibrot.ActualALMeasuredH1Family
public import GeneralMultibrot.ActualALLagH1CanonicalGap
public import GeneralMultibrot.ActualALLagPeripheralSameIsland

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

/-- A completed physical path which lands INSIDE the true outer
filled domain cannot start at its outer ideal lower end. This
removes the formal `none` option only after actual physical landing
and genuine outer AF low-filter separation. -/
theorem actual_AL_no_outer_lower_inside {n:ℕ}{V:Set ℂ}{K:Fin n→Set ℂ}
    (H:MarkedSystem V K)(hV:IsOpen V){f:ℝ}{J L:Set ℝ}
    (α:ProperIdealPath (H.h none) 0 f J L)(γ:C(I,ℂ))(h₀:γ 0∈V)
    (hPhys:∀r∈Ioo (0:I) 1,H.P none (α.path r)=γ r):False:=by
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hV (γ 0) h₀
  have hClosed:closedBall (γ 0) (r/2)⊆V:=(closedBall_subset_ball (half_lt_self hr)).trans hBall
  have hO:(closedBall (γ 0) (r/2))ᶜ∈outerF V:=
    ⟨_,hClosed,isCompact_closedBall _ _,Subset.rfl⟩
  obtain ⟨ε,hε,hLow⟩:=(H.S.af none).low _ hO
  have hN₀:γ⁻¹'ball (γ 0) (r/2)∈𝓝 (0:I):=
    γ.continuous.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
  have hN₁:{t:I|(α.path t).im<ε}∈𝓝 (0:I):=
    (isOpen_lt (continuous_im.comp α.path.continuous) continuous_const).mem_nhds (by change (α.path 0).im<ε; rw [α.start.2];exact hε)
  have hCl:(0:I)∈closure (Ioo (0:I) 1):=by
    rw [closure_Ioo (by norm_num:(0:I)≠1)];simp
  obtain ⟨u,hu,huI⟩:=mem_closure_iff_nhds.mp hCl _ (inter_mem hN₀ hN₁)
  have hNo:=hLow _ (α.interior u huI) hu.2
  rw [hPhys u huI] at hNo
  exact hNo (ball_subset_closedBall hu.1)

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

structure LagLowerLowerGap (t:ℕ)(U:RelativeFineTimeData A M t)(γ:C(I,ℂ))(i₀ i₁:Fin U.P.m) where
  k:Fin (towerPeriod 1 T'.relative (i+1))
  same:i₁=i₀
  phase:U.P.index i₀=k
  β:ProperIdealPath (M.marked.B.S.h (some k)) 0 0 univ univ
  target:∀r∈Ioo (0:I) 1,M.marked.B.S.P (some k) (β.path r)=U.R.G (γ r)
  α:ProperIdealPath (U.S.h (some i₀)) 0 0 univ univ
  source:∀r∈Ioo (0:I) 1,U.S.P (some i₀) (α.path r)=γ r
  turn:ℤ
  low:(U.L i₀).a ((β.path 0).re+turn)=(α.path 0).re
  high:(U.L i₀).a ((β.path 1).re+turn)=(α.path 1).re
  deck:∀r∈Ioo (0:I) 1,(U.L i₀).T (α.path r)=β.path r+turn
  order:((α.path 0).re<(α.path 1).re↔(β.path 0).re<(β.path 1).re)

theorem actual_AL_selected_lower_lower_gap (t:ℕ)(U:RelativeFineTimeData A M t)(γ:C(I,ℂ))
    (hγ:∀r,γ r∈(A.time.A t).D)(hI:∀r∈Ioo (0:I) 1,γ r∈actualSewnFineDomain A M t U)
    {i₀ i₁:Fin U.P.m}(h₀:γ 0∈actualSewnFineHole A M t U i₀)(h₁:γ 1∈actualSewnFineHole A M t U i₁)
    (e:Option (Fin (towerPeriod 1 T'.relative (i+1))))
    (β:ProperIdealPath (M.marked.B.S.h e) 0 0 univ univ)
    (hβ:∀r∈Ioo (0:I) 1,M.marked.B.S.P e (β.path r)=U.R.G (γ r)):
    Nonempty (LagLowerLowerGap A M t U γ i₀ i₁):=by
  cases e with
  | none=>
    let δ:=actualReturnPath (A.time.A t) (A.time.A 0) U.R γ hγ
    exact False.elim (actual_AL_no_outer_lower_inside M.marked.B.S (A.time.A 0).Dopen β δ (U.R.maps (hγ 0)) hβ)
  | some k=>
    obtain ⟨hPhase,hSame,n,α,hα,_,_,hLow,hHigh,hDeck,hOrder⟩:=
      actual_AL_lag_peripheral_same_island A M t U γ hγ hI h₀ h₁ k β hβ
    exact ⟨⟨k,hSame,hPhase,β,hβ,α,hα,n,hLow,hHigh,hDeck,hOrder⟩⟩

variable (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
    (B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)
    (Q:MeasuredActualH1Family A M P Z B U C₁ hp D L R)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))

/-- Exact S1/S3 interface. Every literal gap is one of the two true
cases; the upper/lower branch retains the same F class and same
canonical measured rectangle/real orientation, and the peripheral
branch retains the actual proper lower-lower source reference. -/
theorem actual_AL_measured_H1_gap_dispatch
    (hComplete:∀a':Arc M.marked.B.S.P M.marked.B.S.h,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (t:Fin (l+1))(ht:t.val≤l)
    (hEarly:t.val+(18*m*b^2+3*(towerPeriod 1 T'.relative (i+1)+1)*b^2)≤l)
    (S:RelativeFineTimeData A M t.val)(st:I×I)
    (hst:st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val))):
    let v:=actualSelectedDepthPath A ht g.γ g.γmem
    let β:=literalGap v st
    st∈actualContactGaps (v⁻¹'((A.time.A t.val).H ''relativeTimeObstacle A M t.val))∧
    (∀r,β r∈(A.time.A t.val).D)∧(∀r∈Ioo (0:I) 1,β r∈actualSewnFineDomain A M t.val S)∧
    ∃i₀ i₁:Fin S.P.m,β 0∈actualSewnFineHole A M t.val S i₀∧
      β 1∈actualSewnFineHole A M t.val S i₁∧
      (Nonempty (LagLowerLowerGap A M t.val S β i₀ i₁)∨
       ∃q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b),Sum.inl q∈Q.F∧
        Nonempty (LagCanonicalGap A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C a Mrect t.val S q β i₀ i₁)):=by
  intro v β
  obtain ⟨hst',hMem,hInt,⟨i₀,i₁,hi₀,hi₁⟩,hRet⟩:=
    actual_AL_selected_depth_gap_identity A M ht (R t) S g.γ g.γmem st hst
  let δ:=actualReturnPath (A.time.A t.val) (A.time.A 0) S.R β hMem
  have hδ:δ=baseTimePiece A M (R t) g.γ g.γmem st:=by ext r;exact hRet r
  have hClass:actualTrivialOrHopRep (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
      (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
      (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) δ∨
      ∃x∈Q.F,actualIntrinsicPathRep
        (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
        (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) x δ:=by
    rw [hδ]
    exact Q.early t hEarly ell g st hst
  refine ⟨hst',hMem,hInt,i₀,i₁,hi₀,hi₁,?_⟩
  rcases hClass with hHop|⟨x,hX,hRep⟩
  · obtain ⟨e,a,b,n,m,α,_,_,hα,_⟩:=hHop
    exact Or.inl (actual_AL_selected_lower_lower_gap A M t.val S β hMem hInt hi₀ hi₁ e α hα)
  cases x with
  | inr E=>
    obtain ⟨n,α,_,_,hα⟩:=hRep
    exact Or.inl (actual_AL_selected_lower_lower_gap A M t.val S β hMem hInt hi₀ hi₁ E.endId α hα)
  | inl q=>
    right
    exact ⟨q,hX,actual_AL_lag_H1_canonical_gap A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C a Mrect
      Q.ref Q.wide hComplete t.val S β hMem i₀ i₁ hi₀ hi₁ q hX hRep⟩

end GeneralMultibrot.ActualALMeasuredSelection
