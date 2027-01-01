/- Exact one-step actual coarse/fine mark dictionary and physical
hop reflection for the selected sewn tower. The actual local
uniformizations are the previously chosen U.L, and the lifted
proper class is the same completed source gap.
Recovered source pending kernel verification. -/
module
public import GeneralMultibrot.ActualALAtlasGapAssignment
public import GeneralMultibrot.ActualALProperReturnHopReflection

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

def sortedRealMarkSet {ι:Type*}(num:ι→ℕ)(r:ι→ℕ→ℝ)(e:ι):Set ℝ:=
  {x|∃v:Fin (num e),∃n:ℤ,x=r e v+n}

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
  (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
  (U:RelativeFineTimeData A M 1)(F:ArbitraryTimeFineMarkAtlas A M P 1 U)

local notation "p"=>towerPeriod 1 T'.relative (i+1)

theorem actual_AL_one_step_mark_dictionary (hc:c∈RepellingInfinite d)(l:Fin U.P.m)(x:ℝ):
    x∈sortedRealMarkSet (optionMarkNum F.num) (optionMarkList F.r) (some l)↔
      (U.L l).b x∈sortedRealMarkSet (optionMarkNum Z.num) (optionMarkList Z.r) (some (U.P.index l)):=by
  let S:=A.time.A 1
  let B:=A.time.A 0
  let D:=U.P.D
  let K:=relativeCoarsePhysical A M
  let Mk:=relativeCoarseMark A M P
  let M₁:=relativePhysicalFineMarks A M P U.P
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled G.per.1 A.support.P.L
    (mem_littleCycle.2 ⟨0,G.per.1,z,hz,by simp⟩)
  have hD(l:Fin U.P.m):D l⊆filledJuliaSet d c:=(U.P.sub l).trans ((A.capSub 1).trans hGlobal)
  have hK(k:Fin p):K k⊆filledJuliaSet d c:=(M.marked.coarseSub k).trans ((A.capSub 0).trans hGlobal)
  have hX:S.D\S.H ''(⋃l,D l)=physicalDomain S.D (fun l=>S.H '' D l):=by rw [image_iUnion];rfl
  have hY:B.D\B.H ''(⋃k,K k)=physicalDomain B.D (fun k=>B.H '' K k):=by rw [image_iUnion];rfl
  have hS:=actual_AL_sewn_iterate_marks_iff hd hc.1 S B U.R (U.P.compact l) (M.marked.coarse.compact (U.P.index l))
    (subset_iUnion D l) (subset_iUnion K (U.P.index l)) (U.P.sub l) (M.marked.coarseSub _)
    (iUnion_subset hD) (iUnion_subset hK)
    (show M₁ l=D l∩((criticalIter d c)^[towerPeriod base T.q (j+1)*1])⁻¹'Mk (U.P.index l) from rfl)
    (singleton_subset_iff.2 (P.bMem (U.P.index l))) (U.S.ext l) (M.marked.B.S.ext (U.P.index l))
    (hX.symm ▸ U.S.S.af (some l)) (hY.symm ▸ M.marked.B.S.S.af (some (U.P.index l)))
    (U.S.refl l) (M.marked.B.S.refl (U.P.index l)) (U.L l) x
  exact (F.exactMarks l x).symm.trans (hS.trans (Z.marks _ _))

/-- The actual finite number of non-side-trivial pieces of any
cusp-free complete path in the one-step physical sewn disk, using
the SAME padded marks subsequently used by the intrinsic class
stabilization theorem. -/
theorem actual_AL_one_step_finite_nontrivial
    (γ:C(I,ℂ))(hγ:∀t,γ t∈(A.time.A 1).D)
    (hNo:∀t,γ t∉(A.time.A 1).H ''relativeTimeCusp A M P 1):
    {st:I×I|st∈actualContactGaps (γ⁻¹'((A.time.A 1).H ''relativeTimeObstacle A M 1))∧
      ¬actualSideTrivialRep (P:=U.S.P) (h:=U.S.h)
        (paddedLo (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r))
        (paddedHi (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r)) (literalGap γ st)}.Finite:=by
  let S:=A.time.A 1
  have hZ:(⋃l,S.H ''U.P.D l)=S.H ''relativeTimeObstacle A M 1:=U.P.sewnUnion
  have hC:(⋃l,relativePhysicalFineMarks A M P U.P l)=relativeTimeCusp A M P 1:=
    actual_AL_time_fine_cusp_union A M P U
  have hFin:=F.finiteGaps γ hγ (by rwa [hC])
  apply hFin.subset
  intro st hs
  refine ⟨hZ.symm ▸ hs.1,?_⟩
  intro h
  obtain ⟨l,α,h₀,h₁,hα,j,n,hα₀,hα₁⟩:=h
  have hj:j.val<d*b:=j.isLt.trans_le ((F.bound l).trans (by
    simp only [pow_one];exact Nat.mul_le_mul_left d (T'.bound (i+1)).2))
  let j':Fin (d*b):=⟨j.val,hj⟩
  apply hs.2
  refine ⟨some l,j',n,α,?_,?_,hα⟩
  · simpa [paddedLo,paddedHi,optionMarkNum,optionMarkList,j',j.isLt] using hα₀
  · simpa [paddedLo,paddedHi,optionMarkNum,optionMarkList,j',j.isLt] using hα₁

/-- The actual one-step return of this exact selected fine gap
reflects a genuine global trivial/hop class to the original
fine-side dictionary. Uses the exact marked cover of its true
source island, not a globally chosen inverse branch. -/
theorem actual_AL_one_step_reflect_hop (hc:c∈RepellingInfinite d)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈(A.time.A 1).D)
    (h₀:γ 0∈(A.time.A 1).H ''relativeTimeObstacle A M 1)
    (h₁:γ 1∈(A.time.A 1).H ''relativeTimeObstacle A M 1)
    (hInt:∀t∈Ioo (0:I) 1,γ t∉(A.time.A 1).H ''relativeTimeObstacle A M 1)
    (hNo:∀t,γ t∉(A.time.A 1).H ''relativeTimeCusp A M P 1)
    (δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=U.R.G (γ t))
    (hHop:actualTrivialOrHopRep (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
      (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
      (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) δ):
    actualTrivialOrHopRep (P:=U.S.P) (h:=U.S.h)
      (paddedLo (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r))
      (paddedHi (b:=d*b) (optionMarkNum F.num) (optionMarkList F.r)) γ:=by
  let S:=A.time.A 1
  let B:=M.marked.B.S
  let Mk:=relativePhysicalFineMarks A M P U.P
  let num:=optionMarkNum F.num
  let r:=optionMarkList F.r
  let num':=optionMarkNum Z.num
  let r':=optionMarkList Z.r
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled G.per.1 A.support.P.L
    (mem_littleCycle.2 ⟨0,G.per.1,z,hz,by simp⟩)
  have hD(l:Fin U.P.m):U.P.D l⊆filledJuliaSet d c:=(U.P.sub l).trans ((A.capSub 1).trans hGlobal)
  have hZ:(⋃l,U.P.D l)=relativeTimeObstacle A M 1:=U.P.physicalUnion
  have hC:(⋃l,Mk l)=relativeTimeCusp A M P 1:=actual_AL_time_fine_cusp_union A M P U
  have hb:0<b:=by have hq:=T'.bound (i+1);omega
  have hdB:0<d*b:=Nat.mul_pos (by omega) hb
  have hBound(l:Fin U.P.m):F.num l≤d*b:=(F.bound l).trans (by
    simp only [pow_one];exact Nat.mul_le_mul_left d (T'.bound (i+1)).2)
  have hA:=actual_AL_complete_inner_atlas_gap hd hc.1 S U.P.D Mk U.S U.P.compact hD
    (fun l z hz=>hz.1) F.num F.r hdB (fun l=>⟨F.pos l,hBound l⟩) F.lt F.per F.exactMarks γ
    (hZ.symm ▸ h₀) (hZ.symm ▸ h₁) (fun t ht=>⟨hγ t,hZ.symm ▸ hInt t ht⟩)
    (fun t=>hC.symm ▸ hNo t)
  rcases hA with hA|⟨x,hInner,hRep⟩
  · exact hA.toHop
  cases x with
  | inl q=>
    obtain ⟨D,hD,α,hα₀,hα,y,hy,hFar⟩:=hRep
    obtain ⟨D₀,hD₀,he,hf⟩:=hInner.1
    have hEq:D.Equiv D₀:=Quotient.exact (hD.trans hD₀.symm)
    have hE:D.arc.e≠none:=fun h=>he (hEq.1.symm.trans h)
    obtain ⟨l,hl⟩:∃l:Fin U.P.m,D.arc.e=some l:=by
      cases h:D.arc.e with
      | none=>exact False.elim (hE h)
      | some k=>exact ⟨k,rfl⟩
    let α':ProperIdealPath (U.S.h (some l)) 0 (U.S.h (some l)) univ univ:=
      ⟨α.path,fun t ht=>hl ▸ α.interior t ht,α.start,⟨α.finish.1,hl ▸ α.finish.2⟩⟩
    exact False.elim (actual_AL_far_return_cannot_hop U.S.S B.S (U.L l) γ δ hδ α'
      (fun t ht=>by simpa [α',←hl] using hα t ht) (paddedLo num' r') (paddedHi num' r') hHop)
  | inr D=>
    obtain ⟨n,α,hα₀,hα₁,hα⟩:=hRep
    have hE:D.endId≠none:=hInner.1
    obtain ⟨l,hl⟩:∃l:Fin U.P.m,D.endId=some l:=by
      cases h:D.endId with
      | none=>exact False.elim (hE h)
      | some k=>exact ⟨k,rfl⟩
    let α':ProperIdealPath (U.S.h (some l)) 0 0 univ univ:=
      ⟨α.path,fun t ht=>hl ▸ α.interior t ht,α.start,α.finish⟩
    exact actual_AL_peripheral_return_reflects_hop
      (Y:=GeneralMultibrot.CanonicalCoreArea.physicalDomain S.D (fun l=>S.H '' U.P.D l))
      (N:=GeneralMultibrot.CanonicalCoreArea.physicalF S.D (fun l=>S.H '' U.P.D l)) B.S (U.L l) num r num' r'
      (option_marks_strict F.lt) (option_marks_turn F.per) (option_marks_strict Z.lt) (option_marks_turn Z.per)
      (sortedRealMarkSet num r) (sortedRealMarkSet num' r') (fun _ _=>Iff.rfl) (fun _ _=>Iff.rfl)
      (actual_AL_one_step_mark_dictionary A M P Z U F hc l) γ δ hδ α'
      (fun t ht=>by simpa [α',←hl] using hα t ht) D.left D.right n (n+D.turn)
      (by simpa [α',hl] using hα₀) (by simpa [α',hl] using hα₁) hHop

end GeneralMultibrot.ActualALMeasuredSelection
