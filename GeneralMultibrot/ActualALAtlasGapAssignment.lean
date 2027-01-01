/- Actual complete gap classification in any chosen marked coarse
or fine physical sewn end system. Both endpoint holes, actual
universal lift and complete sorted marks are used, while the dummy
outer index never enters the intrinsic class witnesses.
Reconstructed source; pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALAllTimeCuspProjection
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.ActualALAllTimeLightMass
public import GeneralMultibrot.ActualALInnerWideClassImage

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
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.LittleReturnGeometry
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

theorem actual_AL_complete_inner_atlas_gap {d m b:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y K₀:Set ℂ}(A:FilledEnd Y K₀)(K Mk:Fin m→Set ℂ)
    (B:MarkedSystem A.D (fun k=>A.H '' K k))
    (hK:∀k,IsCompact (K k))(hKF:∀k,K k⊆filledJuliaSet d c)(hMk:∀k,Mk k⊆K k)
    (num:Fin m→ℕ)(r:Fin m→ℕ→ℝ)(hb:0<b)
    (hNum:∀k,0<num k∧num k≤b)(hr:∀k v,v<num k → r k v<r k (v+1))(hper:∀k,r k (num k)=r k 0+1)
    (hMark:∀k x,x∈actualSewnRealRayMarks hd c (Mk k) A.H (B.refl k)↔∃v:Fin (num k),∃n:ℤ,x=r k v+n)
    (γ:C(I,ℂ))(h₀:γ 0∈A.H '' (⋃k,K k))(h₁:γ 1∈A.H '' (⋃k,K k))
    (hInt:∀t∈Ioo (0:I) 1,γ t∈A.D\A.H '' (⋃k,K k))
    (hNo:∀t:I,γ t∉A.H '' (⋃k,Mk k)):
    InnerTrivialOrHopRep (P:=B.P) (h:=B.h) (b:=b)
      (paddedLo (optionMarkNum num) (optionMarkList r)) (paddedHi (optionMarkNum num) (optionMarkList r)) γ∨
      ∃x:IntrinsicClass B.P B.h b,InnerEssentialClass (optionMarkNum num) (optionMarkList r) x∧
        actualIntrinsicPathRep (paddedLo (optionMarkNum num) (optionMarkList r))
          (paddedHi (optionMarkNum num) (optionMarkList r)) x γ:=by
  let U:=physicalDomain A.D (fun k=>A.H '' K k)
  have hU:U=A.D\A.H '' (⋃k,K k):=by rw [image_iUnion];rfl
  have hUo:IsOpen U:=hU.symm ▸ A.Dopen.sdiff ((isCompact_iUnion hK).image A.H.continuous).isClosed
  rw [image_iUnion] at h₀ h₁
  obtain ⟨i,hi⟩:=mem_iUnion.mp h₀
  obtain ⟨j,hj⟩:=mem_iUnion.mp h₁
  have hNo₀:γ 0∉A.H '' Mk i:=fun h=>hNo 0 (image_mono (subset_iUnion Mk i) h)
  have hNo₁:γ 1∉A.H '' Mk j:=fun h=>hNo 1 (image_mono (subset_iUnion Mk j) h)
  have hSide(k:Fin m):U⊆(A.H ''K k)ᶜ:=fun z hz hz' =>hz.2 (mem_iUnion.2 ⟨k,hz'⟩)
  have hBound:∀e,optionMarkNum num e≤b:=by
    intro e;cases e with
    | none=>exact hb
    | some k=>exact (hNum k).2
  let γ₀:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  exact actual_AL_completed_inner_intrinsic_gap hd hc A.H (hK i) (hK j) (hKF i) (hKF j)
    (hMk i) (hMk j) B.S hUo (by simp:some i≠none) (by simp:some j≠none)
    (B.ext i) (B.ext j) (hSide i) (hSide j) (B.refl i) (B.refl j)
    (optionMarkNum num) (optionMarkList r) hBound (option_marks_strict hr) (option_marks_turn hper)
    (hNum i).1 (hNum j).1 (hr i) (hr j) (hper i) (hper j) (hMark i) (hMark j)
    γ₀ hi hNo₀ hj hNo₁ (fun t ht=>(show γ t∈U from hU.ge (hInt t ht)))

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
  (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
  (B:CoherentCoarseTimeAtlas A.time (relativeCoarsePhysical A M) (relativeCoarseMark A M P) M.marked.B.S Z.num Z.r)

local notation "p"=>towerPeriod 1 T'.relative (i+1)

/-- One actual coarse time piece is assigned before width testing.
The returned path is the same literal original contact gap and
both real ordinary labels refer to the selected local marked chart. -/
theorem actual_AL_time_gap_class (hc:c∈RepellingInfinite d)
    {l t:ℕ}(ht:t≤l)(R:AllTimePieceReturn A M l t)
    (γ β:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)
    (hβ:∀v,β v=(A.time.incAt 0 l (Nat.zero_le l)).G (γ v))
    (hNo:∀v,β v∉deepTimeCuspProjection A M P l)
    (st:I×I)(hst:st∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t))):
    let δ:=actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R (literalGap γ st)
      (fun v=>hγ (Icc.convexComb st.1 st.2 v))
    InnerTrivialOrHopRep (P:=(B.B (l-t)).P) (h:=(B.B (l-t)).h) (b:=b)
      (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r (l-t))))
      (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r (l-t)))) δ∨
    ∃x:IntrinsicClass (B.B (l-t)).P (B.B (l-t)).h b,
      InnerEssentialClass (optionMarkNum Z.num) (optionMarkList (B.r (l-t))) x∧
      actualIntrinsicPathRep
        (paddedLo (optionMarkNum Z.num) (optionMarkList (B.r (l-t))))
        (paddedHi (optionMarkNum Z.num) (optionMarkList (B.r (l-t)))) x δ:=by
  intro δ
  let n:=towerPeriod base T.q (j+1)
  have hb:0<b:=by have hq:=T'.bound (i+1);omega
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled G.per.1 A.support.P.L
    (mem_littleCycle.2 ⟨0,G.per.1,z,hz,by simp⟩)
  have hK(k:Fin p):relativeCoarsePhysical A M k⊆filledJuliaSet d c:=
    (M.marked.coarseSub k).trans ((A.capSub 0).trans hGlobal)
  obtain ⟨hp,hX,h₀,h₁,hY⟩:=R.literal_gap A M γ hγ st hst
  have hNo':∀v,δ v∉(A.time.A (l-t)).H '' (⋃k,relativeCoarseMark A M P k):=by
    intro v
    rw [coarse_mark_union A M P,←relativeTimeCusp_zero A M P]
    exact actual_AL_deep_cusp_avoids_returned_marks A M P (s:=0) (by omega) R γ β hγ hβ hNo
      (Icc.convexComb st.1 st.2 v)
  exact actual_AL_complete_inner_atlas_gap hd hc.1 (A.time.A (l-t))
    (relativeCoarsePhysical A M) (relativeCoarseMark A M P) (B.B (l-t))
    M.marked.coarse.compact hK (fun k=>singleton_subset_iff.2 (P.bMem k)) Z.num (B.r (l-t))
    hb (fun k=>⟨Z.pos k,(Z.bound k).trans (T'.bound (i+1)).2⟩) (B.lt _) (B.per _) (B.mark _)
    δ h₀ h₁ hY hNo'

end GeneralMultibrot.ActualALMeasuredSelection
