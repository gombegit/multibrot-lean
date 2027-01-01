/- One original complete measured horizontal leaf is exactly its
whole time-zero contact gap. Its literal analytic upper/lower
class therefore occurs in the SAME early invariant family, and
cannot be replaced by a peripheral/hop. Applying its actual H1
reference gives distinct prescribed physical coarse endpoint
labels. Source-only, pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALWholeMeasuredProper
public import GeneralMultibrot.ActualALMeasuredPhysicalInvariant
public import GeneralMultibrot.ActualALSameHostStarExclusion
public import GeneralMultibrot.ActualALLagSelectedDepthIdentity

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

/-- `R` is the caller's actual marked proper return at zero time,
not an independently chosen identity. It is pinned over its true
filled cap, then unique on its entire actual simply connected disk. -/
theorem actual_AL_zero_time_return_identity (R₀:AllTimePieceReturn A M l 0):
    EqOn R₀.R.G id (A.time.A l).D:=by
  let F:=R₀.R.G
  have hz:((A.time.A l).H 0)∈(A.time.A l).C:=(A.time.A l).HC ▸ mem_image_of_mem (A.time.A l).H (G.zero_mem l)
  refine actual_filled_marked_compositions_equal Bl (A.time.A l).Dsimply.isPathConnected.isConnected.isPreconnected
    R₀.R.diff.continuousOn continuousOn_id R₀.R.maps ?_ ((A.time.A l).CD hz) (R₀.R.cap hz) hz
  intro z hz
  simpa using R₀.R.rel z hz

/-- Both literal endpoints of the original target leaf land in the
actual named coarse compact islands; both original physical
points in the deepest cap have those same names by exact earlier
subset reflection, and no other time-zero contact occurs. -/
theorem actual_AL_zero_time_whole_contact {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell)(k₀ k₁:Fin p)
    (he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁):
    (∀r∈Ioo (0:I) 1,g.β r=D.q ell.1 (linePt ell.2 (r:ℝ)))∧
    g.β 0∈(A.time.A 0).H '' K₀ k₀∧g.β 1∈(A.time.A 0).H '' K₀ k₁∧
    g.γ 0∈(A.time.A l).H '' K₀ k₀∧g.γ 1∈(A.time.A l).H '' K₀ k₁∧
    ((0:I),(1:I))∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M 0)):=by
  have hEq:∀r∈Ioo (0:I) 1,g.β r=D.q ell.1 (linePt ell.2 (r:ℝ)):=by
    intro r hr
    rw [g.project r,g.literal r hr]
    exact ((L ell.1).endpoint_maps_eq (g.complete _ hr)).2
  let δ:Path (g.β 0) (g.β 1):=⟨g.β,rfl,rfl⟩
  let q:ℝ→ℂ:=fun t=>D.q ell.1 (linePt ell.2 t)
  have hL:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (g.β 0)):=by
    have hh:=δ.continuous_extend.continuousAt.tendsto (x:=(0:ℝ))
    rw [Path.extend_zero] at hh
    refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hEq _ ht
  have hR:Tendsto q (𝓝[<] (1:ℝ)) (𝓝 (g.β 1)):=by
    have hh:=δ.continuous_extend.continuousAt.tendsto (x:=(1:ℝ))
    rw [Path.extend_one] at hh
    refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hEq _ ht
  have hE₀:Tendsto q (𝓝[>] (0:ℝ)) (𝓝ˢ ((A.time.A 0).H '' K₀ k₀)):=by
    change Tendsto q (𝓝[>] (0:ℝ)) (physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k) (some k₀))
    rw [←he]
    exact fun O hO=>D.start ell.1 ell.2 g.leafMem O hO
  have hE₁:Tendsto q (𝓝[<] (1:ℝ)) (𝓝ˢ ((A.time.A 0).H '' K₀ k₁)):=by
    change Tendsto q (𝓝[<] (1:ℝ)) (physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k) (some k₁))
    rw [←hf]
    exact fun O hO=>D.finish ell.1 ell.2 g.leafMem O hO
  have hK₀:=actual_compact_end_limit_mem ((M.marked.coarse.compact k₀).image (A.time.A 0).H.continuous) hL hE₀
  have hK₁:=actual_compact_end_limit_mem ((M.marked.coarse.compact k₁).image (A.time.A 0).H.continuous) hR hE₁
  let J:=A.time.incAt 0 l (Nat.zero_le _)
  have hγ₀:g.γ 0∈(A.time.A l).H '' K₀ k₀:=by
    rw [←J.earlier (K₀ k₀) (M.marked.coarseSub k₀)]
    exact ⟨g.γmem 0,by rw [mem_preimage]; exact show (A.time.incAt 0 l (Nat.zero_le l)).G (g.γ 0)∈(A.time.A 0).H '' K₀ k₀ by rw [←g.project 0]; exact hK₀⟩
  have hγ₁:g.γ 1∈(A.time.A l).H '' K₀ k₁:=by
    rw [←J.earlier (K₀ k₁) (M.marked.coarseSub k₁)]
    exact ⟨g.γmem 1,by rw [mem_preimage]; exact show (A.time.incAt 0 l (Nat.zero_le l)).G (g.γ 1)∈(A.time.A 0).H '' K₀ k₁ by rw [←g.project 1]; exact hK₁⟩
  have hObs:relativeTimeObstacle A M 0=relativeCoarseUnion A M:=by
    unfold relativeTimeObstacle
    simpa using inter_eq_right.mpr (relativeCoarseUnion_sub A M)
  have hLo:K₀ k₀⊆relativeCoarseUnion A M:=subset_iUnion _ k₀
  have hHi:K₀ k₁⊆relativeCoarseUnion A M:=subset_iUnion _ k₁
  refine ⟨hEq,hK₀,hK₁,hγ₀,hγ₁,?_,?_,by norm_num,?_⟩
  · exact (image_mono (hObs.symm ▸ hLo)) hγ₀
  · exact (image_mono (hObs.symm ▸ hHi)) hγ₁
  · intro r hr hC
    have hC':g.γ r∈(A.time.A l).H '' relativeCoarseUnion A M:=hObs ▸ hC
    rw [←J.earlier _ (relativeCoarseUnion_sub A M)] at hC'
    have hβ:g.β r∈(A.time.A 0).H '' relativeCoarseUnion A M:=(g.project r).symm ▸ hC'.2
    have hIn:g.β r∈physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k):=by
      rw [hEq r hr]
      have hx:ell.2∈Ioo 0 (D.X ell.1):=g.leafMem
      have ht:(r:ℝ)∈Ioo 0 1:=hr
      exact D.rect.maps ell.1 (by simpa [linePt,FoliatedRectangleFlow.Bx,Complex.mem_reProdIm] using And.intro hx ht)
    exact hIn.2 (by rw [←image_iUnion];exact hβ)

/-- Zero-time global path in the exact invariant construction is the
original same full measured leaf, including both completed endpoints. -/
theorem actual_AL_zero_time_whole_path {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell):
    baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem (0,1)=g.β:=by
  have hId:=actual_AL_zero_time_return_identity A M (R ⟨0,by omega⟩)
  ext r
  have hArg:Icc.convexComb (0:I) (1:I) r=r:=by
    apply Subtype.ext
    rw [Icc.coe_convexComb]
    change (1-(r:ℝ))*0+(r:ℝ)*1=(r:ℝ)
    ring
  change (A.time.incAt 0 l (Nat.zero_le _)).G ((R ⟨0,by omega⟩).R.G (g.γ (Icc.convexComb (0:I) 1 r)))=g.β r
  rw [hArg,hId (g.γmem r)]
  exact (g.project r).symm

/-- The actual canonical upper/lower path is captured by the
same literal measured invariant class, not a chosen nearby class.
Peripheral and trivial/hop alternatives are excluded by the full
proper deck equality, not by desired endpoint distinction. -/
theorem actual_AL_zero_time_whole_invariant_side {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (Mrect:FullMarkedFlower H₀ (a ell.1))(hR:D.R ell.1=Mrect.M.R)
    (k₀ k₁:Fin p)(he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁)
    (F:Finset (IntrinsicClass P₀ h₀ b))
    (hEarly:∀st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M 0)),
      let δ:=baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem st
      actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ δ∨∃x∈F,actualIntrinsicPathRep l₀ u₀ x δ):
    ∃Dsrc:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F∧
      Dsrc.arc.e=some k₀∧Dsrc.arc.f=some k₁∧
      actualIntrinsicPathRep l₀ u₀ (Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)) g.β:=by
  obtain ⟨hγ,_,_,_,_,hst⟩:=actual_AL_zero_time_whole_contact A M P Z B D L R g k₀ k₁ he hf
  obtain ⟨α,hα⟩:=actual_AL_whole_measured_proper H₀ D ell.1 Mrect hR g.leafMem g.β hγ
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
    obtain ⟨hE,hF,_⟩:=actual_equal_nontrivial_path_decks H₀ (a ell.1) Dsrc.arc α β
      (fun r hr=>(hα r hr).trans (hβ r hr).symm)
      (hu.comp (actual_AL_terminal_strip_limit α)) (hβFar.comp (actual_AL_terminal_strip_limit β))
    exact ⟨Dsrc,hq.symm ▸ hX,hE.symm.trans he,hF.symm.trans hf,hq.symm ▸ hRep⟩

end GeneralMultibrot.ActualALMeasuredSelection
