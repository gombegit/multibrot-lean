/- Same selected time piece and same prescribed analytic S3
return, with its literal source lift at the earlier tested depth.
The checked genuine nested filled-return square gives exact
equality of continuous COMPLETE paths, not only quotient classes
or physical projection. Compact contacts and all affine labels
are preserved by the exact earlier inclusion. Source pending. -/
module
public import GeneralMultibrot.ActualALLagH1SelectedRegistryModelReference
public import GeneralMultibrot.ActualALGlobalTimePieces
public import GeneralMultibrot.ActualALCoherentLeafTower
public import GeneralMultibrot.ActualNestedTimePieceGapTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualNestedFilledReturnSquare
open GeneralMultibrot.ActualNestedTimePieceGapTransport GeneralMultibrot.ActualFilledReturnCommutation
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
open GeneralMultibrot.CanonicalFullContinuum (actualContactGaps)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

/-- The actual marked compact cap pins completely any alternative
representative of the same genuine marked physical return on the
whole source filled disk. No global injectivity of Q is used. -/
theorem actual_AL_same_marked_return_map {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}{d e:ℕ}
    (R:MarkedReturn A B F d)(S:MarkedReturn A B F e)(hC:A.C.Nonempty):
    EqOn R.G S.G A.D:=by
  obtain ⟨z,hz⟩:=hC
  refine actual_filled_marked_compositions_equal B A.Dsimply.isPathConnected.isConnected.isPreconnected
    R.diff.continuousOn S.diff.continuousOn R.maps ?_ (A.CD hz) (R.cap hz) (S.cap hz)
  intro w hw
  rw [R.rel _ hw,S.rel _ hw]

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    {l t:ℕ}(ht:t≤l)(R:AllTimePieceReturn A M l t)(D:RelativeFineTimeData A M t)

local notation "Al"=>A.time.A l
local notation "At"=>A.time.A t
local notation "Ar"=>A.time.A (l-t)
local notation "B₀"=>A.time.A 0
local notation "Jt"=>A.time.incAt t l ht
local notation "Jr"=>A.time.incAt 0 (l-t) (Nat.zero_le _)

/-- The two actual analytic maps used for S3 agree on the literal
chosen source path: first restrict to the earlier true depth t
and apply its own fixed return, or apply the deep t-step return
and then its earlier inclusion. -/
theorem actual_AL_selected_depth_return_square:
    EqOn (D.R.G∘(A.time.incAt t l ht).G) ((Jr).G∘R.R.G) (A.time.A l).D:=by
  have hF:MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (G.K t) (G.K 0):=by
    simpa only [Nat.zero_add] using (actual_AL_time_cap_return A (s:=0) (t:=t))
  exact actual_nested_filled_return_square Al Ar At B₀
    (G.nested_caps ht) (G.nested_caps (Nat.zero_le _)) Jt Jr R.R D.R ⟨0,G.zero_mem t⟩ hF

def actualSelectedDepthPath (γ:C(I,ℂ))(hγ:∀u,γ u∈(A.time.A l).D):C(I,ℂ):=
  actual_nested_path Al At Jt γ hγ

theorem actual_AL_selected_depth_path_mem (γ:C(I,ℂ))(hγ:∀u,γ u∈(A.time.A l).D):
    ∀u,actualSelectedDepthPath A ht γ hγ u∈(A.time.A t).D:=
  fun u=>(A.time.incAt t l ht).maps (hγ u)

/-- BOTH actual fine compact endpoints, the entire literal affine
gap and the actual return projection used by the invariant class
are identical to those in the SAME analytic S3 metric atlas. -/
theorem actual_AL_selected_depth_gap_identity (γ:C(I,ℂ))(hγ:∀u,γ u∈(A.time.A l).D)
    (st:I×I)(hst:st∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t))):
    let δ:=actualSelectedDepthPath A ht γ hγ
    let β:=literalGap δ st
    st∈actualContactGaps (δ⁻¹'((A.time.A t).H ''relativeTimeObstacle A M t))∧
    (∀u,β u∈(A.time.A t).D)∧
    (∀u∈Ioo (0:I) 1,β u∈actualSewnFineDomain A M t D)∧
    (∃i₀ i₁:Fin D.P.m,β 0∈actualSewnFineHole A M t D i₀∧
      β 1∈actualSewnFineHole A M t D i₁)∧
    ∀u,D.R.G (β u)=baseTimePiece A M R γ hγ st u:=by
  intro δ β
  let K:=relativeTimeObstacle A M t
  have hK:K⊆G.K t:=inter_subset_left
  have hTimes:γ⁻¹'((A.time.A l).H ''K)=δ⁻¹'((A.time.A t).H ''K):=
    actual_nested_contact_times Al At Jt K hK γ hγ
  have hst':st∈actualContactGaps (δ⁻¹'((A.time.A t).H ''K)):=hTimes ▸ hst
  have hD:∀u,β u∈(A.time.A t).D:=fun u=>(A.time.incAt t l ht).maps (hγ (Icc.convexComb st.1 st.2 u))
  have hI:∀u∈Ioo (0:I) 1,β u∈(A.time.A t).D\((A.time.A t).H ''K):=by
    intro u hu
    exact ⟨hD u,hst'.2.2.2 _ (GeneralMultibrot.CanonicalFullContinuum.actual_contact_affine_mem_open hst'.2.2.1 hu)⟩
  have hUnion:(⋃k,actualSewnFineHole A M t D k)=(A.time.A t).H ''K:=D.P.sewnUnion
  have h0:β 0∈(A.time.A t).H ''K:=by
    change δ (Icc.convexComb st.1 st.2 0)∈_
    simp only [Icc.convexComb_zero]
    exact hst'.1
  have h1:β 1∈(A.time.A t).H ''K:=by
    change δ (Icc.convexComb st.1 st.2 1)∈_
    simp only [Icc.convexComb_one]
    exact hst'.2.1
  obtain ⟨i₀,hi₀⟩:=mem_iUnion.1 (hUnion.symm ▸ h0)
  obtain ⟨i₁,hi₁⟩:=mem_iUnion.1 (hUnion.symm ▸ h1)
  refine ⟨hst',hD,fun u hu=>(actual_AL_selected_fine_domain_eq A M t D).symm ▸ hI u hu,⟨i₀,i₁,hi₀,hi₁⟩,?_⟩
  intro u
  exact actual_AL_selected_depth_return_square A M ht R D (hγ (Icc.convexComb st.1 st.2 u))

/-- This is the literal earlier analytic leaf of the SAME chosen
measured rectangle, including its affine tested gap. It is not an
arbitrary continuous representative of that same intrinsic class. -/
theorem actual_AL_selected_depth_lifted_leaf_identity
    {X:ℝ}{q:ℂ→ℂ}{F:Set ℂ}(H:CoherentLeafTower A.time X q F)
    (x:ℝ)(γ:C(I,ℂ))(hγ:∀u,γ u∈(A.time.A l).D)
    (hComp:∀u∈Ioo (0:ℝ) 1,linePt x u∈(H.L l).Good)
    (hγEq:∀u∈Ioo (0:I) 1,γ u=(H.L l).endpoint (linePt x u)):
    let δ:=actualSelectedDepthPath A ht γ hγ
    (∀u∈Ioo (0:ℝ) 1,linePt x u∈(H.L t).Good)∧
    ∀u∈Ioo (0:I) 1,δ u=(H.L t).endpoint (linePt x u):=by
  intro δ
  refine ⟨fun u hu=>H.earlierGood t l ht (hComp u hu),?_⟩
  intro u hu
  change (A.time.incAt t l ht).G (γ u)=(H.L t).endpoint (linePt x u)
  rw [hγEq u hu]
  exact H.earlierEndpoint t l ht (hComp _ hu)

end GeneralMultibrot.ActualALMeasuredSelection
