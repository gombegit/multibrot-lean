/- Exact genuine selected H1 upper/lower literal gap has distinct
actual fine source holes; their target phases are precisely the
oriented H1 host names. This is BEFORE discarding corners or
assigning metric sheet tests, and holds for the same literal
proper gap, not for an arbitrary representation. Source-only. -/
module
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1800000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J:LagH1EndAtlas A M P U Z C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    (C:LagChosenModelCutCells A M)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))

local notation "B₀"=>A.time.A 0
local notation "K₀"=>relativeCoarsePhysical A M
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
local notation "H₀"=>M.marked.B.S.S

include W in
/-- The selected actual H1 oriented literal proper gap names its
actual coarse endpoint phases and two distinct physical fine
source holes. No S3 test, width estimate or upper-to-lower class
exclusion is needed as an extra premise. -/
theorem actual_AL_canonical_gap_fine_labels
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid P₀ h₀ b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (Q:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect t D q γ i₀ i₁)
    (hγ:∀r,γ r∈(A.time.A t).D):
    Q.near≠Q.far∧D.P.index Q.low=Q.near∧D.P.index Q.high=Q.far∧Q.low≠Q.high∧i₀≠i₁:=by
  let v:=actualALOrientPath Q.rev γ
  have hv:∀r,v r∈(A.time.A t).D:=fun r=>hγ (actualALOrientTime Q.rev r)
  let δ:=actualReturnPath (A.time.A t) B₀ D.R v hv
  have hAF₀:AF (physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k)) (𝓝ˢ ((A.time.A 0).H '' K₀ Q.near))
      (P₀ (a Q.k).e) (h₀ (a Q.k).e):=by
    change AF _ (physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k) (some Q.near)) _ _
    rw [←Q.e_eq]
    exact (M.marked.B.S.S).af _
  have hAF₁:AF (physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k)) (𝓝ˢ ((A.time.A 0).H '' K₀ Q.far))
      (P₀ (a Q.k).f) (h₀ (a Q.k).f):=by
    change AF _ (physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H '' K₀ k) (some Q.far)) _ _
    rw [←Q.f_eq]
    exact (M.marked.B.S.S).af _
  have h0:=actual_literal_gap_start_mem ((M.marked.coarse.compact Q.near).image (A.time.A 0).H.continuous)
    hAF₀ Q.α δ Q.literal
  obtain ⟨y,hy⟩:=(a Q.k).up H₀ Q.α.finish.1
  have hTop:Q.α.path 1=((Q.α.path 1).re:ℂ)+h₀ (a Q.k).e*Complex.I:=by
    apply Complex.ext <;> simp [Q.α.finish.2]
  rw [←hTop] at hy
  have h1:=actual_literal_gap_finish_mem ((M.marked.coarse.compact Q.far).image (A.time.A 0).H.continuous)
    hAF₁ Q.α δ (a Q.k).T (fun r hr=>((a Q.k).L.c _ (Q.α.interior r hr)).trans (Q.literal r hr)) hy
  have hPhase0:=actual_AL_selected_fine_endpoint_phase A M t D Q.low Q.near Q.γ0 h0
  have hPhase1:=actual_AL_selected_fine_endpoint_phase A M t D Q.high Q.far Q.γ1 h1
  have hNeRef:=actual_AL_H1_source_reference_distinct_coarse_ends A M P U Z C₁ L₀ L₁ J W C Q.Ref
  have hNe:Q.near≠Q.far:=by
    rw [Q.near_eq,Q.far_eq]
    cases hrev:Q.rev with
    | false=>simpa [hrev] using hNeRef
    | true=>simpa [hrev] using hNeRef.symm
  have hFine:Q.low≠Q.high:=fun he=>hNe (hPhase0.symm.trans ((congrArg D.P.index he).trans hPhase1))
  have hOrig:i₀≠i₁:=by
    intro he
    apply hFine
    rw [Q.low_eq,Q.high_eq]
    split <;> first | exact he | exact he.symm
  exact ⟨hNe,hPhase0,hPhase1,hFine,hOrig⟩

end GeneralMultibrot.ActualALMeasuredSelection
