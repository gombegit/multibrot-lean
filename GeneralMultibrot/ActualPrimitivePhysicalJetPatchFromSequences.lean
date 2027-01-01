/- Literal physical jet localization in the actual fixed parameter
domains. Only cofinal sequence conclusions are required; the actual
weighted maximum handles empty charts and local observations. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveSequentialScalarPatchBudget
public import GeneralMultibrot.ActualPrimitivePhysicalJetLocalCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitivePhysicalJetLocalCover
open GeneralMultibrot.ActualPrimitiveSequentialScalarPatchBudget
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualReturnDiskNormalForm (DiskCoordinates)
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples (actualReturn)
namespace GeneralMultibrot.ActualPrimitivePhysicalJetPatchFromSequences
set_option maxHeartbeats 5000000

theorem actual_physical_jet_patch_from_cofinal_sequences
    {d:ℕ}(hd:2≤d){I S:Type*}[Fintype I][DecidableEq I]
    (X:I→JetChart d hd)(n:S→ℕ)(hp:∀u,3≤n u+1)
    (σ a:S→ℂ)(Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u))
    (L:S→ℝ)(hCap:∀u i,(X i).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (D:∀u,DiskCoordinates (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)) (a u))
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    (C:S→Finset ℂ)(m:ℕ)
    (hC:∀u z,z∈C u→z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))
    (hCm:∀u,(C u).card≤m)
    (V:S→I→Set ℂ)(Ψ:S→I→ℂ→ℂ)
    (hV:∀u i,IsOpen (V u i))
    (hOV:∀u i,closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))⊆V u i)
    (hVU:∀u i,V u i⊆domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))
    (hA:∀u i z,z∈V u i→(scalePolynomial d (n u) (σ u)).eval z≠0)
    (hΨ:∀u i,AnalyticOnNhd ℂ (Ψ u i) (V u i))
    (hIso:∀u i z,z∈V u i→¬∀ᶠ w in 𝓝 z,Ψ u i w=0)
    (hZero:∀u i z,z∈V u i→Ψ u i z=0→z∈C u∧∃k:ℕ,analyticOrderAt (Ψ u i) z=k∧k≤m)
    {Y:Type*}[PseudoMetricSpace Y](B:S→Type*)
    (label:∀u,B u→Y)(point:∀u,B u→ℂ)(y:Y)
    (hTransSeq:∀(u:ℕ→S)(i:ℕ→I)(z:ℕ→ℂ),
      (∀k,z k∈frontier (physicalOO (n:=n (u k)) (X (i k)) (σ (u k)) (a (u k)) (L (u k))))→
      Tendsto (fun k=>‖Ψ (u k) (i k) (z k)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃s:ℕ→ℕ,Tendsto s atTop atTop∧
      ∀ᶠ k in atTop,∃j:I,z (s k)∈physicalOO (n:=n (u (s k))) (X j) (σ (u (s k))) (a (u (s k))) (L (u (s k)))∧
        jetError (X j) (actualReturn d (n (u (s k))) (σ (u (s k))) (z (s k)))≤1∧
        ∀ᶠ w in 𝓝 (z (s k)),‖Ψ (u (s k)) j w‖≤κ*‖Ψ (u (s k)) (i (s k)) w‖)
    (hSelectSeq:∀(u:ℕ→S)(z:∀k,B (u k)),
      Tendsto (fun k=>label (u k) (z k)) atTop (𝓝 y)→
      ∃s:ℕ→ℕ,Tendsto s atTop atTop∧∀ε>0,∀ᶠ k in atTop,∃i:I,
        point (u (s k)) (z (s k))∈closure (physicalOO (n:=n (u (s k))) (X i) (σ (u (s k))) (a (u (s k))) (L (u (s k))))∧
        ‖Ψ (u (s k)) i (point (u (s k)) (z (s k)))‖<ε):
    ∃V₀:Set Y,IsOpen V₀∧y∈V₀∧∀u,
      ∃C':Finset ℂ,C'.card≤m∧(∀z∈C',z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))∧
      ∀z:B u,label u z∈V₀→∃v∈C',‖φ ((D u).ψ v) ((D u).ψ (point u z))‖≤1/2:=by
  let O (u:S) (i:I):=physicalOO (n:=n u) (X i) (σ u) (a u) (L u)
  let group:=fun j:GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights.JetIndex X=>j.1
  let obs:=fun u=>GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights.jetObservation X (n u) (σ u)
  let target:=GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights.jetTarget X
  have hLarge:∀u i z,z∈frontier (O u i)→3≤jetError (X i) (actualReturn d (n u) (σ u) z):=by
    intro u i z hz
    have hGeom:=actual_physicalOO_geometry hd (hp u) (X i) (σ u) (a u) (hCap u i) (ha u) (hU u)
    exact actual_chart_frontier_jet_error_large hd (X i) (n u) (hp u) (σ u) (a u) z ⟨Copy u⟩
      (hGeom.2.2.2.2 z hz)
  have hErr:∀u i z,GeneralMultibrot.ActualPrimitiveCommonObservationWeights.error group (obs u) target i z=
      jetError (X i) (actualReturn d (n u) (σ u) z):=by
    intro u i z
    exact GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights.actual_weighted_error_eq_jet X (n u) (σ u) i z
  obtain ⟨κ,hκ,hTransfer⟩:=actual_uniform_scalar_transfer_from_cofinal_sequences O Ψ group obs target
    (by
      intro u i z hF hLim
      obtain ⟨κ,hκ,s,hs,hTr⟩:=hTransSeq u i z hF hLim
      refine ⟨κ,hκ,s,hs,?_⟩
      filter_upwards[hTr] with k hk
      obtain ⟨j,hj,hE,hRatio⟩:=hk
      exact ⟨j,hj,by rw[hErr];exact hLarge _ _ _ (hF (s k)),
        by rw[hErr];exact hE,hRatio⟩)
  have hδ:0<1/κ:=one_div_pos.2 hκ
  obtain ⟨η,hη,hLoc⟩:=actual_physical_jet_localization hd X m hκ hδ
  obtain ⟨V₀,hVo,hy,hSmall⟩:=actual_selected_smallness_patch_from_sequences B label point O Ψ y hSelectSeq η hη
  refine ⟨V₀,hVo,hy,fun u=>⟨C u,hCm u,hC u,?_⟩⟩
  intro z hz
  obtain ⟨i,hi,hRes⟩:=hSmall u z hz
  obtain ⟨v,hv,hNear⟩:=hLoc (n u) (hp u) (σ u) (a u) (Copy u) (hCap u) (ha u)
    (hU u) (D u) (C u) (hC u) (hCm u) (V u) (Ψ u) (hV u) (hOV u)
    (hVU u) (hA u) (hΨ u) (hIso u) (hZero u)
    (by
      intro i w hw hRes
      obtain ⟨j,hj,_,hE,hRatio⟩:=hTransfer u i w hw hRes
      exact ⟨j,hj,by rw[←hErr];exact hE,hRatio⟩)
    i (point u z) hi hRes
  exact ⟨v,hv,hNear.le⟩
end GeneralMultibrot.ActualPrimitivePhysicalJetPatchFromSequences
