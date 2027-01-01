/- The genuine finite jet atlas supplies all geometric and weighted
maximum inputs automatically. Only the actual scalar equations on
the selected OO closure, with their genuine zero census and small
residual overlap transfer, remain as analytic inputs. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights
public import GeneralMultibrot.ActualPrimitiveFiniteChartLocalizationLocalObs
public import GeneralMultibrot.ActualPrimitiveParameterDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights
open GeneralMultibrot.ActualPrimitiveFiniteChartLocalizationLocalObs
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualReturnDiskNormalForm (DiskCoordinates)
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.UnboundedDiskMetric.Pick
namespace GeneralMultibrot.ActualPrimitivePhysicalJetLocalCover
set_option maxHeartbeats 5000000

theorem actual_physical_jet_localization {d:ℕ}(hd:2≤d)
    {I:Type*}[Fintype I][DecidableEq I](X:I→JetChart d hd)
    (m:ℕ){κ δ:ℝ}(hκ:0<κ)(hδ:0<δ):
    ∃η>0,∀(n:ℕ)(hp:3≤n+1)(σ a:ℂ)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      {L:ℝ}(hCap:∀i,(X i).cap/2<L)
      (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L),
      let U:=domain (normalizedCriticalPolynomial d n σ) L a
      ∀(hU:IsOpen U)(D:DiskCoordinates U a)
      (C:Finset ℂ)(hC:∀v∈C,v∈U)(hCm:C.card≤m)
      (V:I→Set ℂ)(Ψ:I→ℂ→ℂ)
      (hV:∀i,IsOpen (V i))
      (hOV:∀i,closure (physicalOO (n:=n) (X i) σ a L)⊆V i)
      (hVU:∀i,V i⊆U)
      (hA:∀i c,c∈V i→(scalePolynomial d n σ).eval c≠0)
      (hΨ:∀i,AnalyticOnNhd ℂ (Ψ i) (V i))
      (hIso:∀i c,c∈V i→¬∀ᶠ z in 𝓝 c,Ψ i z=0)
      (hZero:∀i c,c∈V i→Ψ i c=0→
        c∈C∧∃k:ℕ,analyticOrderAt (Ψ i) c=k∧k≤m)
      (hTransfer:∀i c,c∈frontier (physicalOO (n:=n) (X i) σ a L)→‖Ψ i c‖<δ→
        ∃j,c∈physicalOO (n:=n) (X j) σ a L∧jetError (X j) (actualReturn d n σ c)≤1∧
          ∀ᶠ z in 𝓝 c,‖Ψ j z‖≤κ*‖Ψ i z‖),
      ∀i c,c∈closure (physicalOO (n:=n) (X i) σ a L)→‖Ψ i c‖<η→
        ∃v∈C,‖φ (D.ψ v) (D.ψ c)‖<1/2:=by
  classical
  let M:ℝ:=max κ δ⁻¹
  have hM:0<M:=hκ.trans_le (le_max_left _ _)
  have hδM:1/M≤δ:=by
    have h:=le_max_right κ δ⁻¹
    apply (div_le_iff₀ hM).2
    have he:=mul_le_mul_of_nonneg_left h hδ.le
    rw[mul_inv_cancel₀ hδ.ne'] at he
    exact by simpa[mul_comm] using he
  let b:ℝ:=M+1
  have hb:0<b:=by dsimp[b];linarith
  have hExp:M<Real.exp (2*b):=by
    have h:=Real.add_one_le_exp (2*b)
    dsimp[b] at *
    linarith
  obtain ⟨Wlo,Whi,hWeight⟩:=actual_uniform_jet_observation_weight_bounds X hb
  let η:ℝ:=(1/2:ℝ)^(m*m)/(M*Real.exp Whi/Real.exp Wlo)
  have hη:0<η:=by dsimp[η];positivity
  refine ⟨η,hη,?_⟩
  intro n hp σ a Copy L hCap ha U hU D C hC hCm V Ψ hV hOV hVU hA hΨ hIso hZero hTransfer
  let O i:=physicalOO (n:=n) (X i) σ a L
  have hGeom(i:I):=actual_physicalOO_geometry hd hp (X i) σ a (hCap i) ha hU
  have hO(i:I):IsOpen (O i):=(hGeom i).1
  have hK(i:I):IsCompact (closure (O i)):=(hGeom i).2.1
  have hLarge:∀i c,c∈frontier (O i)→
      3≤jetError (X i) (actualReturn d n σ c):=by
    intro i c hc
    exact actual_chart_frontier_jet_error_large hd (X i) n hp σ a c ⟨Copy⟩ ((hGeom i).2.2.2.2 c hc)
  let group:=fun j:JetIndex X=>j.1
  let obs:=jetObservation X n σ
  let target:=jetTarget X
  have hObs:∀i j,AnalyticOnNhd ℂ (obs j) (V i):=
    fun i j=>actual_jet_observation_analytic X n σ j (hA i)
  have hW:=hWeight n hp σ a hCap ha hU
  have hTr:∀i c,c∈frontier (O i)→‖Ψ i c‖<1/M→
    ∃j,c∈O j∧3≤GeneralMultibrot.ActualPrimitiveCommonObservationWeights.error group obs target i c∧
      GeneralMultibrot.ActualPrimitiveCommonObservationWeights.error group obs target j c≤1∧
      ∀ᶠ z in 𝓝 c,‖Ψ j z‖≤M*‖Ψ i z‖:=by
    intro i c hc hSmall
    obtain ⟨j,hj,hErr,hΨj⟩:=hTransfer i c hc (hSmall.trans_le hδM)
    refine ⟨j,hj,?_,?_,?_⟩
    · change 3≤GeneralMultibrot.ActualPrimitiveCommonObservationWeights.error
        (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) i c
      rw[actual_weighted_error_eq_jet]
      exact hLarge i c hc
    · change GeneralMultibrot.ActualPrimitiveCommonObservationWeights.error
        (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) j c≤1
      rw[actual_weighted_error_eq_jet]
      exact hErr
    · exact hΨj.mono fun z hz=>hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact actual_finite_chart_localization_local_obs hU D.ψd D.ψb.injOn D.ψb.mapsTo C hC hCm O V Ψ
    hO hK hV hOV hVU hΨ hIso hZero group obs target hObs hb hM hExp
    (fun i c hc=>(hW i c hc).1) (fun i c hc=>(hW i c hc).2) hTr
    (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)≤1)

end GeneralMultibrot.ActualPrimitivePhysicalJetLocalCover
