/- Vanishing scalar residual on a literal fixed-chart frontier
sequence implies a genuine fixed model hybrid limit. The chart's
strict operating radius persists at the limit using the exact
closed OO proximity bound. Source only. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
public import GeneralMultibrot.ActualPrimitiveFixedScalarLimitHybridCore
public import GeneralMultibrot.ActualPrimitiveChartNorm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
open GeneralMultibrot.ActualPrimitiveFixedScalarLimitHybridCore
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartNorm
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarZeroLimit
set_option maxHeartbeats 6000000

theorem actual_boundary_datum_zero_limit
    {d:ℕ}(hd:2≤d)(X:JetChart d hd)
    (D:BoundaryScalarDatum X.toCopyCorridorRoomChart)(hy:X.a≠0)
    (n:ℕ→ℕ)(σ a c:ℕ→ℂ)(L:ℕ→ℝ)
    (hp:∀j,3≤n j+1)(hσ:∀j,(σ j)^(d-1)=(d:ℂ)^(n j))
    (hCap:∀j,X.cap/2<L j)
    (ha:∀j,‖(normalizedCriticalPolynomial d (n j) (σ j)).eval (a j)‖<L j)
    (hU:∀j,IsOpen (domain (normalizedCriticalPolynomial d (n j) (σ j)) (L j) (a j)))
    (hc:∀j,c j∈closure (physicalOO (n:=n j) X (σ j) (a j) (L j)))
    (q:ℕ→ℂ→Tan d (cap d X.a X.J.symm D.e))
    (hEq:∀j,EqOn (fn (q j (c j))) (actualReturn d (n j) (σ j) (c j))
      (closure (cap d X.a X.J.symm D.e)))
    (hRes:Tendsto (fun j=>‖D.Ψ (q j (c j))‖) atTop (𝓝 0)):
    ∃s:ℕ→ℕ,StrictMono s∧∃G:ℂ→ℂ,DifferentiableOn ℂ G X.Up∧
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) G atTop X.Up∧
      ∃p:Tan d (cap d X.a X.J.symm D.e),
        EqOn (fn p) G (closure (cap d X.a X.J.symm D.e))∧p∈ball D.p₀ D.r∧D.Ψ p=0∧
        Tendsto (fun j=>q (s j) (c (s j))) atTop (𝓝 p)∧
        G 0≠0∧
        ∃K O:Set ℂ,∃H:ℂ≃ₜℂ,∃β:BeltramiCoeff,
          IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧
          (0:ℂ)∈K∧(1:ℂ)∈K∧
          (fun z:ℂ=>G 0*z) ''K⊆X.Up∧MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.model.Q∧
          IsOpen O∧((fun z:ℂ=>G 0*z) ''K)⊆O∧O⊆X.Up∧
          IsQCAnalytic H β∧H 0=0∧
          H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d X.a∧
          (∀z∈O,H (G z)=criticalIter d X.a (H z))∧
          (∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z):=by
  let V:=cap d X.a X.J.symm D.e
  have he:0<D.e:=D.Epos.trans (D.Eh.trans (D.hb.trans (D.bc.trans D.ce)))
  have hVb:Bornology.IsBounded V:=(GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice.actual_mated_open_cap hd X.connectedLabel X.J.symm he).2.2.1
  have hVo:IsOpen V:=isOpen_lt (matedGreen_continuous hd X.a X.J.symm) continuous_const
  have hVzero:(0:ℂ)∈V:=D.H0 ▸
    (GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice.actual_mated_open_cap hd X.connectedLabel X.J.symm he).2.2.2.2.2
  have hVUp:closure V⊆X.Up:=D.room.trans (subset_closure.trans X.Wsub)
  have hVW:closure V⊆closure X.model.W:=D.room.trans subset_closure
  obtain ⟨s,hs,G,hG,hConv,hSc,_⟩:=actual_physical_chart_sequence_montel hd X n σ a c L hp hCap ha hU hc
  obtain ⟨p,hpG,q',_,hEq',hT⟩:=actual_physical_return_limit_in_common_tan hd hVo hVzero
    hVb.isCompact_closure hVUp (fun j=>hσ (s j)) hSc hConv
  have hSame(j:ℕ):q' j (c (s j))=q (s j) (c (s j)):=by
    apply Subtype.ext
    ext z
    have he:fn (q' j (c (s j))) z=fn (q (s j) (c (s j))) z:=by
      rw[(hEq' j).self_of_nhds z.2,hEq (s j) z.2]
    rw[fn_of _ z.2,fn_of _ z.2] at he
    exact add_right_cancel he
  have hT':Tendsto (fun j=>q (s j) (c (s j))) atTop (𝓝 p):=hT.congr hSame
  have hD(j:ℕ):‖q j (c j)-D.p₀‖≤X.model.R:=by
    have hcOld:c j∈closure (X.model.openClass d (n j+1) (coeffScale d (n j) (σ j)) X.cap X.Up (a j)):=
      closure_mono inter_subset_left (hc j)
    obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd (hp j) X.model (coeffScale d (n j) (σ j))
      (coeff_scale_continuous _ _ _) X.cap X.Up hcOld
    have hDist:=(actual_chart_norm_pointwise d (n j+1) (coeffScale d (n j) (σ j)) X.G
      (closure X.model.W) X.model.Wcompact X.model.gcont (c j) X.model.Rpos.le).1 W.near
    apply tan_dist_le X.model.Rpos.le
    intro z hz
    rw[hEq j hz,D.base hz]
    rw[←dist_eq_norm]
    exact hDist z (hVW hz)
  have hNp:‖p-D.p₀‖≤X.model.R:=le_of_tendsto
    (hT'.sub tendsto_const_nhds).norm (Eventually.of_forall fun j=>hD (s j))
  have hp: p∈ball D.p₀ D.r:=mem_ball.2 (by rw[dist_eq_norm];exact hNp.trans_lt D.radiusSmall)
  have hZ1:Tendsto (fun j=>‖D.Ψ (q (s j) (c (s j)))‖) atTop (𝓝 (‖D.Ψ p‖)):=
    ((D.analytic p hp).continuousAt.tendsto.comp hT').norm
  have hz:D.Ψ p=0:=norm_eq_zero.1 (tendsto_nhds_unique hZ1 (hRes.comp hs.tendsto_atTop))
  obtain ⟨hG0,hCore⟩:=actual_fixed_scalar_limit_hybrid_core hd X D hy hpG hp hz
  exact ⟨s,hs,G,hG,hConv,p,hpG,hp,hz,hT',hG0,hCore⟩

end GeneralMultibrot.ActualPrimitiveBoundaryScalarZeroLimit
