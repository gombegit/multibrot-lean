/-  Consume the genuine PcEx marked-path theorem. Exact collar
alignment forces the actual pieDomain image and inverse chart
alignment; the actual plane retraction and based cover homotopy
then identify the marked endpoints. -/
module
public import GeneralMultibrot.ActualB14PcExRetractAndExactLift
public import GeneralMultibrot.ActualB14PcExActualMarkedPathAssembly
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5200000
local notation "𝔻"=>ball (0:ℂ) 1

variable {ι:Type*}[Fintype ι]{r:ℝ}(P Q:RoundAtlas ι r)

theorem actual_aligned_inverse_low (G:ℂ≃ₜℂ)
    (hG:∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z)):
    ∀i z,z∈PcExClosedLow Q i→G.symm z=(PcExCoord P i).symm (PcExCoord Q i z):=by
  intro i z hz
  let x:=(PcExCoord P i).symm (PcExCoord Q i z)
  have hEq:PcExCoord P i x=PcExCoord Q i z:=(PcExCoord P i).apply_symm_apply _
  have hx:x∈PcExClosedLow P i:=by
    cases i with
    | none=>change 1≤‖PcExCoord P none x‖;rw[hEq];exact hz
    | some j=>change ‖PcExCoord P (some j) x‖≤1;rw[hEq];exact hz
  apply G.injective
  rw[G.apply_symm_apply,hG i x hx,hEq,(PcExCoord Q i).symm_apply_apply]

theorem actual_aligned_maps_pieDomain (hr:1<r)(G:ℂ≃ₜℂ)
    (hG:∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z)):
    MapsTo G (pieDomain P.A P.B r) (pieDomain Q.A Q.B r):=by
  have hI:=actual_aligned_inverse_low P Q G hG
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  intro z hz
  constructor
  · by_contra! he
    have h:=hI none (G z) (show G z∈PcExClosedLow Q none from hr.le.trans he)
    change G.symm (G z)=P.A.symm (Q.A (G z)) at h
    rw[G.symm_apply_apply] at h
    have he':P.A z=Q.A (G z):=(congrArg P.A h).trans (P.A.apply_symm_apply _)
    rw[←he'] at he
    exact (not_lt_of_ge he) hz.1
  · intro i
    by_contra! he
    have h:=hI (some i) (G z) (show G z∈PcExClosedLow Q (some i) from he.trans hr'.le)
    change G.symm (G z)=(P.B i).symm (Q.B i (G z)) at h
    rw[G.symm_apply_apply] at h
    have he':P.B i z=Q.B i (G z):=(congrArg (P.B i) h).trans ((P.B i).apply_symm_apply _)
    rw[←he'] at he
    exact (not_lt_of_ge he) (hz.2 i)

theorem actual_aligned_collar_formula (hr:1<r)(G:ℂ≃ₜℂ)
    (hG:∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z)):
    ∀i w,1/r<‖w‖→‖w‖≤1→G (pieCollar P.A P.B i w)=pieCollar Q.A Q.B i w:=by
  intro i w hw hw'
  cases i with
  | none=>
    have h0:‖w‖≠0:=( (one_div_pos.2 (zero_lt_one.trans hr)).trans hw).ne'
    have hw0:0<‖w‖:=lt_of_le_of_ne (norm_nonneg _) h0.symm
    have h:=hG none (P.A.symm w⁻¹) (show 1≤‖P.A (P.A.symm w⁻¹)‖ by rw[P.A.apply_symm_apply,norm_inv];exact (one_le_inv₀ hw0).2 hw')
    simpa [PcExCoord,pieCollar] using h
  | some i=>
    have h:=hG (some i) ((P.B i).symm w) (show ‖P.B i ((P.B i).symm w)‖≤1 by simpa using hw')
    simpa [PcExCoord,pieCollar] using h

/-- The actual PcEx map with the originally selected path tuple.
The two universal covers are not reselected after the comparison. -/
theorem actual_PcEx_relative_map_producer (hr:1<r)(F:ℂ≃ₜℂ)
    {bF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F bF)
    (hPQ:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P i) β)
    (hQQ:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord Q i) β)
    (hMark:∀i,F ((PcExCoord P i).symm 0)=(PcExCoord Q i).symm 0)
    (τ τ':ι→ℝ→ℂ)
    (hτ:∀i,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some i)) (τ i))
    (hτ':∀i,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some i)) (τ' i))
    (hAccess:PcExExteriorAccessExtension P Q F τ τ')
    (A B:MarkedRegion (ι:=Option ι) r)
    (hA:A.O=pieDomain P.A P.B r)(hB:B.O=pieDomain Q.A Q.B r)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)
    (hA0:A.p 0=A.φ none 1)(hB0:B.p 0=B.φ none 1)
    (hU0:A.u none=0)(hV0:B.u none=0)
    (hU:∀i,∃u:ℝ→ℂ,FullPath 𝔻 0 (A.u (some i)) u∧EqOn (A.p∘u) (τ i) (Icc 0 1))
    (hV:∀i,∃v:ℝ→ℂ,FullPath 𝔻 0 (B.u (some i)) v∧EqOn (B.p∘v) (τ' i) (Icc 0 1)):
    ∃K:ℝ,∃D:RelativeMap A.toRegion B.toRegion K,∀i,D.L (A.u i)=B.u i:=by
  obtain ⟨G,β,hG,hLow,hClass⟩:=actual_PcEx_from_actual_marked_access_classes P Q hr F hF hPQ hQQ hMark τ τ' hτ hτ' hAccess
  have hI:=actual_aligned_inverse_low P Q G hLow
  have hMap:MapsTo G A.O B.O:=by rw[hA,hB];exact actual_aligned_maps_pieDomain P Q hr G hLow
  have hIMap:MapsTo G.symm B.O A.O:=by rw[hA,hB];exact actual_aligned_maps_pieDomain Q P hr G.symm hI
  have hCol:=actual_aligned_collar_formula P Q hr G hLow
  have hICol:=actual_aligned_collar_formula Q P hr G.symm hI
  have hBase:B.p 0=G (A.p 0):=by
    rw[hA0,hB0,hφ,hψ]
    exact (hCol none 1 (by rw[norm_one,div_lt_iff₀ (zero_lt_one.trans hr)];simpa) (by simp)).symm
  have hBase':A.p 0=G.symm (B.p 0):=by rw[hBase,G.symm_apply_apply]
  have h0:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  obtain ⟨L,hLc,hLm,hLe,hL0⟩:=actual_lift_convex B.cover B.opn (convex_ball (0:ℂ) 1)
    (G.continuous.continuousOn.comp A.cover.diff.continuousOn A.cover.maps) (hMap.comp A.cover.maps) h0 h0 hBase
  obtain ⟨J,hJc,hJm,hJe,hJ0⟩:=actual_lift_convex A.cover A.opn (convex_ball (0:ℂ) 1)
    (G.symm.continuous.continuousOn.comp B.cover.diff.continuousOn B.cover.maps) (hIMap.comp B.cover.maps) h0 h0 hBase'
  have hJL:∀z∈𝔻,J (L z)=z:=lift_eq (q:=A.p) (convex_ball (0:ℂ) 1).isPreconnected (hJc.comp hLc hLm) continuous_id.continuousOn
    (fun z hz=>A.cover.inj_near (mem_ball1.1 (hJm (hLm hz)))) (fun z hz=>by change A.p (J (L z))=A.p z;rw[hJe _ (hLm hz),Function.comp_apply,hLe _ hz,Function.comp_apply,G.symm_apply_apply])
    h0 (by change J (L 0)=0;rw[hL0,hJ0])
  have hLJ:∀z∈𝔻,L (J z)=z:=lift_eq (q:=B.p) (convex_ball (0:ℂ) 1).isPreconnected (hLc.comp hJc hJm) continuous_id.continuousOn
    (fun z hz=>B.cover.inj_near (mem_ball1.1 (hLm (hJm hz)))) (fun z hz=>by change B.p (L (J z))=B.p z;rw[hLe _ (hJm hz),Function.comp_apply,hJe _ hz,Function.comp_apply,G.apply_symm_apply])
    h0 (by change L (J 0)=0;rw[hJ0,hL0])
  obtain ⟨γ,hGi,hγ⟩:=actual_qc_inversion_K hG
  have hGeq:hG.1.1.homeomorph (⇑G)=G:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  rw[hGeq] at hGi
  let D:RelativeMap A.toRegion B.toRegion β.K:={
    H:=G,I:=G.symm,L:=L,J:=J,
    hH:=G.continuous.continuousOn,hI:=G.symm.continuous.continuousOn,mH:=hMap,mI:=hIMap,
    invH:=fun z _=>G.symm_apply_apply z,invI:=fun z _=>G.apply_symm_apply z,
    qH:=fun z _=>⟨G,β,hG,le_rfl,Filter.Eventually.of_forall fun _=>rfl⟩,qI:=fun z _=>⟨G.symm,γ,hGi,hγ,Filter.Eventually.of_forall fun _=>rfl⟩,
    collarH:=by simpa only[hφ,hψ] using hCol,collarI:=by simpa only[hφ,hψ] using hICol,
    hL:=hLc,hJ:=hJc,mL:=hLm,mJ:=hJm,pinL:=hL0,pinJ:=hJ0,sqL:=hLe,sqJ:=hJe,invL:=hJL,invJ:=hLJ}
  refine ⟨β.K,D,?_⟩
  rintro (_|i)
  · change L (A.u none)=B.u none;rw[hU0,hV0,hL0]
  · obtain ⟨u,hu,huEq⟩:=hU i
    obtain ⟨v,hv,hvEq⟩:=hV i
    have hEq0:G (PcExRim P none)=PcExRim Q none:=by simpa only[pieCollar,inv_one,PcExRim,PcExCoord] using hCol none 1 (by rw[norm_one,div_lt_iff₀ (zero_lt_one.trans hr)];simpa) (by simp)
    have hEq1:G (PcExRim P (some i))=PcExRim Q (some i):=hCol (some i) 1 (by rw[norm_one,div_lt_iff₀ (zero_lt_one.trans hr)];simpa) (by simp)
    have hτG:FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some i)) (G∘τ i):=by
      have h:=(hτ i).compOn G.continuous.continuousOn (actual_aligned_maps_pieDomain P Q hr G hLow)
      rwa[hEq0,hEq1] at h
    have hPiece:=actual_pcEx_retract_piece_class Q hr hτG (hτ' i) (by simpa only[pieCollar,inv_one,PcExRim,PcExCoord] using actual_pcEx_marked_rim_core Q hr none)
      (actual_pcEx_marked_rim_core Q hr (some i)) (hClass i)
    have hLu:FullPath 𝔻 0 (L (A.u (some i))) (L∘u):=by
      have h:=hu.compOn hLc hLm
      simpa only[hL0] using h
    have hLuEq:EqOn (B.p∘ L∘u) (G∘τ i) (Icc 0 1):=by
      intro t ht;change B.p (L (u t))=G (τ i t);rw[hLe _ (hu.2.1 ht),←huEq ht];rfl
    have hPiece':Lnd B.O (G∘τ i) (τ' i):=by rwa[hB]
    exact actual_piece_homotopy_lift_same_endpoint B.opn B.cover hLu hv hLuEq hvEq hPiece'

end GeneralMultibrot.ActualB14PieceQc
