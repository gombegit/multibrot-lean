/- Reconstructed retained-factor companion of verified checkpoint proof; fresh check required. -/
/- Full value-residue common physical band normalized through the
SAME existing peripheral mark. This keeps the ordinary Q0-ring,
whole band, nested small T0-ring, and its true degree-d low return
all in one record, so internal raw accesses cannot be reindexed. -/
module
public import GeneralMultibrot.ActualFullBandEndpointOrder
public import GeneralMultibrot.ActualB13NestedRingBasedLineRetained
public import GeneralMultibrot.ActualOrdinaryUniformLowReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLocalInnerEndTransport
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_value_common_marked_band_retained {d n:ℕ}(hd:2≤d)(hn:0 < n)
    {c:ℂ}(hc:c∈RepellingInfinite d){X W K Y:Set ℂ}
    (L:LittleReturn d c n)(G:ReturnGeom L)(N:CellSystem hd c 1 L X)
    (hW:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQ:IsCompact (criticalIter d c ''littleFill L))
    (hQc:IsPreconnected (criticalIter d c ''littleFill L))
    (hQf:IsPreconnected (criticalIter d c ''littleFill L)ᶜ)
    (hQn:(criticalIter d c ''littleFill L).Nontrivial)
    (hQG:criticalIter d c ''littleFill L⊆filledJuliaSet d c)
    (hQW:criticalIter d c ''littleFill L⊆W)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆criticalIter d c ''littleFill L)
    (ha:N.y∈(criticalIter d c ''littleFill L)\K)
    (hBand:physicalRayBand hd c 1 N.A N.B⊆W)
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g ''W))
    (hY:g '' (W\K)⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ (g ''K)) θ P h)
    (hpa:g N.y=p 0)
    (M:BasedPetalMark Y (g '' (criticalIter d c ''littleFill L)) (g ''K) p P h):
    let Q:=criticalIter d c ''littleFill L
    let C:=Icc N.A N.B×ˢIoo (0:ℝ) 1
    ∃A:RingCoordinates W Q,∃R:ReflectedOrdinaryEnd A.theta A.P A.h,
      ∃V:ℝ×ℝ→ℂ,ContinuousOn V C∧MapsTo V C (S A.h)∧
        (∀z∈C,A.P (V z)=physicalStrip hd c (z.2,z.1))∧
      ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S A.h)∧MapsTo J (S A.h) (S h)∧
        (∀z∈S A.h,P (J z)=g (A.P z))∧
        (∀z∈S A.h,J (z+1)=J z+1)∧
        (∀z∈S A.h,p (M.L.T' (J z))=g (A.P z))∧
        Tendsto (fun t:ℝ=>M.L.T' (J (V (N.A,t)))) (𝓝[>]0) (𝓝 0)∧
        (∀{ι:Type}{l:Filter ι}{u:ι→ℂ},(∀ᶠ i in l,u i∈S A.h)→
          (∀O∈𝓝ˢ K,∀ᶠ i in l,A.P (u i)∈O)→∀ε>0,∀ᶠ i in l,(J (u i)).im < ε)∧
      ∃ε:ℝ,0 < ε∧ε≤A.h∧∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧
        (∀x,μ (x+1)=μ x+(d:ℝ))∧∃T:ℂ→ℂ,
        DifferentiableOn ℂ T (S ε)∧MapsTo T (S ε) (S A.h)∧
        (∀z∈S ε,A.P (T z)=((criticalIter d c)^[n]) (A.P z))∧
        (∀z∈S ε,T (z+1)=T z+(d:ℂ))∧
        (∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))∧
        ∃B:RingCoordinates W K,∃Z:ℂ→ℂ,
          DifferentiableOn ℂ Z (S A.h)∧MapsTo Z (S A.h) (S B.h)∧
          (∀z∈S A.h,B.P (Z z)=A.P z)∧
          (∀z∈S A.h,Z (z+1)=Z z+1)∧
          ∃T₁:EndTransport B.P P g B.h h,∃j:ℤ,∀z∈S A.h,J z=T₁.T (Z z)+j:=by
  intro Q C
  obtain ⟨A⟩:=actual_ring_coordinates_exists hW hWs hWb hQ hQc hQf hQn hQW
  obtain ⟨R⟩:=actual_ordinary_reflected_log A.exteriorPair (show W\Q⊆Qᶜ from fun _ hz=>hz.2) A.chart
  obtain ⟨V,hVc,hVm,hVP⟩:=actual_physical_band_common_ring_lift hd hc.1 A hW hQ hQG
    one_pos N.gap.2.2.1.le hBand
  let γ:ℝ→ℂ:=fun t=>V (N.A,t)
  let ray:=completedRay hd c N.A N.y
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,N.A)) (𝓝[>]0) (𝓝 N.y):=by
    simp only[physicalStrip_eq_angle_ray];exact N.gap.1
  have hγm:MapsTo γ (Ioo 0 1) (S A.h):=fun t ht=>hVm ⟨left_mem_Icc.2 N.gap.2.2.1.le,ht⟩
  have hγc:ContinuousOn γ (Ioo 0 1):=hVc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht=>⟨left_mem_Icc.2 N.gap.2.2.1.le,ht⟩)
  have hRayc:ContinuousOn ray (Ico 0 1):=(completedRay_continuous hd hc.1 hAL).continuousOn
  have hRay0:ray 0=N.y:=by simp[ray,completedRay,extendLanding]
  have hγP:∀t∈Ioo 0 1,A.P (γ t)=ray t:=by
    intro t ht
    rw[hVP _ ⟨left_mem_Icc.2 N.gap.2.2.1.le,ht⟩]
    simp[ray,completedRay,extendLanding,ht.1]
  obtain ⟨J,hJd,hJm,hJe,hJp,hJphys,hRef,hLow,hFactor⟩:=actual_physical_nested_ring_based_line_retained hW hWs hWb
    hQ hQc hQf hQn hK hKc hKf hKn hKQ hQW A hgd hgi hgb hY hp E ha hpa M
    one_pos hγc hγm hRayc hRay0 hγP
  have hOrd:=actual_cellsystem_petal_uniform_ordinary_return hd hn hc L G N ⟨0,hn⟩ hW
    (by simpa using hQW) (by simpa using A)
  obtain ⟨ε,hε,hεh,μ,hμc,hμm,hμs,hμp,T,hTd,hTm,hTe,hTp,hLim⟩:=hOrd
  exact ⟨A,R,V,hVc,hVm,hVP,J,hJd,hJm,hJe,hJp,hJphys,hRef,hLow,
    ε,hε,hεh,μ,hμc,hμm,hμs,hμp,T,hTd,hTm,hTe,hTp,hLim,hFactor⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
