/- Canonical based peripheral line through a physically embedded
source petal neighborhood. The local inclusion f is holomorphic
and injective only there, which is enough: normalize its true
image ring and compare the two low-end strip transports at the
same physical fixed dividing point. No global injectivity of
the nonproper filled inclusion is required. -/
module
public import GeneralMultibrot.ActualPetalCanonicalLine
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_petal_image_based_line {U K C Y:Set ℂ}
    (B:RingCoordinates U K)(hU:IsOpen U)(hUs:IsSimplyConnected U)(hKU:K⊆U)
    (hC:IsCompact C)(hCc:IsPreconnected C)(hCf:IsPreconnected Cᶜ)(hCn:C.Nontrivial)
    {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f U)(hfi:InjOn f U)
    (hfb:IsBounded (f '' U))(hKC:f '' K=C)(hSub:f '' (U\K)⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ C) θ P h)
    (T:EndTransport B.P P f B.h h)(L:ActualLiftedEnd p P h)
    {a:ℂ}(ha:a∈S B.h)(hA:f (B.P a)=p 0)(hPin:L.T' (T.T a)=0):
    ∃A:RingCoordinates (f '' U) C,∃R:EndTransport A.P P id A.h h,
      ∃L':ActualLiftedEnd p P h,∃b∈S A.h,
        A.P b=p 0∧L'.T' (R.T b)=0∧
        ∃n:ℤ,∀z∈S h,L.T' z=L'.T' (z+n):=by
  let W:=f '' U
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hfd hfi
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hU hUs hfd hfi
  have hCW:C⊆W:=hKC ▸ image_mono hKU
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hfb hC hCc hCf hCn hCW
  have hImg:f '' (U\K)=W\C:=by
    ext z;constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨mem_image_of_mem f hx.1,?_⟩
      intro hz
      obtain ⟨y,hy,he⟩:=hKC.symm ▸ hz
      exact hx.2 (hfi (hKU hy) hx.1 he ▸ hy)
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun h=>hn (hKC ▸ mem_image_of_mem _ h)⟩,rfl⟩
  have hFm:MapsTo f (U\K) (W\C):=hImg ▸ mapsTo_image _ _
  have hCap:MapsTo f K C:=hKC ▸ mapsTo_image _ _
  have hEnd:=actual_local_physical_cover_end_approach hU sdiff_subset hKU hfd.continuousOn hCap B.chart.af
  have hLoc:∃τ>0,InjOn f (B.P '' S τ):=by
    refine ⟨B.h/2,half_pos B.chart.af.h_pos,hfi.mono ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (B.chart.af.maps (CanonicalIdeal.half_sub B.chart.af.h_pos hw)).1
  obtain ⟨J⟩:=actual_inner_end_transport_from_local_injectivity B.chart A.chart
    (hfd.mono sdiff_subset) hFm hEnd hLoc
  have hWY:W\C⊆Y:=hImg ▸ hSub
  obtain ⟨R⟩:=actual_inner_end_transport_from_local_injectivity A.chart E differentiableOn_id
    (fun z hz=>hWY hz) (fun O hO=>A.chart.af.low O hO)
    ⟨A.h/2,half_pos A.chart.af.h_pos,fun x hx y hy H=>H⟩
  let b:=J.T a
  have hb:b∈S A.h:=J.m ha
  have hB:A.P b=p 0:=(J.c _ ha).trans hA
  have hPR:p 0=P (R.T b):=hB.symm.trans (R.c _ hb).symm
  obtain ⟨L',_,hL'⟩:=actual_lifted_end_chart hp E.af h00 (R.m hb) hPR
  let W₀:ℂ→ℂ:=R.T∘J.T
  have hWc:ContinuousOn W₀ (S B.h):=R.d.continuousOn.comp J.d.continuousOn J.m
  have hWm:MapsTo W₀ (S B.h) (S h):=R.m.comp J.m
  have hProj:∀z∈S B.h,P (T.T z)=P (W₀ z):=by
    intro z hz
    change P (T.T z)=P (R.T (J.T z))
    rw[T.c _ hz,R.c _ (J.m hz),id_eq,J.c _ hz]
  have hJlim:Tendsto J.T (𝓝[S B.h] (0:ℂ)) (𝓝[S A.h] (J.k 0:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using J.low 0,
      mem_of_superset self_mem_nhdsWithin (fun z hz=>J.m hz)⟩
  have hNear:=actual_petal_two_lower_limits B.chart.af.h_pos (by simpa using T.low 0)
    ((R.low (J.k 0)).comp hJlim)
  obtain ⟨n,hn,_⟩:=actual_petal_based_line_uniqueness hp E.af L L' T.d.continuousOn hWc
    T.m hWm hProj hNear ha hPin hL'
  exact ⟨A,R,L',b,hb,hB,hL',n,hn⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
