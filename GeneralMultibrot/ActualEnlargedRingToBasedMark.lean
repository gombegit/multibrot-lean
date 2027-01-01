/- Exact degree-one transport from the genuine enlarged critical
inverse child ring to the smaller canonical marked child ring.
The actual local univalent inclusion maps the enlarged compact
into the physical petal reservoir; its image CONTAINS the original
child and may be strictly larger. Same-hole transport followed by
the true nested-hole ring inclusion supplies one turn and the
original based mark. No false uniform lower limit to the small
child is imposed. -/
module
public import GeneralMultibrot.ActualUnivalentImageFullRing
public import GeneralMultibrot.ActualBasedPetalReservoir
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_enlarged_ring_to_based_mark {Y Q Z U K:Set ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (M:BasedPetalMark Y Q Z p P h)(hMs:IsSimplyConnected M.W)(hMb:IsBounded M.W)
    (A:RingCoordinates U K)
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hKU:K⊆U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)(hZn:Z.Nonempty)
    {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f U)(hfi:InjOn f U)
    (hfU:f '' U⊆M.W)(hZ:f '' K⊇Z)
    {a:ℂ}(ha:a∈S A.h)(hAnchor:f (A.P a)=p 0):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S A.h)∧MapsTo T (S A.h) (S h)∧
      (∀z∈S A.h,P (T z)=f (A.P z))∧
      (∀z∈S A.h,T (z+1)=T z+1)∧M.L.T' (T a)=0:=by
  let V:=f '' U
  let C:=f '' K
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hfd hfi
  have hVs:IsSimplyConnected V:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hU hUs hfd hfi
  have hVb:IsBounded V:=hMb.subset hfU
  have hCV:C⊆V:=image_mono hKU
  obtain ⟨hC,hCc,hCf,hCn⟩:=actual_univalent_image_full_ring A hU hUs hKU hK hKc hKn hfd hfi hVb
  obtain ⟨B⟩:=actual_ring_coordinates_exists hVo hVs hVb hC hCc hCf hCn hCV
  obtain ⟨D⟩:=actual_ring_coordinates_exists M.openW hMs hMb hC hCc hCf hCn (hCV.trans hfU)
  have hF:MapsTo f (U\K) (V\C):=by
    intro z hz
    refine ⟨mem_image_of_mem _ hz.1,?_⟩
    rintro ⟨w,hw,he⟩
    exact hz.2 (hfi (hKU hw) hz.1 he ▸ hw)
  have hFC:MapsTo f K C:=mapsTo_image _ _
  have hEnd:=actual_local_physical_cover_end_approach hU sdiff_subset hKU hfd.continuousOn hFC A.chart.af
  have hLoc:∃τ>0,InjOn f (A.P '' S τ):=by
    refine ⟨A.h/2,half_pos A.chart.af.h_pos,hfi.mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (A.chart.af.maps (CanonicalIdeal.half_sub A.chart.af.h_pos hz)).1
  obtain ⟨T₁⟩:=actual_inner_end_transport_from_local_injectivity A.chart B.chart
    (hfd.mono sdiff_subset) hF hEnd hLoc
  obtain ⟨T₂⟩:=actual_inner_end_transport_from_local_injectivity B.chart D.chart differentiableOn_id
    (fun z hz=>⟨hfU hz.1,hz.2⟩) (fun O hO=>B.chart.af.low O hO)
    ⟨B.h/2,half_pos B.chart.af.h_pos,fun x hx y hy H=>H⟩
  obtain ⟨J,Jd,Jm,Ji,Je,Jp,_⟩:=actual_nested_ring_inclusion_lift hZ hZn M.A D
  let I₀:ℂ→ℂ:=J∘T₂.T∘T₁.T
  have hId:DifferentiableOn ℂ I₀ (S A.h):=Jd.comp (T₂.d.comp T₁.d T₁.m) (T₂.m.comp T₁.m)
  have hIm:MapsTo I₀ (S A.h) (S M.A.h):=Jm.comp (T₂.m.comp T₁.m)
  have hIp:∀z∈S A.h,I₀ (z+1)=I₀ z+1:=by
    intro z hz
    change J (T₂.T (T₁.T (z+1)))=J (T₂.T (T₁.T z))+1
    rw[T₁.per _ hz,T₂.per _ (T₁.m hz),Jp _ (T₂.m (T₁.m hz))]
  have hIe:∀z∈S A.h,M.A.P (I₀ z)=f (A.P z):=by
    intro z hz
    change M.A.P (J (T₂.T (T₁.T z)))=f (A.P z)
    rw[Je _ (T₂.m (T₁.m hz)),T₂.c _ (T₁.m hz),id_eq,T₁.c _ hz]
  exact actual_calibrate_ring_map_to_based_mark M hId hIm hIp hIe ha hAnchor

theorem actual_target_ring_to_based_mark {Y Q Z W:Set ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (M:BasedPetalMark Y Q Z p P h)(A:RingCoordinates W Z)(hWM:W⊆M.W)
    {a:ℂ}(ha:a∈S A.h)(hAnchor:A.P a=p 0):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S A.h)∧MapsTo T (S A.h) (S h)∧
      (∀z∈S A.h,P (T z)=A.P z)∧
      (∀z∈S A.h,T (z+1)=T z+1)∧M.L.T' (T a)=0:=by
  obtain ⟨J⟩:=actual_inner_end_transport_from_local_injectivity A.chart M.A.chart differentiableOn_id
    (fun z hz=>⟨hWM hz.1,hz.2⟩) (fun O hO=>A.chart.af.low O hO)
    ⟨A.h/2,half_pos A.chart.af.h_pos,fun x hx y hy H=>H⟩
  exact actual_calibrate_ring_map_to_based_mark M J.d J.m J.per (fun z hz=>J.c z hz) ha hAnchor

end GeneralMultibrot.ActualNormalizedFilledEnd
