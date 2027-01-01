/- Exact degree-one transport and approach to the SMALL actual hole from the genuine enlarged critical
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
public import GeneralMultibrot.ActualNestedEndUniformLow
public import GeneralMultibrot.ActualFullReservoirPetalMark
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

theorem actual_enlarged_ring_to_based_mark_small_low {Y Q Z U K:Set ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (M:BasedPetalMark Y Q Z p P h)(hMs:IsSimplyConnected M.W)(hMb:IsBounded M.W)
    (A:RingCoordinates U K)
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hKU:K⊆U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)(hZn:Z.Nonempty)
    {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f U)(hfi:InjOn f U)
    (hfU:f '' U⊆M.W)(hZ:f '' K⊇Z)
    {a:ℂ}(ha:a∈S A.h)(hAnchor:f (A.P a)=p 0):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S A.h)∧MapsTo T (S A.h) (S h)∧
      (∀z∈S A.h,P (T z)=f (A.P z))∧
      (∀z∈S A.h,T (z+1)=T z+1)∧M.L.T' (T a)=0∧
      ∀{ι:Type*}{l:Filter ι}{u:ι→ℂ},(∀ᶠ i in l,u i∈S A.h)→
        (∀O∈𝓝ˢ Z,∀ᶠ i in l,f (A.P (u i))∈O)→∀ε>0,∀ᶠ i in l,(T (u i)).im<ε:=by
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
  have hA:M.A.P (I₀ a)=M.A.P M.a:=(hIe a ha).trans (hAnchor.trans M.pa.symm)
  obtain ⟨n,hn⟩:=M.A.fibers _ (hIm ha) _ M.ma hA
  let S₀:ℂ→ℂ:=fun z=>I₀ z+n
  have hSd:DifferentiableOn ℂ S₀ (S A.h):=hId.add_const _
  have hSm:MapsTo S₀ (S A.h) (S M.A.h):=fun z hz=>CanonicalIdeal.add_mem (hIm hz) n
  have hSe:∀z∈S A.h,M.A.P (S₀ z)=f (A.P z):=by
    intro z hz
    change M.A.P (I₀ z+n)=f (A.P z)
    rw[M.A.chart.af.per (hIm hz) n,hIe _ hz]
  refine ⟨M.R.T∘S₀,M.R.d.comp hSd hSm,M.R.m.comp hSm,?_,?_,?_,?_⟩
  · intro z hz
    change P (M.R.T (S₀ z))=f (A.P z)
    rw[M.R.c _ (hSm hz),id_eq,hSe _ hz]
  · intro z hz
    have hS:S₀ (z+1)=S₀ z+1:=by dsimp[S₀];rw[hIp _ hz];ring
    change M.R.T (S₀ (z+1))=M.R.T (S₀ z)+1
    rw[hS,M.R.per _ (hSm hz)]
  · change M.L.T' (M.R.T (I₀ a+n))=0
    rw[←hn,M.pin]
  · intro ι l u hu hApproach ε hε
    obtain ⟨η,hη,hLow⟩:=actual_end_transport_uniform_low M.R ε hε
    have hU₀:∀ᶠ i in l,S₀ (u i)∈S M.A.h:=hu.mono (fun i hi=>hSm hi)
    have hProj:∀O∈𝓝ˢ Z,∀ᶠ i in l,M.A.P (S₀ (u i))∈O:=by
      intro O hO
      filter_upwards[hu,hApproach O hO] with i hi hOi
      rwa[hSe _ hi]
    have hL:=actual_ring_lift_low_of_project_to_hole M.A hU₀ hProj η hη
    filter_upwards[hU₀,hL] with i hi hLi
    exact hLow _ hi hLi



/-- Same-hole target transport retains the actual uniform lower end. -/
theorem actual_target_ring_to_based_mark_low {Y Q Z W:Set ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (M:BasedPetalMark Y Q Z p P h)(A:RingCoordinates W Z)(hWM:W⊆M.W)
    {a:ℂ}(ha:a∈S A.h)(hAnchor:A.P a=p 0):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S A.h)∧MapsTo T (S A.h) (S h)∧
      (∀z∈S A.h,P (T z)=A.P z)∧
      (∀z∈S A.h,T (z+1)=T z+1)∧M.L.T' (T a)=0∧
      ∀ε>0,∃η>0,∀z∈S A.h,z.im<η→(T z).im<ε:=by
  obtain ⟨J⟩:=actual_inner_end_transport_from_local_injectivity A.chart M.A.chart differentiableOn_id
    (fun z hz=>⟨hWM hz.1,hz.2⟩) (fun O hO=>A.chart.af.low O hO)
    ⟨A.h/2,half_pos A.chart.af.h_pos,fun x hx y hy H=>H⟩
  have hA:M.A.P (J.T a)=M.A.P M.a:=(J.c a ha).trans (hAnchor.trans M.pa.symm)
  obtain ⟨n,hn⟩:=M.A.fibers _ (J.m ha) _ M.ma hA
  let U:ℂ→ℂ:=fun z=>J.T z+n
  let T:ℂ→ℂ:=M.R.T∘U
  have hUm:MapsTo U (S A.h) (S M.A.h):=fun z hz=>CanonicalIdeal.add_mem (J.m hz) n
  have hUd:DifferentiableOn ℂ U (S A.h):=J.d.add_const _
  refine ⟨T,M.R.d.comp hUd hUm,M.R.m.comp hUm,?_,?_,?_,?_⟩
  · intro z hz
    change P (M.R.T (J.T z+n))=A.P z
    rw[M.R.c _ (hUm hz),id_eq,M.A.chart.af.per (J.m hz) n,J.c _ hz,id_eq]
  · intro z hz
    change M.R.T (U (z+1))=M.R.T (U z)+1
    have H:U (z+1)=U z+1:=by dsimp[U];rw[J.per _ hz];ring
    rw[H,M.R.per _ (hUm hz)]
  · change M.L.T' (M.R.T (J.T a+n))=0
    rw[←hn,M.pin]
  · intro ε hε
    obtain ⟨η,hη,hLow⟩:=actual_end_transport_uniform_low M.R ε hε
    obtain ⟨δ,hδ,hJLow⟩:=actual_end_transport_uniform_low J η hη
    refine ⟨δ,hδ,?_⟩
    intro z hz hzi
    exact hLow _ (hUm hz) (by simpa[U,add_im] using hJLow _ hz hzi)

end GeneralMultibrot.ActualNormalizedFilledEnd
