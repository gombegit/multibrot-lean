/- Full actual AL6.3 initial/terminal fan hop. Both actual fine
orientations; the old real side, small tip cap, fine low rectangle,
whole original contact endpoint and actual forbidden periodic
vertical are simultaneous. No supplied compatible coarse tip
phase, no arbitrary terminal collar, no hidden turn. -/
module
public import GeneralMultibrot.ActualALFanTipCoarseSide
public import GeneralMultibrot.ActualALFanFullAvoidingCaps
public import GeneralMultibrot.CanonicalActualALFanPrefixCompletion
public import GeneralMultibrot.CanonicalActualFanPrefixComplete
public import GeneralMultibrot.CanonicalActualFanPrefixOpposite

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualALFanTipCoarseSide
open GeneralMultibrot.ActualALFanFullAvoidingCaps GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualALCompleteFanHopPrefix
set_option maxHeartbeats 5200000

theorem actual_AL_complete_fan_hop_prefix {d m:ℕ}(hd:2≤d){c p₀:ℂ}(hc:c∈multibrotSet d)
    {gA gB:ℝ}(hAB:gA<gB)(hB1:gB<gA+1)
    (hLandA:Tendsto (fun t=>physicalStrip hd c (t,gA)) (𝓝[>] 0) (𝓝 p₀))
    (hLandB:Tendsto (fun t=>physicalStrip hd c (t,gB)) (𝓝[>] 0) (𝓝 p₀))
    {K A G O Y Z:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)(hKF:K⊆filledJuliaSet d c)(hKf:IsPreconnected Kᶜ)
    (hA:IsCompact A)(hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)
    (hNC:IsPreconnected (K\{p₀}))(hG:IsCompact G)(hGc:IsPreconnected G)(hGf:IsPreconnected Gᶜ)
    (hGn:G.Nontrivial)(hGA:G⊆A)(hAtt:K∩G={p₀})
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (γ:Fin m→ℝ→ℂ)(γc:∀i,Continuous (γ i))(γzero:∀i,γ i 0∈K)
    (γone:∀i,γ i 1∈frontier O)(γmap:∀i,MapsTo (γ i) (Ioo 0 1) (O\A))
    (γout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)(γinj:∀i,InjOn (γ i) (Ioo 0 1))
    (q q':Fin m→ℂ)(hq:∀i,‖q i‖=1)(hq':∀i,‖q' i‖=1)
    (hFine:∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q i)))
    (hCoarse:∀i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q' i)))
    (hDistinct:Injective q)(MF MC:Set ℂ)(hFineMark:∀i,q i∈MF)(hCoarseMark:MC⊆range q')
    (hTipNe:∀i,p₀≠γ i 0)
    {η:ℝ→ℂ}(hη:Continuous η)(hη0:η 0∈K)(hηp:η 0≠p₀)
    (hηOut:∀t∈Ioc (0:ℝ) 1,η t∉A)
    {l xF u a b x:ℝ}(hlu:l<xF)(hxu:xF<u)
    (hLeft:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo l xF))
    (hRight:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo xF u))
    (hC:a∈RC.axisPhase ⁻¹' MC∧b∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo a b))
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {J L:Set ℝ}(α:ProperIdealPath h 0 0 J L)
    {p:ℂ}{cEnd:S k}(old:Path p (Q cEnd))(coarse:Path (x:ℂ) (cEnd:ℂ))
    (hEnd:Q cEnd∈G\{p₀})(hCoarse' :∀v:I,0 < v → coarse v∈S k)
    (hOldFine:∀v∈Ioo (0:I) 1,old v=P (α.path v))
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (coarse v)=old v)
    {M:Set ℂ}
    {U:Set ℂ}(hU:U=connectedComponentIn (actualClosedRay hd c gA p₀∪actualClosedRay hd c gB p₀)ᶜ
      (physicalStrip hd c (1,(gA+gB)/2)))
    (hKU:closure U∩K⊆{p₀})(hAU:A∩closure U⊆K∪G)(hGU:G\{p₀}⊆U)
    (I₀:PhysicalFanInterval hd c A M U (φ:=ψ) RF p₀)(n:ℤ)
    (hHop:((α.path 0).re∈Ioo l xF∧(α.path 1).re∈Ioo xF u∧
      xF=I₀.lo+n∧u≤I₀.hi+n)∨
      ((α.path 0).re∈Ioo xF u∧(α.path 1).re∈Ioo l xF∧
      xF=I₀.hi+n∧I₀.lo+n≤l)):
    ∃ρ:ℂ,‖ρ‖=1∧∃y∈Ioo a b,RC.axisPhase y=ρ∧
      ∃ζ:Path (y:ℂ) (cEnd:ℂ),∀t:I,0 < t → ζ t∈S k∧Q (ζ t)∈(O\K)\(η '' Icc 0 1):=by
  classical
  subst U
  let t₀:ActualSimpleAccess A ξ p₀:=if h:(α.path 0).re∈Ioo l xF then I₀.left else I₀.right
  have hTipF:t₀.phase=RF.axisPhase xF:=by
    rcases hHop with h|h
    · rw [show t₀=I₀.left from dif_pos h.1,h.2.2.1,RF.axisPhase_period,I₀.leftPhase]
    · have he:(α.path 0).re∉Ioo l xF:=fun hh=>hh.2.not_gt h.1.1
      rw [show t₀=I₀.right from dif_neg he,h.2.2.1,RF.axisPhase_period,I₀.rightPhase]
  have hpK:p₀∈K:=((hAtt.symm ▸ mem_singleton p₀):p₀∈K∩G).1
  have hTipK:t₀.f 0∈K:=t₀.zero.symm ▸ hpK
  have hOldL:Tendsto coarse.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using coarse.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact hCoarse' _ ht.1
  have hOld:Tendsto (θ∘P∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)):=by
    refine ((actual_reflected_general_phase RC x).comp hOldL).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (Q (coarse.extend t))=θ (P ((actualProperPath α).extend t))
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,hOldCoarse _ ht,hOldFine _ ht]
    rfl
  have hTipPhase:Tendsto (ξ∘t₀.f) (𝓝[>] (0:ℝ)) (𝓝 (RF.axisPhase xF)):=hTipF ▸ t₀.limit
  have hTipNe':∀i,t₀.f 0≠γ i 0:=by rw[t₀.zero];exact hTipNe
  have hQ:∃ρ:ℂ,‖ρ‖=1∧Tendsto (θ∘t₀.f) (𝓝[>] (0:ℝ)) (𝓝 ρ)∧ρ∈RC.axisPhase '' Ioo a b:=by
    rcases hHop with h|h
    · exact actual_AL_fan_tip_same_coarse_side hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
        EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct MF MC hFineMark hCoarseMark
        hLeft hC α h.1 (Or.inr rfl) hx hOld t₀.cont hTipK t₀.out hTipNe' hTipPhase
    · exact actual_AL_fan_tip_same_coarse_side hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
        EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct MF MC hFineMark hCoarseMark
        hRight hC α h.1 (Or.inl rfl) hx hOld t₀.cont hTipK t₀.out hTipNe' hTipPhase
  obtain ⟨ρ,hρ,hρL,hρSide⟩:=hQ
  let tip:ActualSimpleAccess K θ p₀:=⟨t₀.f,t₀.cont,t₀.zero,fun t ht he=>t₀.out t ht (hKA he),t₀.inj,ρ,hρ,hρL⟩
  obtain ⟨j,hj⟩:=hCoarseMark hC.1
  let H:Bool→ℝ→ℂ:=fun i=>if i then γ j else η
  have hHc(i:Bool):Continuous (H i):=by cases i<;>simp[H,γc,hη]
  have hH0(i:Bool):H i 0∈K:=by cases i<;>simp[H,γzero,hη0]
  have hHp(i:Bool):H i 0≠p₀:=by cases i<;>simp[H,hηp,(hTipNe j).symm]
  have hHo(i:Bool)(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):H i t∉A:=by cases i<;>simp[H,γout,ht,hηOut]
  have hHg(i:Bool):Disjoint G (H i '' Icc 0 1):=by
    rw[disjoint_left]
    rintro z hz ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with ht0|ht0
    · have hz':H i 0∈G∩K:=⟨ht0.symm ▸ hz,hH0 i⟩
      rw[inter_comm,hAtt,mem_singleton_iff] at hz'
      exact hHp i hz'
    · exact hHo i t ⟨ht0,ht.2⟩ (hGA hz)
  obtain ⟨D,hDo,hDs,hGD,hDSub,⟨δ,hδ,hCap⟩,ε,hε,hSector⟩:=
    actual_fan_sector_full_caps_avoiding_traces hd hc hAB hB1 hLandA hLandB EC EF hK hKF hKf hNC hG hGc hGf hGn (hGA.trans hAF)
      hAtt hO (hKA.trans hAO) (hGA.trans hAO) H hHc hH0 hHp (fun i t ht he=>hHo i t ht (hKA he)) hHg tip
      hKU hAU hGU
  have hDr:D⊆(O\K)\(γ j '' Icc 0 1):=by
    intro z hz
    refine ⟨(hDSub hz).1,fun he=>(hDSub hz).2 (mem_iUnion.2 ⟨true,?_⟩)⟩
    simpa [H] using he
  have hDη:D⊆(O\K)\(η '' Icc 0 1):=by
    intro z hz
    refine ⟨(hDSub hz).1,fun he=>(hDSub hz).2 (mem_iUnion.2 ⟨false,?_⟩)⟩
    simpa [H] using he
  let btip:ℝ→ℂ:=fun t=>t₀.f (min t 1)
  have hBc:Continuous btip:=t₀.cont.comp (continuous_id.min continuous_const)
  have hBout(t:ℝ)(ht:0<t):btip t∈Aᶜ:=t₀.out _ ⟨lt_min ht one_pos,min_le_right _ _⟩
  have hBF:Tendsto (ξ∘btip) (𝓝[>] (0:ℝ)) (𝓝 (RF.axisPhase xF)):=by
    refine hTipPhase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht;change ξ (t₀.f t)=ξ (t₀.f (min t 1));rw[min_eq_left ht.2.le]
  have hBC:Tendsto (θ∘btip) (𝓝[>] (0:ℝ)) (𝓝 ρ):=by
    refine hρL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht;change θ (t₀.f t)=θ (t₀.f (min t 1));rw[min_eq_left ht.2.le]
  have hrMap:MapsTo (γ j) (Ioo 0 1) (O\K):=fun t ht=>⟨(γmap j ht).1,fun h=>(γmap j ht).2 (hKA h)⟩
  have hrPhase:Tendsto (θ∘γ j) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase a)):=hj ▸ hCoarse j
  have hLF:∀v∈Ioo l xF,RF.axisPhase v≠q j:=fun v hv he=>disjoint_left.mp hLeft (show RF.axisPhase v∈MF from he.symm ▸ hFineMark j) hv
  have hRF:∀v∈Ioo xF u,RF.axisPhase v≠q j:=fun v hv he=>disjoint_left.mp hRight (show RF.axisPhase v∈MF from he.symm ▸ hFineMark j) hv
  have hFinal:∃T:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧(∀z∈S h,Q (T z)=P z)∧
      ∃v∈Ioo (0:I) 1,T (α.path v)=coarse v∧
        ∃β:ProperIdealPath h 0 0 univ univ,
          (∀t∈Ioo (0:I) 1,P (β.path t)∈D)∧
          (α.path 1).re∈Ioo (I₀.lo+n) (I₀.hi+n)∧(β.path 1).re∈Ioo (I₀.lo+n) (I₀.hi+n)∧
          ∃t∈Ioo (0:I) 1,∃y∈Ioo a b,∃ζ:Path (y:ℂ) (T (β.path t)),
            RC.axisPhase y=ρ∧∀v:I,0 < v → ζ v∈S k∧Q (ζ v)∈D:=by
    rcases hHop with hh|hh
    · obtain ⟨T,Td,Tm,Tp,⟨v,hv,hPin⟩,β,hβ,t,ht,y,hy,ζ,hζρ,hζ⟩:=
        actual_AL_marked_fan_prefix EC EF hK hKn hA hKA hO hOs hOb hAO hYK hOY hZA hZY C RC F.af RF
          (γc j) (γzero j) (γone j) hrMap (γinj j) (γout j) hab hb1 hx hrPhase (hq j) (hFine j)
          hlu hxu hLF hBc hBout hBF hρSide hBC hδ hCap hDr α hh.1 old.toContinuousMap coarse.toContinuousMap
          coarse.source (fun v hv=>hCoarse' _ hv.1) hOldFine hOldCoarse
      let β':ProperIdealPath h 0 0 univ univ:=⟨β.path,β.interior,⟨mem_univ _,β.start.2⟩,⟨mem_univ _,β.finish.2⟩⟩
      have he:=hh.2.2.1
      exact ⟨T,Td,Tm,Tp,v,hv,hPin,β',hβ,⟨he ▸ hh.2.1.1,hh.2.1.2.trans_le hh.2.2.2⟩,
        ⟨he ▸ β.finish.1.1,β.finish.1.2.trans_le hh.2.2.2⟩,t,ht,y,hy,ζ,hζρ,hζ⟩
    · obtain ⟨T,Td,Tm,Tp,⟨v,hv,hPin⟩,β,hβ,t,ht,y,hy,ζ,hζρ,hζ⟩:=
        actual_AL_marked_fan_prefix_opposite EC EF hK hKn hA hKA hO hOs hOb hAO hYK hOY hZA hZY C RC F.af RF
          (γc j) (γzero j) (γone j) hrMap (γinj j) (γout j) hab hb1 hx hrPhase (hq j) (hFine j)
          hlu hxu hRF hBc hBout hBF hρSide hBC hδ hCap hDr α hh.1 old.toContinuousMap coarse.toContinuousMap
          coarse.source (fun v hv=>hCoarse' _ hv.1) hOldFine hOldCoarse
      let β':ProperIdealPath h 0 0 univ univ:=⟨β.path,β.interior,⟨mem_univ _,β.start.2⟩,⟨mem_univ _,β.finish.2⟩⟩
      have he:=hh.2.2.1
      exact ⟨T,Td,Tm,Tp,v,hv,hPin,β',hβ,⟨hh.2.2.2.trans_lt hh.2.1.1,he ▸ hh.2.1.2⟩,
        ⟨hh.2.2.2.trans_lt β.finish.1.1,he ▸ β.finish.1.2⟩,t,ht,y,hy,ζ,hζρ,hζ⟩
  obtain ⟨T,Td,Tm,Tp,v,hv,hPin,β,hβ,hαEnd,hβEnd,t,ht,y,hy,ζ,hζρ,hζ⟩:=hFinal
  have hCoarse1:coarse 1∈S k:=by rw[coarse.target];exact cEnd.2
  have hCoarseD:Q (coarse 1)∈D:=by rw[coarse.target];exact hGD hEnd
  obtain ⟨ζ',hζ'⟩:=actual_AL_tip_prefix_to_original_contact hd EF hAF hZA F.af RF C.af I₀ hε (by norm_num:0<(2:ℝ))
    hSector hDo α β coarse.toContinuousMap Td Tm Tp
    (fun t ht=>(hOldCoarse t ht).trans (hOldFine t ht)) hv hPin hβ hCoarse1 hCoarseD hαEnd hβEnd ht ζ hζ
  have hTail(t:I)(ht:0<t):ζ' t∈S k∧Q (ζ' t)∈(O\K)\(η '' Icc 0 1):=
    ⟨(hζ' t ht).1,hDη (hζ' t ht).2⟩
  simpa [coarse.target] using (show ∃ρ:ℂ,‖ρ‖=1∧∃y∈Ioo a b,RC.axisPhase y=ρ∧
    ∃ζ:Path (y:ℂ) (coarse 1),∀t:I,0 < t → ζ t∈S k∧Q (ζ t)∈(O\K)\(η '' Icc 0 1)
    from ⟨ρ,hρ,y,hy,hζρ,ζ',hTail⟩)

end GeneralMultibrot.ActualALCompleteFanHopPrefix
