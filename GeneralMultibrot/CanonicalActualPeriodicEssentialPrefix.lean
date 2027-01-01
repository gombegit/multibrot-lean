/- Private general-degree AL6.3. True same-side periodic entrance
replacement: the two actual completed accesses to the old periodic
flower, in the same fine marked interval, have their coarse marked
phases in the same real coarse side. Exact global zero-mark transfer
eliminates the previously assumed matching circular/deck phase.
The actual physical ray census and the genuine marked endpoint is
the only side data. -/
module
public import GeneralMultibrot.CanonicalActualPeriodicPrefixSameSide
public import GeneralMultibrot.CanonicalActualGapPhase

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHopMarkCount
open GeneralMultibrot.CanonicalDeckStrip
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2400000

/-- Essential prefix endpoint replacement from genuine two physical
periodic accesses in the same fine marked side. The old coarse deck
is preserved, while physical new access can be chosen in arbitrary
same target intrinsic class. No assumed coarse new circular phase. -/
theorem actual_AL_essential_prefix_from_periodic_endpoints {m:ℕ}{K A O Y Z:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k e f:ℝ}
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
    {l u a b x:ℝ}
    (hS:l∈RF.axisPhase ⁻¹' MF∧u∈RF.axisPhase ⁻¹' MF∧Disjoint (RF.axisPhase ⁻¹' MF) (Ioo l u))
    (hC:a∈RC.axisPhase ⁻¹' MC∧b∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo a b))
    (hSide:∀z:ℝ,z∉RC.axisPhase ⁻¹' MC→∃v w:ℝ,z∈Ioo v w∧v∈RC.axisPhase ⁻¹' MC∧
      w∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo v w))
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u)
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {p p' z z' cEnd:ℂ}(old:Path p z)(new:Path p' z')(oldCoarse:Path (x:ℂ) cEnd)
    (hp':p'∈K)(hpNe:∀i,p'≠γ i 0)
    (hOldFine:∀v∈Ioo (0:I) 1,old v=P (α.path v))
    (hNewFine:∀v∈Ioo (0:I) 1,new v=P (β.path v))
    (hCoarse':∀v∈Ioo (0:I) 1,oldCoarse v∈S k)
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (oldCoarse v)=old v)
    {D:Set ℂ}(hNewAvoid:∀v∈Ioo (0:I) 1,new v∈D):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,Q (T z)=P z)∧(∀v∈Ioo (0:I) 1,T (α.path v)=oldCoarse v)∧
      ∃y∈Ioo a b,Tendsto (T∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)):=by
  have hOldL:Tendsto oldCoarse.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using oldCoarse.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact hCoarse' _ ht
  have hOld:Tendsto (θ∘P∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)):=by
    refine ((actual_reflected_general_phase RC x).comp hOldL).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (Q (oldCoarse.extend t))=θ (P ((actualProperPath α).extend t))
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,
      hOldCoarse _ ht,hOldFine _ ht]
    rfl
  have hNewOut(v:I)(hv:v∈Ioo (0:I) 1):new v∈Kᶜ:=by
    rw[hNewFine v hv]
    exact hYK (hZY (F.af.maps (β.interior v hv)))
  obtain ⟨ρ,hρ,hρL⟩:=actual_completed_gap_start_phase EC hK new hp' hNewOut
  have hρM:ρ∉MC:=by
    intro hm
    obtain ⟨i,hi⟩:=hCoarseMark hm
    exact (actual_gap_start_phase_not_cusp EC hK new hp' hNewOut (γc i) (γzero i)
      (fun t ht hh=>γout i t ht (hKA hh)) (hpNe i) hρ (hq' i) hρL (hCoarse i)) hi.symm
  have hNew:Tendsto (θ∘P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 ρ):=by
    refine hρL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (new.extend t)=θ (P ((actualProperPath β).extend t))
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,hNewFine _ ht]
    rfl
  have hqρ:=actual_AL_periodic_prefix_same_side hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
    EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct MF MC
    hFineMark hCoarseMark hS hC hSide α β hα hβ hx hρ hρM hOld hNew
  obtain ⟨i,hi⟩:=hCoarseMark hC.1
  obtain ⟨l₀,u₀,ε,hε,hx₀,hy₀,hFree⟩:=actual_same_side_padded_no_mark hα hβ hS.2.2
  have hFree':∀s∈Icc l₀ u₀,RF.axisPhase s≠q i:=by
    intro s hs he
    have hm:s∈RF.axisPhase ⁻¹' MF:=by change RF.axisPhase s∈MF;rw[he];exact hFineMark i
    exact disjoint_left.mp hFree hm ⟨by linarith[hs.1],by linarith[hs.2]⟩
  obtain ⟨τ,hτ,hRect⟩:=actual_low_rectangle_avoids_landed_trace EF hA hO hAO hZA F.af RF (γc i)
    (hKA (γzero i)) (γout i) (hq i) (hFine i) hFree'
  have hRect':∀s∈S h,s∈lowRect l₀ u₀ τ→P s∈(O\K)\(γ i '' Icc 0 1):=by
    intro s hs hsR
    obtain ⟨⟨hO',hA'⟩,hr⟩:=hRect s hs hsR
    exact ⟨⟨hO',fun he=>hA' (hKA he)⟩,hr⟩
  have haPhase:Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase a)):=hi ▸ hCoarse i
  have ha:MapsTo (γ i) (Ioo (0:ℝ) 1) (O\K):=fun t ht=>⟨(γmap i ht).1,fun he=>(γmap i ht).2 (hKA he)⟩
  have hRev:Tendsto (θ∘new.symm.extend) (𝓝[<] (1:ℝ)) (𝓝 ρ):=by
    have hT:Tendsto (fun s:ℝ=>1-s) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc:Continuous (fun s:ℝ=>1-s):=by fun_prop
        simpa using hc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    refine (hρL.comp hT).congr ?_
    intro s
    change θ (new.extend (1-s))=θ (new.symm.extend s)
    rw [Path.extend_symm_apply]
  obtain ⟨T,Td,Tm,Tp,Told,y,hy,_,hLim⟩:=actual_essential_prefix_same_real_side EC hK hKn hO hOs hOb
    (hKA.trans hAO) hYK hOY hZY C RC F.af (γc i) (γzero i) (γone i) ha (γinj i) hab hb1 hx
    haPhase α β old new oldCoarse hOldFine hNewFine hCoarse' hOldCoarse hqρ hRev hτ hx₀ hy₀ hRect' hNewAvoid
  exact ⟨T,Td,Tm,Tp,Told,y,hy,hLim⟩

end GeneralMultibrot.CanonicalFullContinuum
