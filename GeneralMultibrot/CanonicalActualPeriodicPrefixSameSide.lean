/- Private general-degree AL6.3. True same-side periodic entrance
replacement: the two actual completed accesses to the old periodic
flower, in the same fine marked interval, have their coarse marked
phases in the same real coarse side. Exact global zero-mark transfer
eliminates the previously assumed matching circular/deck phase.
The actual physical ray census and the genuine marked endpoint is
the only side data. -/
module
public import GeneralMultibrot.CanonicalActualTwoPrefixConnector
public import GeneralMultibrot.CanonicalActualLocalPathGlobalPin
public import GeneralMultibrot.CanonicalActualALNoContactSameSide

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHopMarkCount
open GeneralMultibrot.CanonicalDeckStrip
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2400000

/-- Actual two same-fine-side initial accesses retain a coarse real
side after replacement; their fine paths may continue differently
beyond the collar. The terminal endpoint of the connecting path has
exact prescribed circular phase, not an independently chosen landing. -/
theorem actual_AL_periodic_prefix_same_side {m:ℕ}{K A O Y Z:Set ℂ}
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
    (hx:x∈Ioo a b){ρ:ℂ}(hρ:‖ρ‖=1)(hρM:ρ∉MC)
    (hOld:Tendsto (θ∘P∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)))
    (hNew:Tendsto (θ∘P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 ρ)):
    ρ∈RC.axisPhase '' Ioo a b:=by
  obtain ⟨τ,hτ,hLow⟩:=F.af.low O (hO.mem_nhdsSet.mpr hAO)
  obtain ⟨η,_,_,hηRect,hη0,hη1⟩:=actual_two_lower_prefix_connector α β hτ hα hβ hOld hNew
  let g:ℝ→ℂ:=P∘(actualProperPath η).extend
  have hGstrip:MapsTo (actualProperPath η).extend (Ioo 0 1) (S h):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact η.interior _ ht
  have hGc:ContinuousOn g (Ioo 0 1):=F.af.diff.continuousOn.comp (actualProperPath η).continuous_extend.continuousOn hGstrip
  have hGm:MapsTo g (Ioo 0 1) (O\K):=by
    intro t ht
    change P ((actualProperPath η).extend t)∈O\K
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    have he:⟨t,ht.1.le,ht.2.le⟩∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    exact ⟨hLow _ (η.interior _ he) (hηRect _ he).2.2,
      fun hh=>hZA (F.af.maps (η.interior _ he)) (hKA hh)⟩
  obtain ⟨ζ,hζ0,hζ1,hζP⟩:=actual_local_path_global_pin EC hK hKn hO hOs hOb (hKA.trans hAO)
    hYK hOY C RC hGc hGm x hρ hη0 hη1
  have hN:(ζ.path 1).re∉RC.axisPhase ⁻¹' MC:=by
    intro h
    apply hρM
    change RC.axisPhase (ζ.path 1).re∈MC at h
    rwa [hζ1] at h
  obtain ⟨v,w,hvw,hv,hw,hFree⟩:=hSide _ hN
  let ζ':ProperIdealPath k 0 0 (Ioo a b) (Ioo v w):=⟨ζ.path,ζ.interior,⟨hζ0.symm ▸ hx,ζ.start.2⟩,⟨hvw,ζ.finish.2⟩⟩
  have hPhys(t:I)(ht:t∈Ioo (0:I) 1):P (η.path t)=Q (ζ'.path t):=by
    change P (η.path t)=Q (ζ.path t)
    rw [hζP t ht]
    change P (η.path t)=P ((actualProperPath η).extend (t:ℝ))
    rw [Path.extend_apply _ t.2]
    rfl
  obtain ⟨he,he'⟩:=actual_AL_no_contact_same_global_side hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
    EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct MF MC hFineMark hCoarseMark
    hS hS hC ⟨hv,hw,hFree⟩ η ζ' hPhys ⟨rfl,rfl⟩
  exact ⟨(ζ.path 1).re,⟨by linarith[hvw.1,he],by linarith[hvw.2,he']⟩,hζ1⟩

end GeneralMultibrot.CanonicalFullContinuum
