/-
Completion of a true new-strip ordinary access in the nested old
physical strip. The lifted path is exactly the inclusion applied
to the given new lift (not independent choices of ideal endpoints).
It produces the compact ContactWitness needed for the actual
spiral anchor-to-side order.
-/
module
public import GeneralMultibrot.ActualDLPhysicalContactLabel
public import GeneralMultibrot.ActualDLNestedAnchorSideOrder

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Any true physical mixed lower contact with the enlarged compact
obstacle gives the actual compact contact witness in the nested
strip, retaining precisely the same real mark. -/
theorem actual_mixed_contact_witness {U K T:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hT:IsCompact T){k:ℝ}{J:ℂ→ℂ}(JImage:J '' S k=S A.h∩(A.P ⁻¹'T)ᶜ)
    {x:ℝ}{z:ℂ}(h:MixedContactLabel (T:=T) A R x z):
    ContactWitness A.h k J x z:=by
  rcases h with h|⟨D,hz,hP,hD,he⟩
  · subst z
    exact ⟨{(x:ℂ)},isCompact_singleton,isPreconnected_singleton,by simp,by simp,
      fun z hz=>Or.inl (mem_singleton_iff.mp hz)⟩
  · rw [←he]
    exact actual_added_contact_witness A R hT JImage D hD hP

/-- Continue the prescribed new-strip ordinary access to its real
mark and complete its literal old-strip inclusion at the same
physical point. The output old label is the actual attached
component (or actual singleton ideal point), with a compact
contact witness and the full completed prefix. -/
theorem actual_nested_contact_from_completed_access {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\T)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (S B.h))
    (γP:∀t∈Ipar,B.P (γ t)=Γ.extend t)
    {y:ℝ}(γL:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))):
    ∃g:ℝ→ℂ,∃x:ℝ,Continuous g∧
      (∀t∈Ipar,γ (t/2)∈S B.h∧g t=J (γ (t/2)))∧
      Tendsto (fun t:ℝ=>γ (t/2)) (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))∧
      MixedContactLabel (T:=T) A RA x (g 0)∧ContactWitness A.h B.h J x (g 0)∧
      Tendsto (J∘γ) (𝓝[>] (0:ℝ)) (𝓝 (g 0)):=
  by
  let ζ:=J∘γ
  have ζc:ContinuousOn ζ Ipar:=Jd.continuousOn.comp γc γm
  have ζm:MapsTo ζ Ipar (S A.h):=Jm.comp γm
  have ζP:∀t∈Ipar,A.P (ζ t)=Γ.extend t:=fun t ht=>(Je _ (γm ht)).trans (γP _ ht)
  have hpL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨z,hz,hzK,hzU⟩:=actual_mixed_strip_start_limit hU hK A RA
    Γ.continuous_extend.continuousOn ζc ζm ζP (hTU hp) hpL
    (fun hpK=>actual_completed_gap_start_phase A.exteriorPair hK Γ hpK
      (fun t ht hk=>(hΓ t ht).2 (hKT hk)))
  have hMix:∃x:ℝ,MixedContactLabel (T:=T) A RA x z:=by
    by_cases h:p∈K
    · obtain ⟨x,hx⟩:=hzK h
      exact ⟨x,Or.inl hx⟩
    · obtain ⟨hz',he⟩:=hzU h
      exact actual_physical_contact_label hU hK A RA hRegions hz' (he.symm ▸ ⟨hp,h⟩)
  obtain ⟨x,hx⟩:=hMix
  have hC:=actual_mixed_contact_witness A RA hT JImage hx
  let a:ℝ→ℝ:=fun t=>t/2
  have ac:Continuous a:=continuous_id.div_const 2
  have am:MapsTo a Ipar Ipar:=fun t ht=>⟨by dsimp [a];linarith [ht.1],by dsimp [a];linarith [ht.2]⟩
  have a0:Tendsto a (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [a] using ac.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht (by norm_num)
  have a1:Tendsto a (𝓝[<] (1:ℝ)) (𝓝 (1/2:ℝ)):=by
    simpa [a] using (ac.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have hmid:(1/2:ℝ)∈Ipar:=by norm_num
  have hζ1:Tendsto (ζ∘a) (𝓝[<] (1:ℝ)) (𝓝 (ζ (1/2))) :=
    ((ζc.continuousAt (isOpen_Ioo.mem_nhds hmid)).tendsto).comp a1
  let β:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) (ζc.comp ac.continuousOn am) (hz.comp a0) hζ1
  have hβ:∀t∈Ipar,β.extend t=ζ (a t):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [show β (⟨t,ht.1.le,ht.2.le⟩:I)=(ζ∘a) (AffineMap.lineMap (0:ℝ) 1 t) from
      Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  have hβ0:β.extend 0=z:=by simp
  refine ⟨β.extend,x,β.continuous_extend,fun t ht=>⟨γm (am ht),hβ _ ht⟩,γL.comp a0,?_ ,?_ ,?_⟩
  · rw [hβ0];exact hx
  · rw [hβ0];exact hC
  · rw [hβ0];exact hz

end GeneralMultibrot.ActualDLRealAttachment
