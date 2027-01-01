/-
Private general-degree Multibrot AL6.3. A one-hole neighborhood's
real endpoint marks are compared to the original multi-hole
cover by the actual same-physical-hole inclusion. A single
integer deck is pinned by the original actual physical path,
so both real interval labels (and every true physical mark)
are transported back to the original cover, without invoking
one-hole global injectivity for the original surface.
-/
module
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1900000

/-- The true same-physical-hole lift preserves actual ordinary
unit-circle marks on the whole real axis. -/
theorem actual_same_physical_end_mark_phase {Y:Set ℂ}{N:Filter ℂ}{θ P Q:ℂ→ℂ}{h k:ℝ}
    (F:AF Y N P h)(R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ Q k)
    (T:EndTransport P Q id h k)(x:ℝ):R'.axisPhase (T.k x)=R.axisPhase x:=by
  letI:=real_neBot h F.h_pos x
  have hT:Tendsto T.T (𝓝[S h] (x:ℂ)) (𝓝[S k] (T.k x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨T.low x,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact T.m hz
  have hR:=actual_reflected_general_phase R x
  have hR':= (actual_reflected_general_phase R' (T.k x)).comp hT
  have hR'':Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝 (R'.axisPhase (T.k x))):=by
    refine hR'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg θ (T.c _ hz)
  exact tendsto_nhds_unique hR'' hR

/-- Pin the actual two real ideal endpoints simultaneously for
one physical same-hole representative. The resulting increasing,
onto real map transports the complete physical mark set exactly
(using any prescribed true physical phase set M). -/
theorem actual_AL_one_hole_rep_mark_map {Y Y':Set ℂ}{N N':Filter ℂ}{θ P Q:ℂ→ℂ}{h k:ℝ}
    (F:AF Y N P h)(G:AF Y' N' Q k)(R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ Q k)
    (T:EndTransport P Q id h k)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath k 0 0 J' L')
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t)) (M:Set ℂ):
    ∃b:ℝ→ℝ,StrictMono b∧Surjective b∧
      b (α.path 0).re=(β.path 0).re∧b (α.path 1).re=(β.path 1).re∧
      ∀x:ℝ,R.axisPhase x∈M↔R'.axisPhase (b x)∈M:=by
  have hL:Tendsto (T.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (T.k (α.path 0).re:ℂ)):=
    (T.low _).comp (actual_proper_lower_start_limit α)
  have hB:Tendsto (actualProperPath β).extend (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=
    (actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds
  have hLow:=actual_AL_low_pair_from_limits hL hB (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(T.T (α.path t)).im<ε∧(β.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,h₁,h₂⟩:=hLow ε hε
    change (T.T ((actualProperPath α).extend t)).im<ε at h₁
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₁ h₂
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,h₁,h₂⟩
  obtain ⟨n,hn⟩:=actual_AL_pin_path_deck G (T.d.continuousOn.comp α.path.continuous.continuousOn α.interior)
    β.path.continuous.continuousOn (T.m.comp α.interior) β.interior
    (fun t ht=>(T.c _ (α.interior t ht)).trans (hPhys t ht)) hLow'
  let b:ℝ→ℝ:=fun x=>T.k x+n
  have hbM:StrictMono b:=by
    intro x y hxy
    change T.k x+(n:ℝ)<T.k y+(n:ℝ)
    linarith [T.km hxy]
  have hbS:Surjective b:=fun y=>by obtain ⟨x,hx⟩:=T.ks (y-n);exact ⟨x,by dsimp [b];rw [hx];ring⟩
  have hL':Tendsto (fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (b (α.path 0).re:ℂ)):=by
    simpa [b] using hL.add_const (n:ℂ)
  have hR':Tendsto (fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 (b (α.path 1).re:ℂ)):=by
    have hr: Tendsto (T.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (T.k (α.path 1).re:ℂ)):=
      (T.low _).comp (actual_proper_lower_finish_limit α)
    simpa [b] using hr.add_const (n:ℂ)
  have hEq₀:(fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ))=ᶠ[𝓝[>] (0:ℝ)] (actualProperPath β).extend:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hn _ ⟨ht.1,ht.2⟩).symm
  have hEq₁:(fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ))=ᶠ[𝓝[<] (1:ℝ)] (actualProperPath β).extend:=by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hn _ ⟨ht.1,ht.2⟩).symm
  refine ⟨b,hbM,hbS,ofReal_injective (tendsto_nhds_unique (hL'.congr' hEq₀) hB),
    ofReal_injective (tendsto_nhds_unique (hR'.congr' hEq₁) ((actual_proper_lower_finish_limit β).mono_right nhdsWithin_le_nhds)),?_⟩
  intro x
  dsimp [b]
  rw [R'.axisPhase_period,actual_same_physical_end_mark_phase F R R' T]

end GeneralMultibrot.CanonicalFullContinuum
