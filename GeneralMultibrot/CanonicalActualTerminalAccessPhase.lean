/-
Private general-degree Multibrot. Actual completed physical path
approaching a compact full hole at its right endpoint has a true
ordinary phase, even when the chosen global ideal strip path has
not yet been classified as lower-to-lower or returning nontrivial.
Shorten the reversed access away from the other endpoint, so the
true physical open-path hypothesis suffices without any LC.
-/
module
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.CanonicalActualALNoContactFlowerTrivial

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1400000

/-- Exact true ordinary terminal access phase from an arbitrary
physically completed path outside the hole at all interior times. -/
theorem actual_completed_path_terminal_ordinary_phase {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p q:ℂ}(γ:Path p q)(hq:q∈K)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ):
    ∃w:ℂ,‖w‖=1∧Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 w):=by
  let r:ℝ→ℂ:=fun t=>γ.extend (1-t/2)
  have rc:Continuous r:=γ.continuous_extend.comp (by fun_prop)
  have r0:r 0∈K:=by simpa [r,Path.extend_one] using hq
  have rOut:∀t∈Ioc (0:ℝ) 1,r t∈Kᶜ:=by
    intro t ht
    have h:1-t/2∈Ioo (0:ℝ) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
    change γ.extend (1-t/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨h.1.le,h.2.le⟩]
    exact hγ _ ⟨h.1,h.2⟩
  obtain ⟨w,hw,hL,_⟩:=actual_landed_arc_direction E hK rc r0 rOut
  have hScale:Tendsto (fun t:ℝ=>2*(1-t)) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous (fun t:ℝ=>2*(1-t)):=by fun_prop
      simpa using (hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact mul_pos (by norm_num) (sub_pos.mpr ht)
  refine ⟨w,hw,(hL.comp hScale).congr ?_⟩
  intro t
  change θ (γ.extend (1-2*(1-t)/2))=θ (γ.extend t)
  congr 2
  ring

/-- No extra ordinary terminal-phase premise in the no-contact
zero-essential old-flower class reduction when the actual complete
physical representative has terminal point on the original hole. -/
theorem actual_AL_no_contact_from_completed_path_old_trivial {K A O Y Z:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hKA:K⊆A)(hAO:A⊆O)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)
    {φ θ P Q ξ:ℂ→ℂ}{h k e:ℝ}(EC:ExteriorPair K φ θ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath k 0 e J' L')
    {p q:ℂ}(γ:Path p q)(hq:q∈K)
    (hP:∀t∈Ioo (0:I) 1,P (α.path t)=γ t)
    (hQ:∀t∈Ioo (0:I) 1,Q (β.path t)=γ t):
    e=0:=by
  have hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ:=fun t ht=>(hQ t ht) ▸ hYK (C.af.maps (β.interior t ht))
  obtain ⟨w,hw,hL⟩:=actual_completed_path_terminal_ordinary_phase EC hK γ hq hγ
  have hTerminal:Tendsto (θ∘Q∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝 w):=by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change θ (γ.extend t)=θ (Q ((actualProperPath β).extend t))
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    let v:I:=⟨t,ht.1.le,ht.2.le⟩
    have hv:v∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    change θ (γ v)=θ (Q (β.path v))
    exact congrArg θ (hQ v hv).symm
  exact actual_AL_no_contact_old_flower_trivial hK hKn hKA hAO hO hOs hOb hYK hZA hZY hOY EC C F RC α β
    (fun t ht=>(hP t ht).trans (hQ t ht).symm) hw hTerminal

end GeneralMultibrot.CanonicalFullContinuum
