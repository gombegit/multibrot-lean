/- Private general-degree AL6.3. Genuine local one-hole connector
between two physical accesses into an old compact flower. Its true
global lower-lower path has any specified original near deck
coordinate and the exact new far ordinary phase. -/
module
public import GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
public import GeneralMultibrot.CanonicalActualOneHoleDeckPath
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.CanonicalActualHopMarkCount

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2100000

/-- Complete actual local physical path lifts globally with a pinned
finite real near mark; its full far mark is a finite real coordinate
in that very lower line, not just an arbitrary other cover lift. -/
theorem actual_local_path_global_pin {K O Y:Set ℂ}{φ θ Q:ℂ→ℂ}{k:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKn:K.Nonempty)(hO:IsOpen O)
    (hOs:IsSimplyConnected O)(hOb:IsBounded O)(hKO:K⊆O)
    (hYK:Y⊆Kᶜ)(hOY:O\K⊆Y)
    (B:UniversalEnd Y (𝓝ˢ K) θ Q k)(R:ReflectedOrdinaryEnd θ Q k)
    {g:ℝ→ℂ}(gc:ContinuousOn g (Ioo 0 1))(gm:MapsTo g (Ioo 0 1) (O\K))
    (x:ℝ){q:ℂ}(hq:‖q‖=1)
    (hNear:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    (hFar:Tendsto (θ∘g) (𝓝[<] (1:ℝ)) (𝓝 q)):
    ∃β:ProperIdealPath k 0 0 univ univ,(β.path 0).re=x∧R.axisPhase (β.path 1).re=q∧
      ∀t∈Ioo (0:I) 1,Q (β.path t)=g (t:ℝ):=by
  obtain ⟨P,h,A,hFib,⟨R₀⟩⟩:=actual_one_hole_universal_end E hK hKn hO hOs hOb hKO
  obtain ⟨α,_,_,ha⟩:=actual_one_hole_path_from_physical (hO.sdiff hK.isClosed) E
    (fun _ hz=>hz.2) A.af R₀ hFib gc gm (R.axisPhase_norm x) hq hNear hFar
  obtain ⟨T⟩:=actual_end_transport (Y:=O\K) (J:=id) E (fun _ hz=>hz.2) hYK A B differentiableOn_id
    (fun _ hz=>hOY hz) (show (univ:Set ℂ)∈𝓝ˢ K from univ_mem) (fun _ _=>rfl)
  obtain ⟨β,hβ₀,hβ₁,hβ⟩:=actual_transport_proper_same_end T α
  have hProj(t:I)(ht:t∈Ioo (0:I) 1):Q (β.path t)=g (t:ℝ):=(hβ t ht).trans (ha t ht)
  have hEq:∀t∈Ioo (0:ℝ) 1,(θ∘Q∘(actualProperPath β).extend) t=(θ∘g) t:=by
    intro t ht
    change θ (Q ((actualProperPath β).extend t))=θ (g t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact congrArg θ (hProj _ ht)
  have h0:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 0).re)):=by
    refine ((actual_reflected_general_phase R _).comp (actual_proper_lower_start_limit β)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hEq t ht
  have h1:Tendsto (θ∘g) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase (β.path 1).re)):=by
    refine ((actual_reflected_general_phase R _).comp (actual_proper_lower_finish_limit β)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact hEq t ht
  obtain ⟨n,hn⟩:=R.axisPhase_fibers.mp (tendsto_nhds_unique h0 hNear)
  let β':ProperIdealPath k 0 0 univ univ:=
    ⟨⟨fun t=>β.path t+n,β.path.continuous.add continuous_const⟩,
      fun t ht=>add_mem (β.interior t ht) n,
      ⟨mem_univ _,by simpa using β.start.2⟩,⟨mem_univ _,by simpa using β.finish.2⟩⟩
  refine ⟨β',?_,?_,?_⟩
  · change (β.path 0+(n:ℂ)).re=x
    simpa using hn.symm
  · change R.axisPhase (β.path 1+(n:ℂ)).re=q
    rw [add_re,intCast_re,R.axisPhase_period]
    exact tendsto_nhds_unique h1 hFar
  · intro t ht
    change Q (β.path t+n)=g (t:ℝ)
    rw [B.af.per (β.interior t ht) n]
    exact hProj t ht

end GeneralMultibrot.CanonicalFullContinuum
