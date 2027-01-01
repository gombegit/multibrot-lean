/- Filling genuine extra center disks preserves actual proper class
when the two original endpoint disks remain excluded. The proof
uses the true uniform physical end approach of the whole proper
homotopy, not the false statement that arbitrary inclusion of
punctured domains is proper. This is the exact adjacent-to-coarser
adapter needed when iterating finite marked fill operations. -/
module
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
namespace GeneralMultibrot.ActualPrimitivePHomRetainedFilling
set_option maxHeartbeats 2400000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B))
variable {F:Set ℂ}(hSub:F⊆⋃i,disk E i)

def fill(z:ext E):↥(Fᶜ):=⟨z,fun h=>z.property (hSub h)⟩
theorem fill_cont:Continuous (fill E hSub):=continuous_subtype_val.subtype_mk _

/-- A compact set of the actual filled exterior has a positive
radial gap from every retained disk, measured in the same fine
physical disk chart. No matching of coarse and fine chart
parametrizations is necessary. -/
theorem retained_compact_gap (k:ι)(hKeep:disk E k⊆F)
    (C:Set ↥(Fᶜ))(hC:IsCompact C):
    ∃a>0,∀z∈C,1+a≤‖(E k).symm (z:ℂ)‖:=by
  rcases eq_empty_or_nonempty C with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  · let f:↥(Fᶜ)→ℝ:=fun z=>‖(E k).symm (z:ℂ)‖
    have hf:Continuous f:=((E k).symm.continuous.comp continuous_subtype_val).norm
    obtain ⟨z,hz,hMin⟩:=hC.exists_isMinOn h hf.continuousOn
    have hn:1<f z:=lt_of_not_ge (fun he=>z.property (hKeep ((mem_disk_iff E k z).2 he)))
    refine ⟨f z-1,sub_pos.2 hn,fun w hw=>?_⟩
    have he:=hMin hw
    dsimp [f] at he ⊢
    linarith

variable (H:I₀×J→ext E)(hH:IsProperMap H)
variable (i j:ι)(hKi:disk E i⊆F)(hKj:disk E j⊆F)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (H (0,t):ℂ)‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (H (0,t):ℂ)‖<1+ε)

include hB hDis hH hKi hKj hLow hHigh in
theorem actual_retained_fill_proper:IsProperMap (fill E hSub ∘H):=by
  have hu:=actual_uniform_low_end E B hB hDis H hH i hLow
  have hv:=actual_uniform_high_end E B hB hDis H hH j hHigh
  apply actual_uniform_proper _ ((fill_cont E hSub).comp hH.continuous)
  intro C hC
  obtain ⟨a,ha,hA⟩:=retained_compact_gap E i hKi C hC
  obtain ⟨b,hb,hB'⟩:=retained_compact_gap E j hKj C hC
  obtain ⟨δ,hδ,hD⟩:=hu a ha
  obtain ⟨τ,hτ,hT⟩:=hv b hb
  refine ⟨min δ τ,lt_min hδ hτ,?_⟩
  intro s t ht hC'
  rcases ht with ht|ht
  · have hp:=hD s t (ht.trans_le (min_le_left _ _))
    have hh:=hA _ hC'
    change 1+a≤‖(E i).symm (H (s,t):ℂ)‖ at hh
    exact hp.not_ge hh
  · have ht':1-τ<(t:ℝ):=lt_of_le_of_lt (sub_le_sub_left (min_le_right δ τ) 1) ht
    have hp:=hT s t ht'
    have hh:=hB' _ hC'
    change 1+b≤‖(E j).symm (H (s,t):ℂ)‖ at hh
    exact hp.not_ge hh

/-- Literal PHom survives filling precisely for the retained
marked ends, with the old endpoint path retained pointwise. -/
theorem actual_fill_preserves_retained_PHom {a b:J→ext E}
    (hAB:PHom a b)(i j:ι)(hKi:disk E i⊆F)(hKj:disk E j⊆F)
    (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (a t:ℂ)‖<1+ε)
    (hHigh:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (a t:ℂ)‖<1+ε)
    (hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B)):
    PHom (fill E hSub ∘a) (fill E hSub ∘b):=by
  obtain ⟨H,hH,h0,h1⟩:=hAB
  have hL:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (H (0,t):ℂ)‖<1+ε:=by
    simpa only [h0] using hLow
  have hR:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (H (0,t):ℂ)‖<1+ε:=by
    simpa only [h0] using hHigh
  exact ⟨fill E hSub ∘H,actual_retained_fill_proper E B hB hDis hSub H hH i j hKi hKj hL hR,
    fun t=>congrArg (fill E hSub) (h0 t),fun t=>congrArg (fill E hSub) (h1 t)⟩
end GeneralMultibrot.ActualPrimitivePHomRetainedFilling
#print axioms GeneralMultibrot.ActualPrimitivePHomRetainedFilling.actual_fill_preserves_retained_PHom
