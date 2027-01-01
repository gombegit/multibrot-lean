/- The actual original essential middle of a selected good leaf
starts on the exact compact inflated island belonging to its
true fine marked class. Only continuity at the genuine interior
leaf parameter s is required; no assumption of boundary
continuity or arbitrary extension at its final endpoint. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
@[expose] public section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalActualIntrinsicEndIndices
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_literal_gap_start_in_inflated {T Y:Set ℂ}(hT:IsCompact T)
    {P:ℂ→ℂ}{h k:ℝ}(A:AF Y (𝓝ˢ T) P h)
    {J L:Set ℝ}(β:ProperIdealPath h 0 k J L){g:ℝ→ℂ}{s t:ℝ}
    (gc:ContinuousAt g s)(hMid:∀r∈Ioo (0:I) 1,P (β.path r)=g (s+(r:ℝ)*(t-s))):g s∈T:=by
  let b:ℝ→ℝ:=fun r=>s+r*(t-s)
  have bc:Continuous b:=by dsimp [b];fun_prop
  have bL:Tendsto b (𝓝[>] (0:ℝ)) (𝓝 s):=by
    have h:= (bc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [b] using h
  have hL:Tendsto (P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 (g s)):=by
    apply (gc.tendsto.comp bL).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    change g (b r) = P ((actualProperPath β).extend r)
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact (hMid ⟨r,hr.1.le,hr.2.le⟩ ⟨hr.1,hr.2⟩).symm
  exact actual_completed_low_limit_mem_island hT A (by simp) (actual_proper_lower_start_limit β) hL

theorem actual_H4_literal_gap_start_in_sewn_inflated {Y K T Y':Set ℂ}
    (S:FilledEnd Y K)(hYK:Disjoint Y K)(hTK:T⊆K)(hT:IsCompact T)
    {P:ℂ→ℂ}{h k:ℝ}(A:AF Y' (𝓝ˢ T) P h)
    {J L:Set ℝ}(β:ProperIdealPath h 0 k J L){g:ℝ→ℂ}{s t:ℝ}
    (gc:ContinuousAt g s)(hMid:∀r∈Ioo (0:I) 1,P (β.path r)=g (s+(r:ℝ)*(t-s)))
    {z:ℂ}(hz:z∈S.D)(hzP:S.Q z=g s):z∈S.H ''T:=by
  have hp:=actual_H4_literal_gap_start_in_inflated hT A β gc hMid
  rw [←actual_H4_filled_subcompact_preimage S hYK hTK]
  refine ⟨hz,?_⟩
  change S.Q z ∈ T
  rw [hzP]
  exact hp

end GeneralMultibrot.ActualDLRealAttachment
