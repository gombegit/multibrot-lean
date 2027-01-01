/- The actual near-reference ordinary limit is exactly the
true marked external access at a noncut inflated-bush tip.
The reference is merely the genuine simple initial inside
hybrid path, not asserted to be an original external ray.
Noncut uniqueness identifies its circular ordinary phase. -/
module
public import GeneralMultibrot.ActualDLReferenceLocalNoncut
public import GeneralMultibrot.ActualDLReferenceRayArm
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

theorem actual_H4_simple_reference_same_mark_phase {K:Set ℂ}{φ θ:ℂ → ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p u v:ℂ}(hp:p∈K)
    (hNC:IsPreconnected (K\{p}))
    (Γ:Path p u)(Λ:Path p v)
    (hΓ:∀t:I,0<t → Γ t∈Kᶜ)(hΛ:∀t:I,0<t → Λ t∈Kᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩))
    (hΛi:InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩))
    {x y:ℂ}(hx:‖x‖=1)(hy:‖y‖=1)
    (hΓL:Tendsto (θ∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 x))
    (hΛL:Tendsto (θ∘Λ.extend) (𝓝[>] (0:ℝ)) (𝓝 y)):
    x=y:=by
  have hOut (l:ℂ)(γ:Path p l)(h:∀t:I,0<t → γ t∈Kᶜ):
      ∀t∈Ioc (0:ℝ) (1/4),γ.extend t∈Kᶜ:=by
    intro t ht
    have ht1:t ≤ 1:=by linarith [ht.2]
    rw [Path.extend_apply _ ⟨ht.1.le,ht1⟩]
    exact h _ ht.1
  have hInj (l:ℂ)(γ:Path p l)(h:InjOn γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)):
      InjOn γ.extend (Icc (0:ℝ) (1/4)):=by
    intro t ht s hs he
    have t1:t ≤ 1:=by linarith [ht.2]
    have s1:s ≤ 1:=by linarith [hs.2]
    rw [Path.extend_apply _ ⟨ht.1,t1⟩,Path.extend_apply _ ⟨hs.1,s1⟩] at he
    exact congrArg Subtype.val (h (show (⟨t,ht.1,t1⟩:I)∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩ from ht)
      (show (⟨s,hs.1,s1⟩:I)∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩ from hs) he)
  exact actual_noncut_locally_simple_access_direction E hK hp hNC Γ.continuous_extend Λ.continuous_extend
    (by simp) (by simp) (show 0<(1/4:ℝ) by norm_num) (show 0<(1/4:ℝ) by norm_num)
    (hOut _ Γ hΓ) (hOut _ Λ hΛ) (hInj _ Γ hΓi) (hInj _ Λ hΛi) hx hy hΓL hΛL

end GeneralMultibrot.ActualDLRealAttachment
