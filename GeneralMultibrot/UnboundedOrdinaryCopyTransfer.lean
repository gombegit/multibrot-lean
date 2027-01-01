/- Ordinary record-denominator multiplier estimate ⇒ actual whole-copy
power-law diameter. The physical chart is univalent, and only the
root component of its shrinking closed disk needs the true local
PLY estimate. No global analytic multiplier on N. -/
module
public import GeneralMultibrot.UnboundedClampedCopy
public import GeneralMultibrot.UnboundedQuantitative
public import GeneralMultibrot.UnboundedOffOneActualChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedClampedCopy GeneralMultibrot.UnboundedQuantitative
namespace GeneralMultibrot.UnboundedOrdinaryCopyTransfer
set_option maxHeartbeats 1200000

/-- Uniform cutoff and literal whole-copy contraction, in the general
ordinary/previous-parent exponent regime. Constants are chosen before the
period, parameter, local chart, and compact connected copy. -/
theorem ordinary_copy_transfer {C A t α θ:ℝ} (hC:0≤C) (hA:0≤A) (ht:0<t)
    (hα:0≤α) (hθ:0≤θ) (hexp:α+θ<3/4) :
    let β:=1-α-θ
    ∃ p₀:ℕ,1≤p₀ ∧ ∀ p:ℕ,p₀≤p→∀ N:Set ℂ,IsCompact N→IsPreconnected N→
      ∀ P:ℂ→ℂ,∀ ξ:ℂ,P ξ∈N→∀ s M:ℝ,0≤s→0≤M→
      DifferentiableOn ℂ P (ball ξ t)→InjOn P (closedBall ξ t)→
      (∀ w∈closedBall ξ t,‖deriv P w‖≤M*s)→
      (∀ w∈closedBall ξ ((p:ℝ)^(-(1/4:ℝ))/2),
       P w∈connectedComponentIn (N∩P '' closedBall ξ ((p:ℝ)^(-(1/4:ℝ))/2)) (P ξ)→w≠ξ→
       ∃ k ℓ:ℝ,0≤k∧k≤(p:ℝ)^θ∧ℓ≤A*(p:ℝ)^α∧
         ‖w-ξ‖≤Real.exp (C*k*(1+ℓ)/p)-1)→
      N⊆P '' closedBall ξ (2*C*(1+A)*(p:ℝ)^(-β)) ∧
      (∀ x∈N,∀ y∈N,‖x-y‖≤4*M*s*C*(1+A)*(p:ℝ)^(-β)) := by
  intro β
  have hβ:1/4<β:=by dsimp [β];linarith
  have hβ0:0<β:=by linarith
  obtain ⟨N₁,hN₁⟩:=eventual_rpow_strict_comparison (K:=C*(1+A)) (α:=0) (β:=β) hβ0
  obtain ⟨N₂,hN₂⟩:=eventual_rpow_strict_comparison (K:=4*C*(1+A)) (α:=1/4) (β:=β) hβ
  obtain ⟨N₃,hN₃⟩:=eventual_rpow_strict_comparison (K:=1/t) (α:=0) (β:=1/4) (by norm_num)
  let p₀:=max 1 (max N₁ (max N₂ N₃))
  refine ⟨p₀,le_max_left _ _,?_⟩
  intro p hp N hN hConn P ξ ha s M hs hM hP hInj hDer hPLY
  have hp1:1≤p:=(le_max_left 1 _).trans hp
  have hpR:1≤(p:ℝ):=by exact_mod_cast hp1
  have hp0:0<(p:ℝ):=zero_lt_one.trans_le hpR
  let ρ:=(p:ℝ)^(-(1/4:ℝ))/2
  let σ:=2*C*(1+A)*(p:ℝ)^(-β)
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hσ:0≤σ:=by dsimp [σ];positivity
  have hpN₁:N₁≤p:=((le_max_left N₁ _).trans (le_max_right 1 _)).trans hp
  have hpN₂:N₂≤p:=(((le_max_left N₂ _).trans (le_max_right N₁ _)).trans (le_max_right 1 _)).trans hp
  have hpN₃:N₃≤p:=(((le_max_right N₂ _).trans (le_max_right N₁ _)).trans (le_max_right 1 _)).trans hp
  have hσρ:σ<ρ:=by
    have h:=hN₂ p hpN₂
    dsimp [σ,ρ]
    push_cast at h ⊢
    linarith
  have hρt:ρ<t/2:=by
    have h:=hN₃ p hpN₃
    simp only [neg_zero,Real.rpow_zero,one_div,mul_comm t⁻¹ _] at h
    have hh: (p:ℝ)^(-(1/4:ℝ))<t:=by
      have hh:= (div_lt_iff₀ ht).1 (by rw [div_eq_mul_inv];exact h)
      simpa only [one_mul,one_div] using hh
    dsimp [ρ];linarith
  have hSmall:C*(1+A)*(p:ℝ)^(θ+α-1)≤1:=by
    have h:=hN₁ p hpN₁
    simp only [neg_zero,Real.rpow_zero] at h
    rw [show θ+α-1= -β by dsimp [β];ring]
    exact h.le
  have hImprove:∀ w∈closedBall ξ ρ,P w∈connectedComponentIn (N∩P '' closedBall ξ ρ) (P ξ)→w≠ξ→‖w-ξ‖≤σ:=by
    intro w hw hwc hwne
    obtain ⟨k,ℓ,hk,hkB,hℓ,hPly⟩:=hPLY w hw hwc hwne
    have h:=ply_record_displacement hpR hC hA hα hk hkB hℓ hSmall hPly
    rw [show θ+α-1= -β by dsimp [β];ring] at h
    exact h
  obtain ⟨hSub,_,hDiam⟩:=actual_copy_shrink_by_clamped_chart hN hConn ha
    (half_pos ht) (half_lt_self ht) hρ hρt hσ hσρ (mul_nonneg hM hs) hP
    (hInj.mono ball_subset_closedBall)
    (fun w hw=>hDer w (closedBall_subset_closedBall (by linarith) hw)) hImprove
  refine ⟨hSub,fun x hx y hy=>?_⟩
  exact (hDiam x hx y hy).trans_eq (by dsimp [σ];ring)

end GeneralMultibrot.UnboundedOrdinaryCopyTransfer
