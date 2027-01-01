/- Periodic internal directions are genuinely dense from either
side, in arbitrary degree; actual preimage external ray phase is
unique when its entire forward orbit avoids the critical value. -/
module
public import GeneralMultibrot.UnboundedActualCenterRayLiftLimit
public import GeneralMultibrot.UnboundedActualCapSideSeed
public import GeneralMultibrot.RayPullbackLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedActualPeriodicAngle
set_option maxHeartbeats 1800000

def Per (d:ℕ) (α:ℝ):Prop:=phaseAngle α≠1∧∃ q:ℕ,0<q∧(phaseAngle α)^(d^q)=phaseAngle α

lemma phaseAngle_neg (α:ℝ):phaseAngle (-α)=(phaseAngle α)⁻¹:=by
  unfold phaseAngle
  rw [←exp_neg]
  congr 1
  push_cast;ring

lemma per_neg {d:ℕ} {α:ℝ} (h:Per d α):Per d (-α):=by
  obtain ⟨h0,q,hq,hP⟩:=h
  unfold Per
  rw [phaseAngle_neg]
  refine ⟨fun he=>h0 (inv_eq_one.mp he),q,hq,?_⟩
  rw [inv_pow,hP]

lemma per_int {d:ℕ} {α:ℝ} (h:Per d α) (j:ℤ):Per d (α+j):=by rwa [Per,phaseAngle_add_int]

theorem per_right {d:ℕ} (hd:2≤d) (φ:ℝ) {ε:ℝ} (hε:0<ε):
    ∃ α∈Ioo φ (φ+ε),Per d α:=by
  let δ:=min ε (⌊φ⌋+1-φ)
  have hδ:0<δ:=lt_min hε (by linarith [Int.lt_floor_add_one φ])
  have hd':(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  obtain ⟨q,hq⟩:=pow_unbounded_of_one_lt (1/δ+2) hd'
  let N:ℝ:=(d:ℝ)^q-1
  have hN:0<N:=by dsimp [N];linarith [one_div_pos.mpr hδ]
  have hNδ:1<N*δ:=by
    rw [←div_lt_iff₀ hδ]
    dsimp [N]
    linarith
  have hq0:0<q:=Nat.pos_of_ne_zero (fun he=>by simp [he,N] at hN)
  let α:ℝ:=(⌊N*φ⌋+1)/N
  have hαL:φ<α:=by dsimp [α];rw [lt_div_iff₀ hN];linarith [Int.lt_floor_add_one (N*φ)]
  have hαU:α<φ+δ:=by dsimp [α];rw [div_lt_iff₀ hN];nlinarith [Int.floor_le (N*φ)]
  refine ⟨α,⟨hαL,hαU.trans_le (by linarith [show δ≤ε from min_le_left _ _])⟩,?_⟩
  constructor
  · intro he
    have he':phaseAngle α=phaseAngle 0:=by simpa [phaseAngle] using he
    obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 he'
    have hmφ:φ<(m:ℝ):=by linarith
    have hmB:(m:ℝ)<⌊φ⌋+1:=by linarith [show δ≤⌊φ⌋+1-φ from min_le_right _ _]
    have hmf:m<⌊φ⌋+1:=by exact_mod_cast hmB
    exact (not_le_of_gt (Int.floor_lt.2 hmφ)) (Int.lt_add_one_iff.1 hmf)
  · refine ⟨q,hq0,?_⟩
    rw [←phaseAngle_pow]
    change phaseAngle (((d^q:ℕ):ℝ)*α)=phaseAngle α
    apply phaseAngle_eq_iff.2
    refine ⟨⌊N*φ⌋+1,?_⟩
    have he:N*α=⌊N*φ⌋+1:=by dsimp [α];field_simp [hN.ne'] <;> ring
    have hqCast:((d^q:ℕ):ℝ)=(d:ℝ)^q:=by push_cast;rfl
    rw [hqCast]
    dsimp [N] at he
    push_cast at he ⊢
    linarith

theorem per_left {d:ℕ} (hd:2≤d) (φ:ℝ) {ε:ℝ} (hε:0<ε):
    ∃ α∈Ioo (φ-ε) φ,Per d α:=by
  obtain ⟨α,hα,hper⟩:=per_right hd (-φ) hε
  exact ⟨-α,⟨by linarith [hα.2],by linarith [hα.1]⟩,per_neg hper⟩

lemma phaseAngle_same_land {d:ℕ} {hd:2≤d} {c x:ℂ} {α β:ℝ}
    (h:phaseAngle α=phaseAngle β) (hβ:β∈landingAngles d hd c x):α∈landingAngles d hd c x:=by
  simpa only [landingAngles,Set.mem_ofPred_eq,h] using hβ

/-- A center has no critical value on its Julia boundary. Therefore
two landed rays at the same physical point with the same finite
iterated phase are the same ray. -/
theorem actual_center_ray_phase_inj_iterate {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (n:ℕ) {x:ℂ} {α β:ℝ} (hα:α∈landingAngles d hd c x) (hβ:β∈landingAngles d hd c x)
    (he:(phaseAngle α)^(d^n)=(phaseAngle β)^(d^n)):phaseAngle α=phaseAngle β:=by
  induction n generalizing x α β with
  | zero=>simpa using he
  | succ n ih=>
    have hα':(d:ℝ)*α∈landingAngles d hd c (criticalIter d c x):=by
      have hh:=phase_lands_iterate hd hc.mem_multibrotSet hα 1
      simpa [orbitPoint] using hh
    have hβ':(d:ℝ)*β∈landingAngles d hd c (criticalIter d c x):=by
      have hh:=phase_lands_iterate hd hc.mem_multibrotSet hβ 1
      simpa [orbitPoint] using hh
    have hEq:(phaseAngle ((d:ℝ)*α))^(d^n)=(phaseAngle ((d:ℝ)*β))^(d^n):=by
      rw [phaseAngle_pow,phaseAngle_pow,←pow_mul,←pow_mul,mul_comm d (d^n),←pow_succ]
      exact he
    have hEq':(phaseAngle α)^d=(phaseAngle β)^d:=by
      rw [←phaseAngle_pow,←phaseAngle_pow]
      exact ih hα' hβ' hEq
    by_contra hneq
    have hJ:=landing_mem_boundary hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle ((d:ℝ)*α)) hα'
    have hInt:c∈interior (filledJuliaSet d c):=by
      have hh:=(GeneralMultibrot.CenterDynamicalLC.center_finite_interiority hd hc).2.1 1
      simpa [criticalOrbit,orbitPoint,criticalIter,zero_pow (show d≠0 by omega)] using hh
    have hAvoid:criticalIter d c x≠c:=by
      intro hh
      exact hJ.2 (hh.symm ▸ hInt)
    exact distinct_lifted_rays_distinct_landings hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle α)
      (norm_phaseAngle β) hEq' hneq hAvoid rfl rfl hα hβ rfl

end GeneralMultibrot.UnboundedActualPeriodicAngle
