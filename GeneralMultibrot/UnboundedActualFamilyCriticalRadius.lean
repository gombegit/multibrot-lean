/- Exact actual moving critical radius from the physical multiplier,
including vanishing radius at the superattracting center and true
approach to radius one at the root. -/
module
public import GeneralMultibrot.UnboundedActualFamilyDiskSemi
public import GeneralMultibrot.BasinBlaschkeReal
public import GeneralMultibrot.BasinCriticalRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open ActualBasinBlaschke BasinBlaschkeReal BasinCriticalRadius
set_option maxHeartbeats 1200000

theorem Family.multiplier_relation {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    (1-‖F.u s‖^(2*d))*‖cycleMultiplier d (s:ℂ) (F.a s) p‖ =
      d*‖F.u s‖^(d-1)*(1-‖F.u s‖^2) := by
  let B:=F.returnMap s
  obtain ⟨hu,hv,hχ,hvc,hCrit,hV,hData⟩:=F.data s
  have hRel:∀ z∈ball (0:ℂ) 1,m (F.v s) (B z)=F.χ s*(m (F.u s) z)^d:=by
    intro z hz
    have hIn:F.χ s*(m (F.u s) z)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hz)) (by omega)
    change m (F.v s) (m (-F.v s) (F.χ s*(m (F.u s) z)^d))=_
    have hv':‖-F.v s‖<1:=by simpa using hv
    simpa using m_inv hv' hIn
  have h:=blaschke_multiplier_norm hd hu hv hχ hV (F.disk_holo hd s) (F.disk_zero hd s) hRel
  rwa [F.disk_zero_deriv hd s] at h

theorem Family.critical_norm_eq {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    ‖cycleMultiplier d (s:ℂ) (F.a s) p‖=criticalMultiplier d ‖F.u s‖:=
  criticalMultiplier_eq hd (norm_nonneg _) (F.data s).1 (F.multiplier_relation hd s)

theorem Family.critical_radius_zero {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H)
    (hμ:cycleMultiplier d (s:ℂ) (F.a s) p=0):
    F.u s=0:=by
  have h:=F.multiplier_relation hd s
  rw [hμ,norm_zero,mul_zero] at h
  by_contra! hNot
  have hr:0<‖F.u s‖:=norm_pos_iff.2 hNot
  have hp:0<(d:ℝ)*‖F.u s‖^(d-1)*(1-‖F.u s‖^2):=mul_pos (by positivity) (by nlinarith [(F.data s).1])
  linarith

theorem Family.critical_radius_tends_one {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)
    {ι:Type*}{l:Filter ι}[l.NeBot] (s:ι→H)
    (hμ:Tendsto (fun x=>‖cycleMultiplier d (s x:ℂ) (F.a (s x)) p‖) l (𝓝 1)):
    Tendsto (fun x=>‖F.u (s x)‖) l (𝓝[<] (1:ℝ)) :=
  BasinCriticalRadius.criticalRadius_tends_one hd (Eventually.of_forall
    fun x=>⟨norm_nonneg _,(F.data (s x)).1,F.multiplier_relation hd (s x)⟩) hμ

end GeneralMultibrot.CriticalValueBlaschkeMotion
