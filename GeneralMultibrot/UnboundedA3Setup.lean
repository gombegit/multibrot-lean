/-
Private GeneralMultibrot research development.
Connect actual closest named phases and the verified general-degree
bounded-phase transport to stationary coefficient and identity
estimates. All geometry is provided by proved cuspLemmas, not
additional analytic hypotheses.
-/
module
public import GeneralMultibrot.UnboundedA3StatNorm
public import GeneralMultibrot.UnboundedActualCuspTransport
public import GeneralMultibrot.UnboundedNearNeutralPhaseShift

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedBoundedIsolationCoefficients
open GeneralMultibrot.UnboundedBoundedIsolationUniformIdentity
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p]
variable (B : Cycle c p)

def ofExact {z : ℂ} (hp : ExactPeriodicPoint Deg.d c z p) : Cycle c p where
  b := fun i=>orbitPoint Deg.d c z i.val
  inj := fun i j h=>by
    have he : (⟨i.val,ZMod.val_lt i⟩:Fin p)=⟨j.val,ZMod.val_lt j⟩ :=
      orbitPoint_fin_injective hp h
    have hv := congrArg Fin.val he
    exact ZMod.val_injective p hv
  step := fun i=>by
    have hcast : ((i.val+1:ℕ):ZMod p)=i+1 := by rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
    have hv : (i+1).val=(i.val+1)%p := by rw [←hcast,ZMod.val_natCast]
    rw [hv,←orbitPoint_mod_period hp.periodic (i.val+1),orbitPoint_succ]
    rfl

@[simp] theorem ofExact_zero {z : ℂ} (hp : ExactPeriodicPoint Deg.d c z p) :
    (ofExact hp).b 0=z := by simp [ofExact]

theorem shiftStationary (h : B.Stationary) (t : ZMod p) : (B.shift t).Stationary := by
  obtain ⟨A⟩ := h
  have hA := UnboundedNearNeutralPhaseShift.shiftedInvariantCycleData B.exact_at_zero A t.val
  refine ⟨?_⟩
  change InvariantCycleData Deg.d p c (B.b (0+t))
  rw [zero_add,←ZMod.natCast_zmod_val t,←B.actual_orbit]
  exact hA

theorem shiftRatio {K : ℝ} (h : RatioLe B K) (t : ZMod p) : RatioLe (B.shift t) K := by
  obtain ⟨i,j,hij,hmin,hK⟩ := h
  refine ⟨i-t,j-t,fun he=>hij (sub_left_injective he),?_,?_⟩
  · intro m
    change ‖B.b (i-t+t)‖≤‖B.b (m+t)‖
    rw [sub_add_cancel];exact hmin _
  · change ‖B.b (j-t+t)‖≤K*‖B.b (i-t+t)‖
    rw [sub_add_cancel,sub_add_cancel];exact hK
end Cycle

theorem named_phase_transport {c : ℂ} {p : ℕ} [NeZero p]
    (B : Cycle c p) {j : ℕ} (hp : 2≤p) (hcl : Closest B j) (hj : ell B j≠0)
    {ρ C : ℝ} (hρ : 0<ρ) (hρ3 : ρ<1/3) (hC : 1≤C) (htr : Transport B ρ C) :
    BoundedPhaseTransport Deg.d p c (B.b 0) (sp B) ρ C := by
  have h0 : pt B 0=B.b 0 := by simp [pt]
  have hf : f c=criticalIter Deg.d c := by funext z; rw [f_eq,criticalIter]
  have hPhase (i : ℕ) : orbitPoint Deg.d c (B.b 0) i=pt B i := B.actual_orbit i
  refine ⟨fun i _=>sp_pos hp i,fun i _=>?_,?_,?_,?_,?_,?_⟩
  · rw [hcl.sp_zero hp hj]
    exact hcl.le_sp hp i
  · unfold sp
    rw [pt_p]
  · intro i hi k hk hik
    rw [hPhase,hPhase]
    rw [norm_sub_rev]
    exact sp_le (pt_mem B k) (pt_ne hk hi hik.symm)
  · intro i hi
    by_cases h : i=0
    · subst i; change InjOn id _; exact injOn_id _
    · have hh := htr.inj 0 i (Nat.pos_of_ne_zero h) hi
      simpa only [h0,hf,orbitPoint] using hh
  · intro i hi x hx
    rw [hPhase]
    by_cases h : i=0
    · subst i
      simp only [orbitPoint,Function.iterate_zero,id_eq,h0]
      exact ball_subset_ball (show ρ*sp B 0≤sp B 0/3 by nlinarith [mul_le_mul_of_nonneg_right hρ3.le (sp_pos (B:=B) hp 0).le]) hx
    · have hh := (htr.bound 0 i (Nat.pos_of_ne_zero h) hi x (by rwa [h0])).1
      simpa only [hf,orbitPoint,h0,zero_add] using hh
  · intro i hi x hx
    rw [hPhase]
    by_cases h : i=0
    · subst i; simp only [orbitPoint,Function.iterate_zero,id_eq,h0]
      have hnon : 0≤‖x-B.b 0‖/sp B 0 := div_nonneg (norm_nonneg _) (sp_pos hp 0).le
      exact ⟨mul_le_of_le_one_left hnon (inv_le_one_of_one_le₀ hC),le_mul_of_one_le_left hnon hC⟩
    · have hh := (htr.bound 0 i (Nat.pos_of_ne_zero h) hi x (by rwa [h0])).2
      simpa only [hf,orbitPoint,h0,zero_add] using hh

/-- Uniform closest-pair coefficients from actual transport. -/
theorem named_coef_bound {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
    {j : ℕ} (hp : 2≤p) (hcl : Closest B j) (hj : ell B j≠0)
    (hm0 : B.mult≠0) (hm1 : B.mult≠1) (hstat : B.Stationary)
    {ρ C : ℝ} (hρ : 0<ρ) (hρ3 : ρ<1/3) (hC : 1≤C) (htr : Transport B ρ C)
    (i : ZMod p) :
    ‖ell B j*B.a i‖ ≤ C*(1+32*C^2/ρ)*(1+‖ell B j*B.a 0‖) := by
  obtain ⟨A⟩ := hstat
  have hG := named_phase_transport B hp hcl hj hρ hρ3 hC htr
  have hh := actual_bounded_phase_coefficients Deg.hd (a:=A.initialCoeff) hρ hC hG
    (show cycleMultiplier Deg.d c (B.b 0) p≠0 by rwa [B.actual_mult]) i.val (ZMod.val_lt i).le
  have hi := B.actual_coeff hm0 hm1 A i.val
  rw [ZMod.natCast_zmod_val] at hi
  have hzero := B.actual_coeff hm0 hm1 A 0
  rw [poleCoeff,Nat.cast_zero] at hzero
  rw [hi,hzero,hcl.sp_zero hp hj,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hh
  simp only [norm_mul]
  have hX : 0≤‖ell B j‖*‖B.a 0‖ := by positivity
  have hY : 0≤32*C^2/ρ := by positivity
  exact hh.trans (by nlinarith [mul_nonneg hX hY,mul_nonneg (mul_nonneg (show 0≤C by linarith) hY) hX])

/-- Fixed disk identity from the actual normalized return in the
complex closest-pair affine coordinate (the normalized real scale
is transported by an exact unit rotation). -/
theorem named_fixed_identity
    {c : ℕ→ℂ} {p : ℕ→ℕ} [∀ n,NeZero (p n)]
    (B : ∀ n,Cycle (c n) (p n)) (j : ℕ→ℕ)
    (hp : ∀ n,2≤p n) (hcl : ∀ n,Closest (B n) (j n))
    (hj : ∀ n,ell (B n) (j n)≠0) (hm0 : ∀ n,(B n).mult≠0)
    (hμ : Tendsto (fun n=>(B n).mult) atTop (𝓝 1))
    (hstat : ∀ n,(B n).Stationary) {ρ C : ℝ}
    (hρ : 0<ρ) (hρ3 : ρ<1/3) (hC : 1≤C)
    (htr : ∀ n,Transport (B n) ρ C) :
    ∃ r>0,∀ ε>0,∀ᶠ n in atTop,∀ x∈ball (0:ℂ) r,‖GG (B n) (j n) x-x‖≤ε := by
  let A : ∀ n,InvariantCycleData Deg.d (p n) (c n) ((B n).b 0) := fun n=>Classical.choice (hstat n)
  let z := fun n=>(B n).b 0
  let s := fun n=>sp (B n)
  have hm : ∀ n,cycleMultiplier Deg.d (c n) (z n) (p n)=(B n).mult := fun n=>(B n).actual_mult
  have hG : ∀ n,BoundedPhaseTransport Deg.d (p n) (c n) (z n) (s n) ρ C := fun n=>
    named_phase_transport (B n) (hp n) (hcl n) (hj n) hρ hρ3 hC (htr n)
  have hμ' : Tendsto (fun n=>cycleMultiplier Deg.d (c n) (z n) (p n)) atTop (𝓝 1) := by
    simpa only [hm] using hμ
  have hId := actual_bounded_isolation_fixed_disk_identity Deg.hd p c z (fun n=>(B n).exact_at_zero)
    (fun n=>by rw [hm];exact hm0 n) hμ' A s hρ hC hG
  refine ⟨ρ/2,by positivity,fun ε hε=>?_⟩
  filter_upwards [hId ε hε] with n hn x hx
  have hs0 : s n 0=‖ell (B n) (j n)‖ := (hcl n).sp_zero (hp n) (hj n)
  have hsC : (s n 0:ℂ)≠0 := Complex.ofReal_ne_zero.2 (sp_pos (hp n) 0).ne'
  let e := ell (B n) (j n)/(s n 0:ℂ)
  have he : ‖e‖=1 := by
    unfold e
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sp_pos (hp n) 0).le]
    change ‖ell (B n) (j n)‖/s n 0=1
    rw [hs0,div_self (norm_ne_zero_iff.2 (hj n))]
  have he0 : e≠0 := norm_ne_zero_iff.1 (by rw [he];exact one_ne_zero)
  have hxe : e*x∈closedBall (0:ℂ) (ρ/2) := by
    rw [mem_closedBall_zero_iff,norm_mul,he,one_mul]
    exact (mem_ball_zero_iff.1 hx).le
  have hh := hn (e*x) hxe
  have heq : normalizedPartial Deg.d (c n) (z n) (s n) (p n) (e*x)=e*GG (B n) (j n) x := by
    unfold normalizedPartial GG Psi PsiI
    rw [(hG n).last,lm_zero,show orbitPoint Deg.d (c n) (z n) (p n)=z n from (B n).exact_at_zero.periodic.2]
    change ((f (c n))^[p n] (z n+(s n 0:ℂ)*(e*x))-z n)/(s n 0:ℂ)=_
    have hxEq : (s n 0:ℂ)*(e*x)=ell (B n) (j n)*x := by
      unfold e;field_simp
    rw [hxEq,show pt (B n) 0=z n by simp [z,pt]]
    unfold e
    field_simp [hj n,hsC]
  rw [heq,←mul_sub,norm_mul,he,one_mul] at hh
  exact hh
end GeneralMultibrot.UnboundedA2
