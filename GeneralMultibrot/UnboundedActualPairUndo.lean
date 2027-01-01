/- Actual phase-by-phase inverse transport for Proposition 9.5(a).
The critical-value phase crosses no critical point before one full
return and therefore has no extra logarithmic loss. -/
module
public import GeneralMultibrot.UnboundedActualPairPartialReturn
public import GeneralMultibrot.UnboundedActualArmHalfplane
public import GeneralMultibrot.UnboundedActualSideAngleApprox
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPeriodicAngle
open GeneralMultibrot.UnboundedActualPartialArmShift GeneralMultibrot.UnboundedActualPairPartialReturn
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.UnboundedActualSideAngleApprox GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedActualArmHalfplane
namespace GeneralMultibrot.UnboundedActualPairUndo
set_option maxHeartbeats 1800000

lemma phaseAngle_half:phaseAngle (1/2)=-1:=by
  unfold phaseAngle
  rw [show (2*π*(1/2):ℝ)=π by ring,exp_pi_mul_I]

lemma phaseAngle_neg_half:phaseAngle (-(1/2))=-1:=by rw [phaseAngle_neg,phaseAngle_half];simp

lemma phaseAngle_ne_neg_one {α:ℝ} (hα:α∈Ioo (-(1/2):ℝ) (1/2)):phaseAngle α≠-1:=by
  intro he
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (he.trans phaseAngle_half.symm)
  have hL:(-1:ℝ)<k:=by linarith [hα.1]
  have hU:(k:ℝ)<0:=by linarith [hα.2]
  exact (by omega:¬((-1:ℤ)<k∧k<0)) ⟨by exact_mod_cast hL,by exact_mod_cast hU⟩

lemma periodic_power_ne_neg_one {d:ℕ} {α:ℝ} (hα:α∈Ioo (-(1/2):ℝ) (1/2))
    (hP:Per d α): (phaseAngle α)^d≠-1:=by
  intro he
  obtain ⟨h0,q,hq,hp⟩:=hP
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
  have he2:((phaseAngle α)^d)^2=1:=by rw [he];norm_num
  have hh:(phaseAngle α)^2=1:=by
    calc (phaseAngle α)^2 = ((phaseAngle α)^(d^(m+1)))^2:=by rw [hp]
      _=(((phaseAngle α)^d)^2)^(d^m):=by rw [←pow_mul,←pow_mul,←pow_mul,pow_succ d m];congr 1; ring
      _=1:=by rw [he2,one_pow]
  exact phaseAngle_ne_neg_one hα ((sq_eq_one_iff.1 hh).resolve_left h0)

/-- Every actual partial return of a centered periodic internal
direction has a representative STRICTLY between -1/2 and 1/2.
This also handles odd d; -1 cannot appear from such a periodic orbit. -/
lemma actual_partial_pair_image_centered {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    {α θ:ℝ} (h:Pair d p hd c G j α θ) (hα:α∈Ioo (-(1/2):ℝ) (1/2)):
    ∃ β∈Ioo (-(1/2):ℝ) (1/2),∃r:ℤ,(partialExponent d p j m:ℝ)*α=β+r∧
      Pair d p hd c G ((j+m)%p) β ((d:ℝ)^m*θ):=by
  let e:=partialExponent d p j m
  have hN:‖(phaseAngle α)^e‖=1:=by rw [norm_pow,norm_phaseAngle,one_pow]
  obtain ⟨β,hβL,hβU,hβ⟩:=angle_centered hN
  have hN1:(phaseAngle α)^e≠-1:=by
    rcases partialExponent_eq (d:=d) (p:=p) (j:=j) (m:=m) with he|he
    · change (phaseAngle α)^(partialExponent d p j m)≠-1
      rw [he,pow_one]
      exact phaseAngle_ne_neg_one hα
    · change (phaseAngle α)^(partialExponent d p j m)≠-1
      rw [he]
      exact periodic_power_ne_neg_one hα ⟨h.nonzero,h.periodic⟩
  have hβL':-(1/2:ℝ)<β:=lt_of_le_of_ne hβL (fun h=>hN1 (hβ.symm.trans (h ▸ phaseAngle_neg_half)))
  obtain ⟨r,hr⟩:=phaseAngle_eq_iff.1 (show phaseAngle ((e:ℝ)*α)=phaseAngle β by rw [phaseAngle_pow,hβ])
  exact ⟨β,⟨hβL',hβU⟩,r,hr,actual_partial_pair_image hd hc G hj hm h hr⟩

lemma centered_deck_bound {d p j m:ℕ} (hd:2≤d) {α β:ℝ}
    (hα:α∈Ioo (-(1/2):ℝ) (1/2)) (hβ:β∈Ioo (-(1/2):ℝ) (1/2))
    {r:ℤ}(he:(partialExponent d p j m:ℝ)*α=β+r):
    |(r:ℝ)| ≤ (d:ℝ) ∧ (partialExponent d p j m = 1 → r = 0) := by
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have hE:0≤(partialExponent d p j m:ℝ):=Nat.cast_nonneg _
  have hD:(partialExponent d p j m:ℝ)≤d:=by
    rcases partialExponent_eq (d:=d) (p:=p) (j:=j) (m:=m) with h|h <;> rw [h] <;> norm_cast <;> omega
  have ha:|α|≤1/2:=abs_le.2 ⟨hα.1.le,hα.2.le⟩
  have hb:|β|≤1/2:=abs_le.2 ⟨hβ.1.le,hβ.2.le⟩
  have hr:(r:ℝ)=(partialExponent d p j m:ℝ)*α-β:=by linarith
  constructor
  · rw [hr]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hE]
    nlinarith [mul_le_mul_of_nonneg_left ha hE]
  · intro h
    rw [h,Nat.cast_one,one_mul] at he
    have hL:(-1:ℝ)<r:=by linarith [hα.1,hβ.2]
    have hU:(r:ℝ)<1:=by linarith [hα.2,hβ.1]
    have hL':(-1:ℤ)<r:=by exact_mod_cast hL
    have hU':r<1:=by exact_mod_cast hU
    omega

/-- The actual undo estimate: general phase has an additive O_d(log k)
cost; a noncritical traversal has exactly zero cost. -/
theorem actual_partial_pair_undo {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    {P Q A B:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,P (A y)=G.H j (exp (-y))) (hA0:A 0=0)
    (hBc:ContinuousOn B H) (hBm:∀ y∈H,‖B y‖<1)
    (hBe:∀ y∈H,Q (B y)=G.H ((j+m)%p) (exp (-y))) (hB0:B 0=0)
    {α β θ:ℝ} (hα:α∈Ioo (-(1/2):ℝ) (1/2)) (hβ:β∈Ioo (-(1/2):ℝ) (1/2))
    (r:ℤ) (he:(partialExponent d p j m:ℝ)*α=β+r)
    {L L':ℝ→ℂ} (hL:End d hd c P A α θ L) (hL':End d hd c Q B β ((d:ℝ)^m*θ) L')
    {M:ℝ} (hMid:dd 0 (B ((Real.log 2:ℂ)))≤M)
    (hHoriz:∀a b:ℝ,dd (B ((Real.log 2:ℂ)+angleLog a)) (B ((Real.log 2:ℂ)+angleLog b))≤
      (2*π/Real.log 2)*|a-b|):
    ∀ s:ℝ,dd 0 (L (s+m))≤dd 0 (L' s)+2*M+(2*π/Real.log 2)*(d:ℝ) ∧
      (partialExponent d p j m=1→dd 0 (L (s+m))≤dd 0 (L' s)):=by
  obtain ⟨R,T,hRd,hRm,hR0,hTd,hTm,hTe,hTi,hTB,hT0,hRet⟩:=
    actual_partial_pair_end_return hd hc G hj hm hP hQ hAc hAm hAe hA0 hBc hBm hBe hB0 r he hL hL'
  have ht:0≤Real.log 2:=Real.log_nonneg one_le_two
  have hY:(Real.log 2:ℂ)∈H:=by change 0≤((Real.log 2:ℝ):ℂ).re;rw [Complex.ofReal_re];exact ht
  let x:=B ((Real.log 2:ℂ))
  have hx:‖x‖<1:=hBm _ hY
  have hTx:‖T x‖<1:=mem_ball1.1 (hTm (mem_ball1.2 hx))
  have hTz:‖T 0‖<1:=mem_ball1.1 (hTm (mem_ball_self one_pos))
  have hCost:dd x (T x)≤(2*π/Real.log 2)*|(r:ℝ)|:=by
    have hh:=hHoriz 0 r
    rw [show angleLog 0=0 by simp [angleLog],add_zero,zero_sub,abs_neg] at hh
    change dd x (T (B (Real.log 2)))≤_
    rw [hTB _ hY]
    exact hh
  obtain ⟨hrr,hr0⟩:=centered_deck_bound hd (p:=p) (j:=j) (m:=m) hα hβ he
  have hC:0≤2*π/Real.log 2:=by positivity
  have hDeck:dd 0 (T 0)≤2*M+(2*π/Real.log 2)*(d:ℝ):=by
    have hh:=dd_tri (a:=0) (b:=x) (c:=T 0) (by simp) hx hTz
    have hh':=dd_tri (a:=x) (b:=T x) (c:=T 0) hx hTx hTz
    rw [hTi _ _ hx (by simp),dd_comm x 0] at hh'
    have hh'' := hCost.trans (mul_le_mul_of_nonneg_left hrr hC)
    linarith
  intro s
  have hu:‖L' s‖<1:=mem_ball1.1 (hL'.lift s).1
  have hTu:‖T (L' s)‖<1:=mem_ball1.1 (hTm (mem_ball1.2 hu))
  have hR:=dd_map hRd hRm (a:=0) (b:=T (L' s)) (by simp) hTu
  rw [hR0,←hRet] at hR
  refine ⟨?_,?_⟩
  · have hh:=dd_tri (a:=0) (b:=T 0) (c:=T (L' s)) (by simp) hTz hTu
    rw [hTi _ _ (by simp) hu] at hh
    linarith
  · intro hE
    have hrz:=hr0 hE
    rw [hT0 hrz _ (hL'.lift s).1] at hR
    exact hR

end GeneralMultibrot.UnboundedActualPairUndo
