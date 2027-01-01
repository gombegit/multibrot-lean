/- Actual satellite tails may start at any genuine center (including a
primitive prefix), not only the main component. The starting delay is
intrinsic and all tail constants may depend on this fixed center, never
on its later denominators, periods or tail length. -/
module
public import GeneralMultibrot.UnboundedActualEq81
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedActualRadiusPhaseShift
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualEq81
namespace GeneralMultibrot.UnboundedActualTailDelay
set_option maxHeartbeats 1800000

/-- The conformal radius is intrinsic to an open physical disk and its basepoint. -/
lemma disk_radius_eq {U:Set ℂ}{z:ℂ}(hU:IsOpen U)(A B:DiskCoordinates U z):
    ‖deriv A.φ 0‖=‖deriv B.φ 0‖:=by
  have hz:z∈U:=A.φ0 ▸ A.φb.mapsTo (mem_ball_self one_pos)
  have h₁:=radius_mul_le hU hz A B differentiable_id (mapsTo_id U) rfl
  have h₂:=radius_mul_le hU hz B A differentiable_id (mapsTo_id U) rfl
  exact le_antisymm (by simpa using h₁) (by simpa using h₂)

/-- Extend a supplied closed phase chart to interior inverse coordinates,
without altering its forward map on any point. -/
def phase_disk {U:Set ℂ}{z:ℂ}(C:ClosedPhaseChart U z):DiskCoordinates U z:=by
  classical
  let ψ:=invFunOn C.H (ball (0:ℂ) 1)
  have hψd:DifferentiableOn ℂ ψ U:=by
    have h:=DifferentiableOn.invFunOn C.holo isOpen_ball C.bijInner.injOn
    rwa [C.bijInner.image_eq] at h
  have hψ0:ψ z=0:=by
    rw [← C.base]
    exact C.bijInner.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hInv:=C.bijInner.invOn_invFunOn
  exact ⟨ψ,C.H,hψd,C.holo,C.bijInner.symm hInv.symm,C.bijInner,
    hInv.2,hInv.1,hψ0,C.base⟩

@[simp] lemma phase_disk_phi {U:Set ℂ}{z:ℂ}(C:ClosedPhaseChart U z):
    (phase_disk C).φ=C.H:=rfl

lemma data_ups_zero_eq {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (M N:Data d n c)(s:ℝ):M.ups s 0=N.ups s 0:=by
  obtain ⟨C,hC⟩:=M.G.chart 0 (Nat.zero_le _)
  obtain ⟨D,hD⟩:=N.G.chart 0 (Nat.zero_le _)
  have hr:M.r 0=N.r 0:=by
    unfold Data.r
    rw [hC,hD]
    simpa only [phase_disk_phi] using disk_radius_eq (fatouComponent_isOpen d c _) (phase_disk C) (phase_disk D)
  have hR:M.R s 0=N.R s 0:=by
    unfold Data.R
    exact disk_radius_eq (actual_green_sublevel_properties hd hc.mem_multibrotSet (level_pos hd s)).1 (M.A s 0) (N.A s 0)
  rw [Data.ups,Data.ups,hr,hR]

lemma data_delay_eq {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (M N:Data d n c):M.delay hd hc=N.delay hd hc:=by
  apply le_antisymm
  · apply M.delay_le hd hc (N.delay_spec hd hc).1
    rw [data_ups_zero_eq hd hc M N]
    exact (N.delay_spec hd hc).2
  · apply N.delay_le hd hc (M.delay_spec hd hc).1
    rw [data_ups_zero_eq hd hc N M]
    exact (M.delay_spec hd hc).2

/-- A finite physical satellite tail based at an arbitrary fixed center. -/
inductive Tail (d Q p₀:ℕ)(c₀:ℂ):ℕ→ℂ→Prop
  | base (h:IsCenter d c₀ p₀):Tail d Q p₀ c₀ p₀ c₀
  | sat {p k:ℕ}{a b:ℂ}:Tail d Q p₀ c₀ p a→Link d p k a b→k≤Q→Tail d Q p₀ c₀ (p*k) b

/-- A single uniform delay bound along every such tail, with dependence
on the initial center allowed, but no dependence on any later period. -/
theorem actual_tail_delay {d p₀:ℕ}(hd:2≤d){c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ CT:ℝ,0<CT∧∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Tail d Q p₀ c₀ n c→
      ∀(hc:IsCenter d c n)(M:Data d n c),(M.delay hd hc:ℝ)≤CT*Real.log (Real.log (10*(Q:ℝ))):=by
  obtain ⟨B,hB,hStep⟩:=actual_edge_delay_contraction hd E hE
  obtain ⟨M₀⟩:=exists_data hd hc₀
  let CT:ℝ:=4*(B+1)+(M₀.delay hd hc₀:ℝ)
  have hCT:0<CT:=by dsimp [CT];positivity
  refine ⟨CT,hCT,?_⟩
  intro Q hQ n c hTail
  have hL:1≤Real.log (Real.log (10*(Q:ℝ))):=(LL_bounds hQ).1
  induction hTail with
  | base h =>
    intro hc M
    rw [data_delay_eq hd hc M M₀]
    have hh: (M₀.delay hd hc₀:ℝ)≤CT:=by dsimp [CT];linarith
    exact hh.trans (le_mul_of_one_le_right hCT.le hL)
  | @sat p k a b hTail lk hk ih =>
    intro hc M
    obtain ⟨P⟩:=exists_data hd lk.ha
    have hParent:=ih lk.ha P
    have h:=hStep p k a b lk P M (Real.log (10*(Q:ℝ))) ((LL_bounds hQ).2 k lk.hk hk) hL
    have hC:4*B≤CT:=by
      dsimp [CT]
      linarith [show 0≤(M₀.delay hd hc₀:ℝ) by positivity]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) (show 0≤Real.log (Real.log (10*(Q:ℝ))) by linarith)]

/-- Arbitrary physical starting-center version of the all-phase Eq. 8.1. -/
theorem actual_tail_eq81 {d p₀:ℕ}(hd:2≤d){c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ B C:ℝ,0<B∧0<C∧∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Tail d Q p₀ c₀ n c→
      ∀(hc:IsCenter d c n)(M:Data d n c),∀j<n,∀s:ℝ,
        B*Real.log (Real.log (10*(Q:ℝ)))≤s/n→
        M.ups s j≤(Real.log (10*(Q:ℝ)))^C*level d (s/n):=by
  obtain ⟨CT,hCT,hD⟩:=actual_tail_delay hd hc₀ E hE
  let B:=CT+2
  let C:=(CT+2)*Real.log (d:ℝ)
  have hLg:0 < Real.log (d:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  refine ⟨B,C,by dsimp [B];positivity,by dsimp [C];positivity,?_⟩
  intro Q hQ n c hCh hc M j hj s hs
  let L:=Real.log (10*(Q:ℝ))
  have hL:1 ≤ Real.log L:=(LL_bounds hQ).1
  have hLpos:0 < L:=by
    dsimp [L];apply Real.log_pos
    have hQR:(2:ℝ) ≤ Q:=by exact_mod_cast hQ
    linarith
  have hτ:=hD Q hQ n c hCh hc M
  have hS:(M.delay hd hc:ℝ)+1 ≤ s/n:=by
    dsimp [B] at hs
    nlinarith
  have h:=actual_eq81_from_delay hd hc M s hS hj
  have hdR:0 < (d:ℝ):=by positivity
  have hPower:(d:ℝ)^((M.delay hd hc:ℝ)+2) ≤ L^C:=by
    rw [←Real.log_le_log_iff (Real.rpow_pos_of_pos hdR _) (Real.rpow_pos_of_pos hLpos _),Real.log_rpow hdR,Real.log_rpow hLpos]
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_right (show (M.delay hd hc:ℝ)+2 ≤ (CT+2)*Real.log L by
      nlinarith) hLg.le]
  have hLog2:Real.log 2 ≤ 1:=(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  calc
    _ ≤ Real.log 2*(d:ℝ)^((M.delay hd hc:ℝ)+2)*level d (s/n):=h
    _ ≤ L^C*level d (s/n):=by
      apply mul_le_mul_of_nonneg_right _ (level_pos hd _).le
      exact (mul_le_of_le_one_left (by positivity) hLog2).trans hPower
end GeneralMultibrot.UnboundedActualTailDelay
