/- Physical capture-family inputs, derived from actual L4.1 and exact
periodic marks of the true parameter chart. This file does not posit
any tail capture or boundary continuation. -/
module
public import GeneralMultibrot.UnboundedActualCaptureMotion
public import GeneralMultibrot.UnboundedMovingCommonDomain
public import GeneralMultibrot.UnboundedMovingUnitCapLabels
public import GeneralMultibrot.UnboundedMovingCycleMatching
@[expose] public section
noncomputable section
open Set Metric Filter Topology Function Complex
open GeneralMultibrot.UnboundedActualCaptureMotion GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedMovingOrbitTrack GeneralMultibrot.UnboundedMovingStepData
open GeneralMultibrot.UnboundedMovingCommonDomain GeneralMultibrot.UnboundedMovingUnitCapLabels
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedActualCaptureBasic
set_option maxHeartbeats 2000000

structure Basic (d p k N:ℕ)(D:Set ℂ)(Ψ Z B:ℂ  →  ℂ):Prop where
  hd:2≤d
  hp:0<p
  hk:2≤k
  hN:2≤N
  domO:IsOpen D
  dom0:ball (0:ℂ) 1⊆D
  ΨA:AnalyticOnNhd ℂ Ψ D
  ZA:AnalyticOnNhd ℂ Z D
  BA:AnalyticOnNhd ℂ B D
  Z0:Z 0=0
  ZP:∀μ∈D,ExactPeriodicPoint d (Ψ μ) (Z μ) (p*k)∧cycleMultiplier d (Ψ μ) (Z μ) (p*k)=μ^(d-1)
  BP:∀μ∈D,ExactPeriodicPoint d (Ψ μ) (B μ) p
  green:∀μ∈D,greenPotential d (Ψ μ) 0<(d:ℝ)^(-((4*N*(p*k):ℕ):ℝ))
  noRepeat:∀μ∈D,μ≠0  →  InjOn (fun l:ℕ=>criticalOrbit d (Ψ μ) l) (Iic (4*N*(p*k)))

/-- Exact basic physical data on the true cap. The uniform L4.1
theorem has already been matched to Ψ, not merely to another chart. -/
theorem basic_of_l41 {d p k N:ℕ}(hd:2≤d)(hp:0<p)(hk:2≤k)(hN:2≤N)
    {η:ℂ}{ε e σ:ℝ}(hη:‖η‖=1)(hε:0<ε)(he:0<e)(hεe:ε≤e)
    (hεσ:ε≤σ/((4*N:ℕ):ℝ)^2)
    {Ψ Z B:ℂ  →  ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e)))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε))(hB:AnalyticOnNhd ℂ B (ball (0:ℂ) (1+e)))
    (hZ0:Z 0=0)
    (hZP:∀μ∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ μ) (Z μ) (p*k)∧cycleMultiplier d (Ψ μ) (Z μ) (p*k)=μ^(d-1))
    (hBP:∀μ∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ μ) (B μ) p)
    (hL41:∀j:ℕ,2≤j  →  ∀μ∈ball (0:ℂ) (1+e),‖μ‖<1+σ/(j:ℝ)^2  →  
      greenPotential d (Ψ μ) 0<(d:ℝ)^(-((j*(p*k):ℕ):ℝ))∧
      (μ≠0  →  InjOn (fun l:ℕ=>criticalOrbit d (Ψ μ) l) (Iic (j*(p*k))))):
    Basic d p k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B:=by
  have hD:ball (0:ℂ) 1∪ball η ε⊆ball (0:ℂ) (1+e):=by
    intro μ hμ
    apply mem_ball_zero_iff.2
    rcases hμ with h|h
    · linarith [mem_ball_zero_iff.1 h]
    · have hh:=norm_add_le η (μ-η)
      rw [show η+(μ-η)=μ by ring,hη] at hh
      linarith [mem_ball_iff_norm.1 h]
  have hσ:0<σ:=by
    have hden:0<((4*N:ℕ):ℝ)^2:=by positivity
    have hh:= (le_div_iff₀ hden).1 hεσ
    exact (mul_pos hε hden).trans_le hh
  have hNorm:∀μ∈ball (0:ℂ) 1∪ball η ε,‖μ‖<1+σ/((4*N:ℕ):ℝ)^2:=by
    intro μ hμ
    rcases hμ with h|h
    · have hp:0<σ/((4*N:ℕ):ℝ)^2:=by positivity
      linarith [mem_ball_zero_iff.1 h]
    · have hh:=norm_add_le η (μ-η)
      rw [show η+(μ-η)=μ by ring,hη] at hh
      linarith [mem_ball_iff_norm.1 h]
  refine ⟨hd,hp,hk,hN,isOpen_ball.union isOpen_ball,subset_union_left,hΨ.mono hD,hZ,hB.mono hD,hZ0,hZP,fun μ hμ=>hBP μ (hD hμ),?_,?_⟩
  · intro μ hμ
    exact (hL41 (4*N) (by omega) μ (hD hμ) (hNorm μ hμ)).1
  · intro μ hμ
    exact (hL41 (4*N) (by omega) μ (hD hμ) (hNorm μ hμ)).2

namespace Basic
variable {d p k N:ℕ}{D:Set ℂ}{Ψ Z B:ℂ  →  ℂ}(A:Basic d p k N D Ψ Z B)
include A

def Y (θ:Bool  →  ℝ)(σ:Bool)(t:ℝ)(μ:ℂ):ℂ:=dynamicalDepthPoint d A.hd (Ψ μ) (θ σ) t

lemma hn : 0<p*k:=Nat.mul_pos A.hp (by have:=A.hk;omega)

lemma old_return {μ:ℂ}(hμ:μ∈D):PeriodicPointOfPeriod d (Ψ μ) (B μ) (p*k):=by
  refine ⟨A.hn,?_⟩
  change (criticalIter d (Ψ μ))^[p*k] (B μ)=B μ
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (A.BP μ hμ).periodic.2 k

lemma hnr : 1<(d:ℝ):=by exact_mod_cast (show 1<d by have:=A.hd;omega)

lemma ray_clearance {μ:ℂ}(hμ:μ∈D): (d:ℝ)^(p*k)*greenPotential d (Ψ μ) 0<(d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ)):=by
  have hG:=A.green μ hμ
  have hd0:0<(d:ℝ):=zero_lt_one.trans A.hnr
  calc _<(d:ℝ)^(p*k)*(d:ℝ)^(-((4*N*(p*k):ℕ):ℝ)):=mul_lt_mul_of_pos_left hG (pow_pos hd0 _)
       _=(d:ℝ)^(((p*k:ℕ):ℝ)-((4*N*(p*k):ℕ):ℝ)):=by rw [sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_natCast]
       _≤_:=(Real.rpow_le_rpow_of_exponent_le A.hnr.le (by
           have hN:=A.hN
           have h0:((N+2)*(p*k):ℕ)+(p*k)≤4*N*(p*k):=calc
             _=(N+3)*(p*k):=by ring
             _≤_:=Nat.mul_le_mul_right _ (by omega)
           have hh:(((N+2)*(p*k):ℕ):ℝ)+((p*k:ℕ):ℝ)≤((4*N*(p*k):ℕ):ℝ):=by exact_mod_cast h0
           linarith))


lemma rayAt (θ:Bool  →  ℝ)(hθ:∀σ,phaseAngle (θ σ)^(d^(p*k))=phaseAngle (θ σ))
    {μ:ℂ}(hμ:μ∈D):RaysAt d (Ψ μ) (p*k) (fun σ t=>A.Y θ σ t μ) ((N+2)*(p*k):ℕ):=
  actual_rays_at A.hd _ θ _ hθ (A.ray_clearance hμ)

lemma rayDom {μ:ℂ}(hμ:μ∈D){t:ℝ}(ht:t≤((N+2)*(p*k):ℕ)):
    greenPotential d (Ψ μ) 0<(d:ℝ)^(-t):=by
  have h:=A.ray_clearance hμ
  have hG:=greenPotential_nonneg d A.hd (Ψ μ) 0
  exact (le_mul_of_one_le_left hG (one_le_pow₀ A.hnr.le)).trans_lt (h.trans_le (Real.rpow_le_rpow_of_exponent_le A.hnr.le (by linarith)))

lemma y_diff (θ:Bool  →  ℝ)(σ:Bool){t:ℝ}(ht:t≤((N+2)*(p*k):ℕ)):
    DifferentiableOn ℂ (A.Y θ σ t) D:=
  depthPoint_differentiableOn A.hd A.domO A.ΨA.differentiableOn (θ σ) t (fun μ hμ=>A.rayDom hμ ht)

lemma y_ne_α (θ:Bool  →  ℝ){σ:Bool}{t:ℝ}{μ:ℂ}(hμ:μ∈D)(ht:t≤((N+2)*(p*k):ℕ)):
    A.Y θ σ t μ≠B μ:=by
  intro he
  have hY:=depthPoint_green A.hd (θ:=θ σ) (A.rayDom hμ ht)
  change greenPotential d (Ψ μ) (A.Y θ σ t μ)=(d:ℝ)^(-t) at hY
  rw [he,greenPotential_zero_of_mem_filled A.hd (periodicPoint_bounded_orbit (A.BP μ hμ).periodic)] at hY
  exact (Real.rpow_pos_of_pos (zero_lt_one.trans A.hnr) _).ne' hY.symm

lemma prefix_old_avoid {μ:ℂ}(hμ:μ∈D){j:ℕ}(hj:1≤j)(hjN:j≤N*(p*k)):
    criticalOrbit d (Ψ μ) j≠B μ:=by
  by_cases hm:μ=0
  · subst μ
    have hz:=A.ZP 0 (A.dom0 (mem_ball_self one_pos))
    rw [A.Z0] at hz
    have hShift:=exact_periodic_shift hz.1 j
    intro he
    have hP:ExactPeriodicPoint d (Ψ 0) (B 0) (p*k):=he ▸ hShift
    have hpEq:p*k=p:=hP.2.symm.trans (A.BP 0 (A.dom0 (mem_ball_self one_pos))).2
    nlinarith [A.hp,A.hk]
  · apply prefix_avoids_periodic A.hp (A.BP μ hμ).periodic (A.noRepeat μ hμ hm)
    have hpN:p≤p*k:=Nat.le_mul_of_pos_right _ (by have:=A.hk;omega)
    calc j+p≤N*(p*k)+(p*k):=Nat.add_le_add hjN hpN
         _=(N+1)*(p*k):=by ring
         _≤4*N*(p*k):=Nat.mul_le_mul_right _ (by have:=A.hN;omega)

/-- A uniform potential level separating all first N periods of the
actual critical orbit from every required finite-depth exterior point. -/
lemma mark_height {μ:ℂ}(hμ:μ∈D): (d:ℝ)^(N*(p*k))*greenPotential d (Ψ μ) 0<
    (d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ))/2:=by
  have hG:=A.green μ hμ
  have hd0:0<(d:ℝ):=zero_lt_one.trans A.hnr
  have h1:(d:ℝ)^(N*(p*k))*greenPotential d (Ψ μ) 0<
      (d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ)-1):=by
    calc _<(d:ℝ)^(N*(p*k))*(d:ℝ)^(-((4*N*(p*k):ℕ):ℝ)):=mul_lt_mul_of_pos_left hG (pow_pos hd0 _)
         _=(d:ℝ)^(((N*(p*k):ℕ):ℝ)-((4*N*(p*k):ℕ):ℝ)):=by rw [sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_natCast]
         _≤_:=Real.rpow_le_rpow_of_exponent_le A.hnr.le (by
           have hN:=A.hN
           have hNat:(2*N+2)*(p*k)+1≤4*N*(p*k):=Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right (show 2*N+2<4*N by omega) A.hn)
           have hN' : (N+2)*(p*k)+N*(p*k)+1≤4*N*(p*k):=calc
             _=(2*N+2)*(p*k)+1:=by ring
             _≤_:=hNat
           have hh:(((N+2)*(p*k):ℕ):ℝ)+((N*(p*k):ℕ):ℝ)+1≤((4*N*(p*k):ℕ):ℝ):=by exact_mod_cast hN'
           linarith)
  refine h1.trans_le ?_
  rw [sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_neg_one,div_eq_mul_inv]
  have hd2:(2:ℝ)≤d:=by exact_mod_cast A.hd
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hd2) (by positivity)

lemma y_ne_prefix (θ:Bool  →  ℝ){σ:Bool}{t:ℝ}{μ:ℂ}(hμ:μ∈D)(ht:t≤((N+2)*(p*k):ℕ)){l:ℕ}(hl:l≤N*(p*k)):
    A.Y θ σ t μ≠criticalOrbit d (Ψ μ) l:=by
  intro he
  have hY:=depthPoint_green A.hd (θ:=θ σ) (A.rayDom hμ ht)
  change greenPotential d (Ψ μ) (A.Y θ σ t μ)=(d:ℝ)^(-t) at hY
  rw [he,criticalOrbit,greenPotential_iterate d A.hd] at hY
  have hH:=A.mark_height hμ
  have hD: (d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ))≤(d:ℝ)^(-t):=Real.rpow_le_rpow_of_exponent_le A.hnr.le (by linarith)
  have h1: (d:ℝ)^l*greenPotential d (Ψ μ) 0≤(d:ℝ)^(N*(p*k))*greenPotential d (Ψ μ) 0:=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A.hnr.le hl) (greenPotential_nonneg d A.hd (Ψ μ) 0)
  have hp:0<(d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ)):=Real.rpow_pos_of_pos (zero_lt_one.trans A.hnr) _
  linarith

/-- True physical track on each analytic parameter step. -/
lemma track {φ:ℂ → ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))(hφD:MapsTo φ (ball 0 1) D):
    Track d k p (Ψ∘φ) (cycMark d (p*k) (Ψ∘φ) (Z∘φ)) (cycMark d p (Ψ∘φ) (B∘φ)):=
  actual_orbit_track A.hd A.hp A.hk (A.ΨA.differentiableOn.comp hφ hφD)
    (A.ZA.differentiableOn.comp hφ hφD) (A.BA.differentiableOn.comp hφ hφD)
    (fun t ht=>(A.ZP _ (hφD ht)).1) (fun t ht=>A.BP _ (hφD ht))

lemma track_free {φ:ℂ → ℂ}(hφD:MapsTo φ (ball 0 1) D)(hφ0:∀t∈ball (0:ℂ) 1,φ t≠0):
    FreePrefix d k p (Ψ∘φ) (cycMark d (p*k) (Ψ∘φ) (Z∘φ)) (cycMark d p (Ψ∘φ) (B∘φ)):=by
  apply actual_orbit_free_prefix A.hp A.hk (fun t ht=>(A.ZP _ (hφD ht)).1) (fun t ht=>A.BP _ (hφD ht))
  intro t ht
  exact (A.noRepeat (φ t) (hφD ht) (hφ0 t ht)).mono (Iic_subset_Iic.2 (by
    have hN:=A.hN
    exact (show 2*(p*k)≤4*N*(p*k) from Nat.mul_le_mul_right _ (by omega))))

/-- Actual common motion of the two periodic cycles, all chosen critical
prefix points, and both literal finite-depth side rays. At the initial
split the positive critical mark list is empty; afterwards it may
include the whole N-period prefix. -/
theorem capture_motion {φ:ℂ → ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))(hφD:MapsTo φ (ball 0 1) D)
    {M:ℕ}(hM:M≤N*(p*k))(hNonzero:M=0∨∀t∈ball (0:ℂ) 1,φ t≠0)(θ:Bool → ℝ):
    ∃H:GeneralMultibrot.Slod.Motion,
      (∀s∈ball (0:ℂ) 1,∀i:ℤ,H.H s (cycMark d (p*k) (Ψ∘φ) (Z∘φ) i 0)=cycMark d (p*k) (Ψ∘φ) (Z∘φ) i s)∧
      (∀s∈ball (0:ℂ) 1,∀i:ℤ,H.H s (cycMark d p (Ψ∘φ) (B∘φ) i 0)=cycMark d p (Ψ∘φ) (B∘φ) i s)∧
      (∀s∈ball (0:ℂ) 1,∀l∈Icc 1 M,H.H s (criticalOrbit d (Ψ (φ 0)) l)=criticalOrbit d (Ψ (φ s)) l)∧
      ∀s∈ball (0:ℂ) 1,∀σ (t:ℝ),t≤((N+2)*(p*k):ℕ)  → 
        H.H s (A.Y θ σ t (φ 0))=A.Y θ σ t (φ s):=by
  let c':ℂ → ℂ:=Ψ∘φ
  let w:=cycMark d (p*k) c' (Z∘φ)
  let a:=cycMark d p c' (B∘φ)
  have hWP:∀i,∀s∈ball (0:ℂ) 1,PeriodicPointOfPeriod d (c' s) (w i s) (p*k):=
    fun i s hs=>(cycMark_exact (A.ZP _ (hφD hs)).1 i).periodic
  have hAP:∀i,∀s∈ball (0:ℂ) 1,PeriodicPointOfPeriod d (c' s) (a i s) p:=
    fun i s hs=>(cycMark_exact (A.BP _ (hφD hs)) i).periodic
  have hNo:∀s∈ball (0:ℂ) 1,M≠0  →  InjOn (fun l:ℕ=>criticalOrbit d (c' s) l) (Iic (4*N*(p*k))):=by
    intro s hs hM0
    exact A.noRepeat (φ s) (hφD hs) (hNonzero.resolve_left hM0 s hs)
  have hD:∀s∈ball (0:ℂ) 1,InjOn (fun l:ℕ=>criticalOrbit d (c' s) l) (Icc 1 M):=by
    intro s hs i hi j hj he
    have hM0:M≠0:=by have:=hi.1;have:=hi.2;omega
    have hN':M≤4*N*(p*k):=hM.trans (Nat.mul_le_mul_right _ (by omega))
    exact hNo s hs hM0 (hi.2.trans hN') (hj.2.trans hN') he
  have hBound:∀l∈Icc 1 M,l+p*k≤4*N*(p*k):=by
    intro l hl
    calc l+p*k≤N*(p*k)+p*k:=Nat.add_le_add_right (hl.2.trans hM) _
         _=(N+1)*(p*k):=by ring
         _≤4*N*(p*k):=Nat.mul_le_mul_right _ (by have:=A.hN;omega)
  have hVanW:∀s∈ball (0:ℂ) 1,∀l∈Icc 1 M,∀i,criticalOrbit d (c' s) l≠w i s:=by
    intro s hs l hl i
    have hM0:M≠0:=by have:=hl.1;have:=hl.2;omega
    exact prefix_avoids_periodic A.hn (hWP i s hs) (hNo s hs hM0) (hBound l hl)
  have hVanA:∀s∈ball (0:ℂ) 1,∀l∈Icc 1 M,∀i,criticalOrbit d (c' s) l≠a i s:=by
    intro s hs l hl i
    have hM0:M≠0:=by have:=hl.1;have:=hl.2;omega
    have hp:p≤p*k:=Nat.le_mul_of_pos_right _ (by have:=A.hk;omega)
    exact prefix_avoids_periodic A.hp (hAP i s hs) (hNo s hs hM0) ((Nat.add_le_add_left hp _).trans (hBound l hl))
  let D₀:ℝ:=((N+2)*(p*k):ℕ)
  let h:ℝ:=(d:ℝ)^(-D₀)/2
  have hh:0≤h:=by positivity
  have hDepth:h<(d:ℝ)^(-D₀):=by
    have hP:0<(d:ℝ)^(-D₀):=Real.rpow_pos_of_pos (zero_lt_one.trans A.hnr) _
    unfold h;linarith
  have hG:∀s∈ball (0:ℂ) 1,(d:ℝ)^M*greenPotential d (c' s) 0≤h:=by
    intro s hs
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A.hnr.le hM) (greenPotential_nonneg d A.hd (c' s) 0)).trans (A.mark_height (hφD hs)).le
  exact actual_track_capture_motion (A.track hφ hφD) hWP hAP M D₀ h hh hDepth hD hVanW hVanA hG θ

end Basic
end GeneralMultibrot.UnboundedActualCaptureBasic
