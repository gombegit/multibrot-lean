/- SOURCE ONLY. These two physical landing limits are consequences
of the actual retained round, not additional geometric axioms.
No claim about a global deck shift follows from these limits alone. -/
module
public import GeneralMultibrot.ActualB13LongBasedInversePair
public import GeneralMultibrot.ActualB13SinglePhysicalPin
public import GeneralMultibrot.ActualReverseSelectedPhysicalRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
open GeneralMultibrot.LittleCycleDynamics (iterate_holo)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻" => ball (0:ℂ) 1

/-- Literal centering of the very same retained B8 normalized
cover, not the unrelated Riemann-map center b₀. -/
theorem actual_B13_retained_cover_zero {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)):
    (V.W n i).Φ 0=(criticalIter d c)^[i.val] (T.cell (n+1)).y:=by
  let W:=V.W n i
  let a:=(criticalIter d c)^[i.val] (T.cell (n+1)).y
  have ha:a∈T.K n i:=
    (actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n)
      (show (0:ℝ)<1 by norm_num) (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1))
      (T.cell n) (T.cell (n+1)) (T.nest n) i).2.2.1
  have hV:a∈W.A.V:=W.A.KV ha
  have hD:W.A.H a∈W.A.D:=W.A.HV (mem_image_of_mem _ hV)
  have hp:W.p 0=W.D.ψ (W.A.H a):=(V.full n i).data.hp0
  change W.A.Q (W.D.φ (W.p 0))=a
  rw[hp,W.D.left _ hD]
  exact W.A.QH hV

/-- The needed return is regular at the actual next divider.
Only its known full period at n+2 is used; its exact period need
not be the return length n+1. -/
theorem actual_B13_retained_long_return_regular {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d)
    (n:ℕ)(k:Fin (T.p (n+1))):
    deriv ((criticalIter d c)^[T.p (n+1)-k.val])
      ((criticalIter d c)^[k.val] (T.cell (n+2)).y) ≠ 0:=by
  let f:=criticalIter d c
  let P:=T.p (n+2)
  let y:=(T.cell (n+2)).y
  let x:=f^[k.val] y
  have hPer:PeriodicPointOfPeriod d c x P:=by
    refine ⟨T.p_pos _,?_⟩
    change f^[P] (f^[k.val] y)=f^[k.val] y
    rw[←iterate_add_apply,Nat.add_comm P k.val,iterate_add_apply]
    rw[show f^[P] y=y from (T.cell (n+2)).returnFix]
  have hFull:deriv (f^[P]) x≠0:=by
    have h:=hc.2.1 x P hPer
    rw[deriv_iterate_eq_cycleMultiplier]
    intro he
    rw[he,norm_zero] at h
    norm_num at h
  have hP:T.p (n+1)≤P:=by
    change T.p (n+1)≤T.p (n+1)*T.q (n+1)
    calc
      T.p (n+1)=T.p (n+1)*1:=by simp
      _≤T.p (n+1)*T.q (n+1):=Nat.mul_le_mul_left _ (by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega)
  exact actual_B13_short_return_regular hd ((Nat.sub_le _ _).trans hP) hFull

/-- Reassemble the actual long parent-side landing from the same
raw round member at r=q-j.  In particular this also applies to
r=q (closing j=0), not the unreturned initial beta. -/
theorem actual_B13_retained_parent_low_from_round {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}{i:Fin p}{j:Fin q}{Φ₀ Φᵢ I J Dₛ:ℂ→ℂ}
    {zret zraw:ℝ→ℂ}{θ:ℝ}{σ:ℝ→ℝ}
    (hForward:∀z∈𝔻,Φᵢ (J z)=(criticalIter d c)^[i.val] (Φ₀ ((I^[q-j.val]) z)))
    (hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻)
    (hDm:MapsTo Dₛ 𝔻 𝔻)
    (hRaw:∀ᶠ t in 𝓝[>] (0:ℝ),Dₛ (zret t)=zraw t)
    (hRay:∀ᶠ t in 𝓝[>] (0:ℝ),Φ₀ ((I^[q-j.val]) (zraw t))=physicalStrip hd c (σ t,θ))
    (hAngle:θ∈landingAngles d hd c ((criticalIter d c)^[j.val*p] y))
    (hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))):
    Tendsto (fun t=>Φᵢ (J (Dₛ (zret t)))) (𝓝[>] (0:ℝ))
      (𝓝 ((criticalIter d c)^[j.val*p+i.val] y)):=by
  have hL:Tendsto (fun t:ℝ=>physicalStrip hd c (t,θ)) (𝓝[>]0)
      (𝓝 ((criticalIter d c)^[j.val*p] y)):=by
    simp only[physicalStrip_eq_angle_ray];exact hAngle
  have hcont:Continuous ((criticalIter d c)^[i.val]):=(iterate_holo d c i.val).continuous
  have hT:=hcont.continuousAt.tendsto.comp (hL.comp hσ)
  rw[←iterate_add_apply,Nat.add_comm i.val] at hT
  apply hT.congr'
  filter_upwards[hret,hRaw,hRay] with t ht hraw hray
  simp only[Function.comp_apply]
  rw[hForward _ (hDm ht),hraw,hray]

/-- Same G₀, same returned beta, same based child inverse. The
literal retained center establishes the required second limit. -/
theorem actual_B13_retained_child_low_from_Gzero {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(k:Fin (T.p (n+1)))
    {J' G₀:ℂ→ℂ}{γ:ℝ→ℂ}
    (hJ'd:DifferentiableOn ℂ J' 𝔻)(hJ'0:J' 0=0)
    (hG₀Low:Tendsto (fun t=>G₀ (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>(V.W (n+1) k).Φ (J' (G₀ (γ t)))) (𝓝[>] (0:ℝ))
      (𝓝 ((criticalIter d c)^[k.val] (T.cell (n+2)).y)):=by
  let W:=V.W (n+1) k
  have hz:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  have hp:GeneralMultibrot.CanonicalHyperbolic.Univ W.Ω W.p:=
    ⟨W.cover.diff,W.cover.maps,W.cover.deriv_ne,W.cover.lift⟩
  obtain ⟨hΦd,_⟩:=actual_filled_projection_regular W.A W.D hp sdiff_subset
  have hJL:=((hJ'd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto).comp hG₀Low
  rw[hJ'0] at hJL
  have hL:=((hΦd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto).comp hJL
  rw[←actual_B13_retained_cover_zero V (n+1) k]
  exact hL

end GeneralMultibrot.ActualNormalizedFilledEnd
