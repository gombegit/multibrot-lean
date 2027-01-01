/-
The actual iterated normalized β-window around external angle 0.
The denominator is the real normalized degree d, not the global
absolute return degree. The physical sectors stay in the same
unramified gap and all actual lands pull back to the dividing point.
-/
module
public import GeneralMultibrot.ActualDLBetaAngularWindow
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualRawStripNesting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLBetaWindowTower
set_option maxHeartbeats 1500000

/-- The physically normalized old β branch gives exact angle windows
at every depth and actual noncritical landing point; this is the
behind-window ray geometry in the true model. -/
theorem actual_iterated_beta_window {d:ℕ}(hd:2≤d){c a b:ℂ}(hc:c∈multibrotSet d)
    (ha:criticalIter d c a=a)(hb:criticalIter d c b=b)(hab:a≠b)
    (hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    (hb0:(0:ℝ)∈landingAngles d hd c b)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c a) A B)(hA0:A<0)(hB0:0<B)(hB1:B<A+1)
    (hbS:b∈inside hd c a A B)(hcS:c∉inside hd c a A B):
    ∀t:ℕ,∃x:ℂ,(criticalIter d c)^[t] x=a∧x≠b∧
      A/(d:ℝ)^t∈landingAngles d hd c x∧B/(d:ℝ)^t∈landingAngles d hd c x∧
      b∈inside hd c x (A/(d:ℝ)^t) (B/(d:ℝ)^t)∧
      inside hd c x (A/(d:ℝ)^t) (B/(d:ℝ)^t)⊆inside hd c a A B:=by
  let f:=criticalIter d c
  let S:=inside hd c a A B
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hStar:=complete_star_avoids_adjacent_sector hd hc hG hB1
  have hMap (θ:ℝ)(hθ:θ∈landingAngles d hd c a):MapsTo f (actualClosedRay hd c θ a) (star d hd c a):=by
    have h:=actual_completed_ray_maps (k:=1) (b:=a) hd hc θ
    have hR:=actual_ray_shift_lands (k:=1) hd hc hθ
    rw[iterate_one,ha] at h hR
    exact h.mono_right (ray_sub_star hd hR)
  intro t
  induction t with
  | zero=>exact ⟨a,rfl,hab,by simpa using hG.1,by simpa using hG.2.1,by simpa using hbS,by simp⟩
  | succ t ih=>
    obtain ⟨x,hxa,hxb,hL,hR,hbX,hXS⟩:=ih
    have hxc:x≠c:=by intro he;rw[he] at hxa;exact hReg t hxa
    have hL0:A/(d:ℝ)^t<0:=div_neg_of_neg_of_pos hA0 (pow_pos hdR _)
    have hR0:0<B/(d:ℝ)^t:=div_pos hB0 (pow_pos hdR _)
    have hR1:B/(d:ℝ)^t<A/(d:ℝ)^t+1:=by
      have hW:(B-A)/(d:ℝ)^t<1:=(div_lt_one (pow_pos hdR _)).2 (by linarith[one_le_pow₀ hd1 (n:=t)])
      have he:B/(d:ℝ)^t-A/(d:ℝ)^t=(B-A)/(d:ℝ)^t:=by ring
      linarith
    have hcX:c∉inside hd c x (A/(d:ℝ)^t) (B/(d:ℝ)^t):=fun h=>hcS (hXS h)
    obtain ⟨v,hv,hvb,hVL,hVR,hbV,hBij⟩:=actual_zero_normalized_inverse_sector hd hc hb hxb hxc hb0 hL0 hR0 hR1 hL hR hbX hcX
    let V:=inside hd c v (A/(d:ℝ)^t/d) (B/(d:ℝ)^t/d)
    have hVcut:V⊆(cut hd c a A B)ᶜ:=by
      intro w hw hwG
      rcases hwG with h|h
      · exact disjoint_left.1 hStar (hMap A hG.1 h) (hXS (hBij.mapsTo hw))
      · exact disjoint_left.1 hStar (hMap B hG.2.1 h) (hXS (hBij.mapsTo hw))
    have hVS:V⊆S:=by
      have he:S=connectedComponentIn (cut hd c a A B)ᶜ b:=connectedComponentIn_eq hbS
      rw[he];exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hbV hVcut
    have ea:(A/(d:ℝ)^t)/(d:ℝ)=A/(d:ℝ)^(t+1):=by rw[pow_succ,div_div]
    have eb:(B/(d:ℝ)^t)/(d:ℝ)=B/(d:ℝ)^(t+1):=by rw[pow_succ,div_div]
    refine ⟨v,?_,hvb,ea ▸ hVL,eb ▸ hVR,?_,?_⟩
    · change f v=x at hv;change f^[t+1] v=a;rw[iterate_succ_apply,hv];exact hxa
    · simpa only [←ea,←eb] using hbV
    · simpa only [←ea,←eb] using hVS

/-- The physical angular window is uniformly wide enough at any
selected finite depth once the true two endpoints are periodic
with relative ray period dividing q. No approximate angle claim. -/
theorem actual_periodic_beta_window_lower {d q t:ℕ}(hd:2≤d)(hq:0<q){A B:ℝ}
    (hA:A<0)(hB:0<B)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^q)=phaseAngle B):
    (-1/((d:ℝ)^q-1)/(d:ℝ)^t ≥ A/(d:ℝ)^t) ∧
      (1/((d:ℝ)^q-1)/(d:ℝ)^t ≤ B/(d:ℝ)^t):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD:0<(d:ℝ)^q-1:=sub_pos.mpr (one_lt_pow₀ hd1 hq.ne')
  have hPh(s:ℝ)(hs:(phaseAngle s)^(d^q)=phaseAngle s):∃j:ℤ,((d:ℝ)^q-1)*s=(j:ℝ):=by
    rw[←phaseAngle_pow] at hs
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hs
    refine ⟨j,?_⟩
    push_cast at hj
    linarith
  obtain ⟨j,hj⟩:=hPh A hAP
  obtain ⟨k,hk⟩:=hPh B hBP
  have hjN:(j:ℝ)<0:=hj ▸ mul_neg_of_pos_of_neg hD hA
  have hkP:0<(k:ℝ):=hk ▸ mul_pos hD hB
  have hj1:j≤(-1:ℤ):=by
    have h:j<0:=by exact_mod_cast hjN
    omega
  have hk1:(1:ℤ)≤k:=by
    have h:0<k:=by exact_mod_cast hkP
    omega
  have hjR:(j:ℝ)≤ -1:=by exact_mod_cast hj1
  have hkR:(1:ℝ)≤k:=by exact_mod_cast hk1
  constructor
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hdR.le _)
    apply (le_div_iff₀ hD).2
    rw[mul_comm, hj]
    exact hjR
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hdR.le _)
    apply (div_le_iff₀ hD).2
    rw[mul_comm,hk]
    exact hkR

end GeneralMultibrot.ActualDLBetaWindowTower
