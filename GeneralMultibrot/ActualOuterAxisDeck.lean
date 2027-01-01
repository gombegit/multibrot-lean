/- Exact outer global-axis deck calibration, from the genuine
parent-ring access step. The negative parent-to-outer generator
appears on BOTH sides, yielding the same positive d-to-one
deck relation used for the inner petal axes. -/
module
public import GeneralMultibrot.ActualParentOuterFunnelFactor
public import GeneralMultibrot.ActualRingMarkedLog
public import GeneralMultibrot.ActualDeckFollowPinnedMark
public import GeneralMultibrot.ActualPetalLocalDeckCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.CanonicalWinding GeneralMultibrot.PowerCovering
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_outer_ring_power_period {d:ℕ}(hd:0<d){K:Set ℂ}
    (A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K)
    {x:ℂ→ℂ}(hXd:DifferentiableOn ℂ x (S A.h))
    (hPow:∀z∈S A.h,(x z)^d=A.P z):
    ∀z∈S A.h,x (z+(d:ℂ))=x z:=by
  have hS:=A.chart.af.h_pos
  have hNon:∀z∈S A.h,x z≠0:=by
    intro z hz he
    have hzK:A.P z∉K:=(A.chart.af.maps hz).2
    rw[←hPow _ hz,he,zero_pow hd.ne'] at hzK
    exact hzK h0
  obtain ⟨L,hLd,hLe,hLp⟩:=actual_ring_marked_log (show ball (0:ℂ) 1\K⊆Kᶜ from fun z hz=>hz.2)
    A.exteriorPair A.chart h0
  obtain ⟨l,hld,hle⟩:=holomorphic_log (isOpen_S _)
    ((convex_S _).isSimplyConnected ⟨(A.h/2:ℝ)*I,by simp[S,hS]⟩) hXd hNon
  have hD:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  have hLpow:∀z∈S A.h,exp ((d:ℂ)*l z)=exp (L z):=by
    intro z hz
    rw[exp_nat_mul,hle _ hz,hPow _ hz,hLe _ hz,sub_zero]
  intro z hz
  have hz':z+(d:ℂ)∈S A.h:=by simpa only[Int.cast_natCast] using add_mem hz (d:ℤ)
  have hΔ:=log_unique (convex_S _).isPreconnected (hld.const_mul (d:ℂ)).continuousOn hLd.continuousOn
    hLpow hz hz'
  have hLp':L (z+(d:ℂ))=L z-(d:ℂ)*(2*π*I):=by
    simpa only[Int.cast_natCast] using actual_marked_log_integer_shift hLp (d:ℤ) z hz
  have hlΔ:l (z+(d:ℂ))=l z-2*π*I:=by
    apply (mul_left_cancel₀ hD)
    rw[show (d:ℂ)*(l z-2*π*I)=(d:ℂ)*l z-(d:ℂ)*(2*π*I) by ring]
    rw[hLp'] at hΔ
    linear_combination hΔ
  rw[←hle _ hz',←hle _ hz,hlΔ,exp_sub,exp_two_pi_mul_I,div_one]

theorem actual_outer_axis_deck {d:ℕ}(hd:0<d){K Y:Set ℂ}
    (A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K)
    {p P:ℂ→ℂ}{N:Filter ℂ}{h:ℝ}(hp:Univ Y p)(B:AF Y N P h)
    (hY0:(0:ℂ)∉Y)
    {V G f:ℂ→ℂ}
    (hV:DifferentiableOn ℂ V (ball 0 1))(hG:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))
    (hPower:∀z∈ball (0:ℂ) 1,(V z)^d=p z)
    (hComp:∀z∈ball (0:ℂ) 1,p (G z)=f (V z))
    {Λ:ℂ→ℂ}(hΛm:MapsTo Λ (S A.h) (S h))
    (hΛp:∀z∈S A.h,Λ (z+1)=Λ z-1)
    {κ₁ κ₂:ℝ→ℂ}{l₁ l₂:ℂ→ℂ}
    (L:OuterAccessLift p A.P A.h κ₁ l₁)(M:OuterAccessLift p A.P A.h κ₂ l₂)
    (E₁ E₂:ActualLiftedEnd p P h)
    (hE₁:∀z∈S A.h,E₁.T' (Λ z)=l₁ z)(hE₂:∀z∈S A.h,E₂.T' (Λ z)=l₂ z)
    {Φ:ℂ→ℂ}(hΦm:MapsTo Φ (S A.h) (S A.h))
    (hStep:∀z∈S A.h,G (l₂ z)=l₁ (Φ z))(hΦp:∀z∈S A.h,Φ (z+(d:ℂ))=Φ z+1):
    ∀z∈S h,G (E₂.T' (z+(d:ℂ)))=E₁.T' (E₁.T (G (E₂.T' z))+1):=by
  let x:=V∘l₂
  have hXd:DifferentiableOn ℂ x (S A.h):=hV.comp M.holo M.maps
  have hPow:∀z∈S A.h,(x z)^d=A.P z:=fun z hz=>(hPower _ (M.maps hz)).trans (M.proj _ hz)
  have hXper:=actual_outer_ring_power_period hd A h0 hXd hPow
  have hΛper:∀n:ℕ,∀z∈S A.h,Λ (z+(n:ℂ))=Λ z-(n:ℂ):=by
    intro n
    induction n with
    | zero=>intro z hz;simp
    | succ n ih=>
      intro z hz
      have hz':z+(n:ℂ)∈S A.h:=by simpa only[Int.cast_natCast] using add_mem hz (n:ℤ)
      push_cast
      rw[←add_assoc,hΛp _ hz',ih _ hz]
      ring
  let a:ℂ:=(A.h/2:ℝ)*I
  have ha:a∈S A.h:=by simp[a,S,A.chart.af.h_pos]
  have ha':a+(d:ℂ)∈S A.h:=by simpa only[Int.cast_natCast] using add_mem ha (d:ℤ)
  let s:=Λ (a+(d:ℂ))
  have hs:s∈S h:=hΛm ha'
  have hs':s+(d:ℂ)=Λ a:=by dsimp[s];rw[hΛper d _ ha];ring
  have hP₀:∀z∈S h,p (E₂.T' z)=P z:=by
    intro z hz
    rw[←E₂.proj _ (E₂.maps' hz),E₂.right _ hz]
  have hPhysicalRootSeed:V (E₂.T' (s+(d:ℂ)))=V (E₂.T' s):=by
    rw[hs',hE₂ _ ha,show s=Λ (a+(d:ℂ)) from rfl,hE₂ _ ha']
    exact (hXper a ha).symm
  let X₁:ℂ→ℂ:=fun z=>V (E₂.T' (z+(d:ℂ)))
  let X₂:ℂ→ℂ:=V∘E₂.T'
  have hShift:MapsTo (fun z:ℂ=>z+(d:ℂ)) (S h) (S h):=fun z hz=>by simpa[S] using hz
  have hX₂c:ContinuousOn X₂ (S h):=(hV.comp E₂.diff' E₂.maps').continuousOn
  have hX₁c:ContinuousOn X₁ (S h):=hX₂c.comp (by fun_prop) hShift
  have hEq:∀z∈S h,(X₁ z)^d=(X₂ z)^d:=by
    intro z hz
    change (V (E₂.T' (z+(d:ℂ))))^d=(V (E₂.T' z))^d
    rw[hPower _ (E₂.maps' (hShift hz)),hPower _ (E₂.maps' hz),hP₀ _ (hShift hz),hP₀ _ hz]
    simpa only[Int.cast_natCast] using B.per hz (d:ℤ)
  have hNon:∀z∈S h,X₂ z≠0:=by
    intro z hz he
    have H:=hp.maps (E₂.maps' hz)
    rw[←hPower _ (E₂.maps' hz),show V (E₂.T' z)=0 from he,zero_pow hd.ne'] at H
    exact hY0 H
  have hAll:=eq_of_npow_eq hd (convex_S h).isPreconnected hX₁c hX₂c hEq hNon hs hPhysicalRootSeed
  have hPhysical:∀z∈S h,p (G (E₂.T' (z+(d:ℂ))))=p (G (E₂.T' z)):=by
    intro z hz
    rw[hComp _ (E₂.maps' (hShift hz)),hComp _ (E₂.maps' hz),
      show V (E₂.T' (z+(d:ℂ)))=V (E₂.T' z) from hAll hz]
  have hPinned:G (E₂.T' (s+(d:ℂ)))=E₁.T' (E₁.T (G (E₂.T' s))+1):=by
    rw[hs',hE₂ _ ha,hStep _ ha,←hE₁ _ (hΦm ha)]
    have hS:G (E₂.T' s)=E₁.T' (Λ (Φ (a+(d:ℂ)))):=by
      rw[show s=Λ (a+(d:ℂ)) from rfl,hE₂ _ ha',hStep _ ha',hE₁ _ (hΦm ha')]
    rw[hS,E₁.right _ (hΛm (hΦm ha')),hΦp _ ha,hΛp _ (hΦm ha)]
    simp only[sub_add_cancel]
  exact actual_deck_follow_from_pinned_mark hp B B.h_pos E₁ E₂ hG hGm hPhysical hs hPinned

end GeneralMultibrot.ActualNormalizedFilledEnd
