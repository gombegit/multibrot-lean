/- True outer return on a normalized parent annulus: the inverse
degree-d power traverses d turns of the target annulus, and the
holomorphic earlier inclusion has exactly one simple zero over the
image of its marked critical point. Exact log increments force one
source return turn. No arbitrary choice of integer phase. -/
module
public import GeneralMultibrot.ActualRingMarkedLog
public import GeneralMultibrot.ActualGRHolomorphicDiskMotion
public import GeneralMultibrot.ActualOuterAccessLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.ActualGRHolomorphicDiskMotion
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_outer_return_marked_degree {d:ℕ}(hd:0<d){K:Set ℂ}
    (A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K)
    {x f:ℂ→ℂ}(hXd:DifferentiableOn ℂ x (S A.h))(hXm:MapsTo x (S A.h) (ball 0 1))
    (hPow:∀z∈S A.h,(x z)^d=A.P z)
    (hfd:DifferentiableOn ℂ f (ball (0:ℂ) 1))(hF0:f 0∈K)
    (hSimple:deriv f 0≠0)(hUnique:∀z∈ball (0:ℂ) 1,f z=f 0→z=0)
    (hF:MapsTo (f∘x) (S A.h) (ball (0:ℂ) 1\K)):
    ∃Φ:ℂ→ℂ,DifferentiableOn ℂ Φ (S A.h)∧MapsTo Φ (S A.h) (S A.h)∧
      (∀z∈S A.h,A.P (Φ z)=f (x z))∧
      (∀z∈S A.h,Φ (z+(d:ℂ))=Φ z+1):=by
  have hS:=A.chart.af.h_pos
  have hSnon:(S A.h).Nonempty:=⟨(A.h/2:ℝ)*I,by simp[S,mul_im,hS]⟩
  have hSc:IsSimplyConnected (S A.h):=(convex_S _).isSimplyConnected hSnon
  have hNon:∀z∈S A.h,x z≠0:=by
    intro z hz he
    have hzK: A.P z∉K:=(A.chart.af.maps hz).2
    rw[←hPow _ hz,he,zero_pow (Nat.ne_of_gt hd)] at hzK
    exact hzK h0
  obtain ⟨L,hLd,hLe,hLp⟩:=actual_ring_marked_log (show ball (0:ℂ) 1\K⊆Kᶜ from fun z hz=>hz.2)
    A.exteriorPair A.chart h0
  obtain ⟨M,hMd,hMe,hMp⟩:=actual_ring_marked_log (show ball (0:ℂ) 1\K⊆Kᶜ from fun z hz=>hz.2)
    A.exteriorPair A.chart hF0
  obtain ⟨l,hld,hle⟩:=holomorphic_log (isOpen_S _) hSc hXd hNon
  let g:=fun z:ℂ=>f z-f 0
  have hgd:DifferentiableOn ℂ g (ball 0 1):=hfd.sub_const _
  have hOrder:analyticOrderAt g 0=1:=by
    have ha:=hgd.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
    exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp[g])
      (by change deriv (fun z=>f z-f 0) 0≠0; rw[deriv_sub_const];exact hSimple)
  obtain ⟨H,hHd,hH0,hHE⟩:=holomorphic_power_factor (d:=1) (by omega) one_pos hgd (by simpa using hOrder)
  have hHn:∀z∈ball (0:ℂ) 1,H z≠0:=by
    intro z hz h
    have hEq:=hHE z hz
    simp only[pow_one,h,mul_zero] at hEq
    have hz0:=hUnique z hz (sub_eq_zero.mp hEq)
    exact hH0 (hz0 ▸ h)
  obtain ⟨b,hbd,hbe⟩:=holomorphic_log isOpen_ball
    ((convex_ball (0:ℂ) 1).isSimplyConnected ⟨0,mem_ball_self one_pos⟩) hHd hHn
  obtain ⟨z₀,hz₀⟩:=hSnon
  obtain ⟨w₀,hw₀,hRw⟩:=A.chart.af.surj _ (hF hz₀)
  obtain ⟨Φ,hΦd,hΦm,hΦe,hΦ0⟩:=A.chart.af.lift _ (isOpen_S _) (convex_S _)
    (f∘x) (hfd.comp hXd hXm) hF z₀ hz₀ w₀ hw₀ hRw
  have hD:(d:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt hd)
  have hLpow:∀z∈S A.h,exp ((d:ℂ)*l z)=exp (L z):=by
    intro z hz
    rw[exp_nat_mul,hle _ hz,hPow _ hz,hLe _ hz,sub_zero]
  have hML:∀z∈S A.h,exp (M (Φ z))=exp (l z+b (x z)):=by
    intro z hz
    rw[hMe _ (hΦm hz),hΦe _ hz,exp_add,hle _ hz,hbe _ (hXm hz)]
    have he:=hHE (x z) (hXm hz)
    simpa only[g,pow_one,Function.comp_apply] using he
  refine ⟨Φ,hΦd,hΦm,hΦe,?_⟩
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
  have hxP:x (z+(d:ℂ))=x z:=by
    rw[←hle _ hz',←hle _ hz,hlΔ,exp_sub,exp_two_pi_mul_I,div_one]
  have hΦEq:A.P (Φ (z+(d:ℂ)))=A.P (Φ z):=by
    rw[hΦe _ hz',hΦe _ hz];simp only[Function.comp_apply,hxP]
  obtain ⟨n,hn⟩:=A.fibers _ (hΦm hz) _ (hΦm hz') hΦEq.symm
  have hΔ':=log_unique (convex_S _).isPreconnected (hMd.comp hΦd hΦm).continuousOn
    (hld.add (hbd.comp hXd hXm)).continuousOn hML hz hz'
  change M (Φ (z+(d:ℂ)))-M (Φ z)= (l (z+(d:ℂ))+b (x (z+(d:ℂ))))-(l z+b (x z)) at hΔ'
  rw[hn,actual_marked_log_integer_shift hMp n _ (hΦm hz),hxP,hlΔ] at hΔ'
  have hNum:(n:ℂ)*(2*π*I)=1*(2*π*I):=by linear_combination -hΔ'
  have hn1:(n:ℂ)=1:=mul_right_cancel₀ (show (2*π*I:ℂ)≠0 from two_pi_I_ne_zero) hNum
  rw[hn,hn1]

end GeneralMultibrot.ActualNormalizedFilledEnd
