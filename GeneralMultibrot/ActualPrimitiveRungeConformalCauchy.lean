/- Polynomial approximation of holomorphic data on a compact full K
inside one genuine conformal disk. An ordinary disk Cauchy integral
is transported by a univalent map using its analytic divided
difference; the off-K pole family is in the closed polynomial
algebra by the actual pole-moving theorem. Therefore the entire
Cauchy integral, and hence the physical holomorphic function, is in
that closed algebra. No Mergelyan theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveRungePoleClosure
public import GeneralMultibrot.ProperExterior
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot.ActualPrimitiveRungePoleClosure
open scoped Ring
namespace GeneralMultibrot.ActualPrimitiveRungeConformalCauchy
set_option autoImplicit false
set_option maxHeartbeats 6500000

/-- Bounded linear maps commute with the genuine Banach-valued
circle integral, under actual circle integrability. -/
theorem actual_circleIntegral_map {E F:Type*}
    [NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℂ F][CompleteSpace F]
    (L:E→L[ℂ]F){P:ℂ→E}{r:ℝ}(hP:CircleIntegrable P 0 r):
    L (circleIntegral P 0 r)=circleIntegral (L∘P) 0 r:=by
  rw[circleIntegral,circleIntegral,←L.intervalIntegral_comp_comm ((circleIntegrable_iff r).1 hP)]
  congr 1
  ext t
  simp[Function.comp_def,map_smul]

/-- Cauchy integral on the physical contour φ(circle r), written as
an ordinary circle integral in the univalent disk coordinate. -/
theorem actual_univalent_disk_cauchy {φ F:ℂ→ℂ}{U:Set ℂ}
    (hφ:DifferentiableOn ℂ φ (ball 0 1))(hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1){w₀:ℂ}(hw₀:w₀∈ball (0:ℂ) r):
    circleIntegral (fun w=> (F (φ w)*deriv φ w)*(φ w-φ w₀)⁻¹) 0 r=
      (2*Real.pi*Complex.I:ℂ)*F (φ w₀):=by
  let B:=dslope φ w₀
  have hw₀1:w₀∈ball (0:ℂ) 1:=ball_subset_ball hr1.le hw₀
  have hφ0:AnalyticAt ℂ φ w₀:=hφ.analyticAt (isOpen_ball.mem_nhds hw₀1)
  have hD:deriv φ w₀≠0:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball hφ hφi hw₀1
  have hB(w:ℂ)(hw:w∈ball (0:ℂ) 1):AnalyticAt ℂ B w:=
    (hφ.analyticAt (isOpen_ball.mem_nhds hw)).dslope _
  have hBn(w:ℂ)(hw:w∈ball (0:ℂ) 1):B w≠0:=by
    by_cases he:w=w₀
    · subst w;simpa[B,dslope_same] using hD
    · have hNe:φ w≠φ w₀:=fun hh=>he (hφi hw hw₀1 hh)
      have hh:=sub_smul_dslope φ w₀ w
      change (w-w₀)•B w=φ w-φ w₀ at hh
      intro h0;rw[h0,smul_zero] at hh;exact hNe (sub_eq_zero.1 hh.symm)
  let G:ℂ→ℂ:=fun w=>F (φ w)*deriv φ w/B w
  have hG:DifferentiableOn ℂ G (closedBall 0 r):=by
    intro w hw
    have hw1:=closedBall_subset_ball hr1 hw
    have hA:AnalyticAt ℂ φ w:=hφ.analyticAt (isOpen_ball.mem_nhds hw1)
    have hFA:AnalyticAt ℂ (F∘φ) w:=
      (hF.analyticAt (hU.mem_nhds (hφU hw1))).comp hA
    exact ((hFA.mul hA.deriv).div (hB w hw1) (hBn w hw1)).differentiableAt.differentiableWithinAt
  have hC:=hG.circleIntegral_sub_inv_smul hw₀
  have hG0:G w₀=F (φ w₀):=by
    dsimp[G,B];rw[dslope_same];field_simp [hD]
  have hEq:EqOn (fun w=>F (φ w)*deriv φ w*(φ w-φ w₀)⁻¹)
      (fun w=>(w-w₀)⁻¹•G w) (sphere 0 r):=by
    intro w hw
    have hwne:w≠w₀:=fun he=>(sphere_disjoint_ball.ne_of_mem hw hw₀) he
    have hw1:=closedBall_subset_ball hr1 (sphere_subset_closedBall hw)
    have hφne:φ w≠φ w₀:=fun he=>hwne (hφi hw1 hw₀1 he)
    have hh:=sub_smul_dslope φ w₀ w
    change (w-w₀)*B w=φ w-φ w₀ at hh
    dsimp[G]
    simp only[smul_eq_mul,←hh]
    field_simp [sub_ne_zero.2 hwne,hBn w hw1,sub_ne_zero.2 hφne]
    <;> ring
  rw[circleIntegral.integral_congr hr.le hEq,hC,hG0,smul_eq_mul]

section Compact
variable {K:Set ℂ}[CompactSpace K]

/-- The physical function's BCF restriction belongs to the exact
closed algebra of complex polynomials on K. The surrounding domain
need only admit one true conformal disk encompassing K. -/
theorem actual_holomorphic_disk_restriction_in_poly_closure
    (hK:IsClosed K)(hConn:IsPreconnected Kᶜ)
    {φ F:ℂ→ℂ}{U:Set ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))
    (hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hRoom:K⊆φ ''ball 0 r):
    ∃f:BoundedContinuousFunction K ℂ,
      (∀z:K,f z=F z)∧f∈polyClosure (coord (K:=K)):=by
  let A:=BoundedContinuousFunction K ℂ
  let Z:A:=coord (K:=K)
  let S:=polyClosure Z
  let T:Submodule ℂ A:=S.toSubmodule
  letI:IsClosed (T:Set A):=(Algebra.adjoin ℂ ({Z}:Set A)).isClosed_topologicalClosure
  have hKU:K⊆U:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hRoom hz
    exact hφU (ball_subset_ball hr1.le hw)
  let f:A:=BoundedContinuousFunction.mkOfCompact
    ⟨fun z:K=>F z,(hF.continuousOn.mono hKU).domRestrict⟩
  let P:ℂ→A:=fun w=>(F (φ w)*deriv φ w)•GeneralMultibrot.ActualPrimitiveRungePoleClosure.resolvent Z (φ w)
  have hSphere(w:ℂ)(hw:w∈sphere (0:ℂ) r):φ w∉K:=by
    intro hz
    obtain ⟨v,hv,he⟩:=hRoom hz
    have hw1:=closedBall_subset_ball hr1 (sphere_subset_closedBall hw)
    have hv1:=ball_subset_ball hr1.le hv
    exact (sphere_disjoint_ball.ne_of_mem hw hv) (hφi hv1 hw1 he).symm
  have hPC:ContinuousOn P (sphere 0 r):=by
    intro w hw
    have hw1:=closedBall_subset_ball hr1 (sphere_subset_closedBall hw)
    have hA:AnalyticAt ℂ φ w:=hφ.analyticAt (isOpen_ball.mem_nhds hw1)
    have hFA:AnalyticAt ℂ (F∘φ) w:=
      (hF.analyticAt (hU.mem_nhds (hφU hw1))).comp hA
    have hRes:AnalyticAt ℂ (GeneralMultibrot.ActualPrimitiveRungePoleClosure.resolvent Z) (φ w):=by
      have hLin:AnalyticAt ℂ (fun a:ℂ=>algebraMap ℂ A a-Z) (φ w):=by
        have ha:AnalyticAt ℂ (fun a:ℂ=>a•(1:A)) (φ w):=analyticAt_id.smul analyticAt_const
        simpa only[Algebra.smul_def,mul_one] using! ha.sub (analyticAt_const (v:=Z))
      exact (analyticOnNhd_inverse _ (actual_coordinate_resolvent_unit (hSphere w hw))).comp
        (f := fun a : ℂ => algebraMap ℂ A a - Z) hLin
    exact ((hFA.mul hA.deriv).smul (hRes.comp hA)).continuousAt.continuousWithinAt
  have hPI:CircleIntegrable P 0 r:=hPC.circleIntegrable hr.le
  let I:A:=circleIntegral P 0 r
  let Q:A→L[ℂ](A ⧸ T):=T.mkQL
  have hZero:EqOn (Q∘P) 0 (sphere 0 r):=by
    intro w hw
    have he:GeneralMultibrot.ActualPrimitiveRungePoleClosure.resolvent Z (φ w)∈S:=actual_all_off_compact_poles_in_poly_closure hK hConn _ (hSphere w hw)
    have hp:P w∈S:=S.smul_mem he _
    change T.mkQL (P w)=0
    rw[Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hp
  have hI0:Q I=0:=by
    change Q (circleIntegral P 0 r)=0
    rw[actual_circleIntegral_map Q hPI,circleIntegral.integral_congr hr.le hZero]
    simp[circleIntegral]
  have hIS:I∈S:=by
    change T.mkQL I=0 at hI0
    rwa[Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hI0
  have hExact:I=(2*Real.pi*Complex.I:ℂ)•f:=by
    ext z
    obtain ⟨w₀,hw₀,he⟩:=hRoom z.2
    let L:A→L[ℂ]ℂ:=BoundedContinuousFunction.evalCLM ℂ z
    have hL:EqOn (L∘P) (fun w=>F (φ w)*deriv φ w*(φ w-φ w₀)⁻¹) (sphere 0 r):=by
      intro w hw
      change (F (φ w)*deriv φ w)*GeneralMultibrot.ActualPrimitiveRungePoleClosure.resolvent Z (φ w) z=_
      rw[actual_coordinate_resolvent_apply (hSphere w hw),he]
    change L (circleIntegral P 0 r)=(2*Real.pi*Complex.I:ℂ)*F z
    rw[actual_circleIntegral_map L hPI,circleIntegral.integral_congr hr.le hL,
      actual_univalent_disk_cauchy hφ hφi hU hF hφU hr hr1 hw₀,he]
  have h2i:(2*Real.pi*Complex.I:ℂ)≠0:=by simp[Real.pi_ne_zero,Complex.I_ne_zero]
  have hfEq:f=(2*Real.pi*Complex.I:ℂ)⁻¹•I:=by rw[hExact,inv_smul_smul₀ h2i]
  refine ⟨f,fun _=>rfl,?_⟩
  rw[hfEq]
  exact S.smul_mem hIS _

/-- Concrete uniform approximation by a single complex polynomial,
not merely finite rational functions. -/
theorem actual_holomorphic_disk_polynomial_approximation
    (hK:IsClosed K)(hConn:IsPreconnected Kᶜ)
    {φ F:ℂ→ℂ}{U:Set ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))
    (hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hRoom:K⊆φ ''ball 0 r)
    {ε:ℝ}(hε:0<ε):∃P:ℂ[X],∀z∈K,‖P.eval z-F z‖<ε:=by
  obtain ⟨f,hf,hpoly⟩:=actual_holomorphic_disk_restriction_in_poly_closure hK hConn hφ hφi hU hF hφU hr hr1 hRoom
  have hCl:f∈closure ((Algebra.adjoin ℂ ({coord (K:=K)}:Set (BoundedContinuousFunction K ℂ))):Set (BoundedContinuousFunction K ℂ)):=hpoly
  obtain ⟨p,hp,hDist⟩:=Metric.mem_closure_iff.1 hCl ε hε
  rw[Algebra.adjoin_singleton_eq_range_aeval] at hp
  obtain ⟨P,rfl⟩:=hp
  refine ⟨P,fun z hz=>?_⟩
  let w:K:=⟨z,hz⟩
  have hN:‖((aeval (coord (K:=K)) P)-f) w‖≤‖(aeval (coord (K:=K)) P)-f‖:=
    ((aeval (coord (K:=K)) P)-f).norm_coe_le_norm w
  have hE:(aeval (coord (K:=K)) P) w=P.eval z:=by
    clear hN hDist
    induction P using Polynomial.induction_on' with
    | add P Q hp hq=>rw[map_add,Polynomial.eval_add];simp[hp,hq]
    | monomial n a=>rw[Polynomial.aeval_monomial,Polynomial.eval_monomial];simp[coord, w, Algebra.smul_def]
  change ‖(aeval (coord (K:=K)) P) w-f w‖≤_ at hN
  rw[hE,hf] at hN
  apply hN.trans_lt
  simpa[dist_eq_norm,norm_sub_rev] using hDist

end Compact
end GeneralMultibrot.ActualPrimitiveRungeConformalCauchy
