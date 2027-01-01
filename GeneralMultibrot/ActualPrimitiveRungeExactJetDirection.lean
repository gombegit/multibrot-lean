/- Runge approximation preserving the literal normalized tangent jet.
Instead of correcting Taylor coefficients individually, divide off
z^(d+1) in the actual extended witness (removable singularity),
approximate the holomorphic quotient, and multiply back. Thus a
nonzero analytic scalar derivative detected by an extended physical
germ is detected by an ENTIRE polynomial perturbation on every
larger bounded common Banach chart. -/
module
public import GeneralMultibrot.ActualPrimitiveRungeConformalCauchy
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Asymptotics
open GeneralMultibrot.ActualPrimitiveRungePoleClosure
open GeneralMultibrot.ActualPrimitiveRungeConformalCauchy
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
namespace GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
set_option autoImplicit false
set_option maxHeartbeats 6500000

/-- The actual normalized high-order tangent quotient extends
holomorphically across its sole apparent singularity at zero. -/
theorem actual_high_jet_holomorphic_division {U:Set ℂ}(hU:IsOpen U)(hU0:(0:ℂ)∈U)
    {F:ℂ→ℂ}(hF:DifferentiableOn ℂ F U){m:ℕ}(hm:0<m)
    (hO:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^m)):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G U∧∀z∈U,F z=F 0+z^m*G z:=by
  let H:ℂ→ℂ:=fun z=>(F z-F 0)/z^m
  obtain ⟨C,hC⟩:=isBigO_iff.1 hO
  obtain ⟨ρ,hρ,hBall⟩:=Metric.eventually_nhds_iff_ball.1 ((show ∀ᶠ z in 𝓝 (0:ℂ), z∈U from hU.mem_nhds hU0).and hC)
  have hDiff:DifferentiableOn ℂ H (ball (0:ℂ) ρ\{0}):=by
    intro z hz
    have hf: DifferentiableAt ℂ F z:=hF.differentiableAt (hU.mem_nhds (hBall z hz.1).1)
    exact ((hf.sub (differentiableAt_const (F 0))).div (differentiableAt_id.pow m)
      (pow_ne_zero _ (show id z ≠ (0:ℂ) from hz.2))).differentiableWithinAt
  have hBdd:BddAbove (norm ∘ H '' (ball (0:ℂ) ρ\{0})):=by
    refine ⟨C,?_⟩
    rintro t ⟨z,hz,rfl⟩
    change ‖H z‖≤C
    rw[show H z=(F z-F 0)/z^m from rfl,norm_div,div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero _ hz.2))]
    exact (hBall z hz.1).2
  let G:=Function.update H 0 (limUnder (𝓝[≠] (0:ℂ)) H)
  have hRem:DifferentiableOn ℂ G (ball 0 ρ):=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hρ) hDiff hBdd
  refine ⟨G,?_,?_⟩
  · intro z hz
    by_cases hz0:z=0
    · subst z;exact (hRem.differentiableAt (ball_mem_nhds _ hρ)).differentiableWithinAt
    · have hf:DifferentiableAt ℂ F z:=hF.differentiableAt (hU.mem_nhds hz)
      have hHD:DifferentiableAt ℂ H z:=(hf.sub (differentiableAt_const (F 0))).div
        (differentiableAt_id.pow m) (pow_ne_zero _ hz0)
      have hEq:H=ᶠ[𝓝 z]G:=by
        filter_upwards[isOpen_ne.mem_nhds hz0] with w hw
        simp[G,Function.update_of_ne hw]
      exact (hHD.congr_of_eventuallyEq hEq.symm).differentiableWithinAt
  · intro z hz
    by_cases he:z=0
    · subst z;simp[zero_pow hm.ne']
    · simp[G,Function.update_of_ne he,H];field_simp [pow_ne_zero m he] <;> ring

section Compact
variable {K:Set ℂ}[CompactSpace K]

/-- Approximate by a polynomial exactly of the form F(0)+z^m P(z),
keeping the full high jet without subtracting numerically estimated
Taylor coefficients. -/
theorem actual_exact_jet_polynomial_approximation
    (hK:IsClosed K)(hConn:IsPreconnected Kᶜ)
    {φ F:ℂ→ℂ}{U:Set ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))
    (hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hU0:(0:ℂ)∈U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hRoom:K⊆φ ''ball 0 r)
    {m:ℕ}(hm:0<m)(hO:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^m))
    {ε:ℝ}(hε:0<ε):∃P:ℂ[X],∀z∈K,‖F 0+z^m*P.eval z-F z‖≤ε/2:=by
  obtain ⟨G,hG,hExact⟩:=actual_high_jet_holomorphic_division hU hU0 hF hm hO
  let M:ℝ:=‖coord (K:=K)‖+1
  have hM:0<M:=by dsimp[M];positivity
  let δ:=ε/(2*M^m)
  have hδ:0<δ:=div_pos hε (mul_pos (by norm_num) (pow_pos hM _))
  obtain ⟨P,hP⟩:=actual_holomorphic_disk_polynomial_approximation hK hConn hφ hφi hU hG hφU hr hr1 hRoom hδ
  refine ⟨P,?_⟩
  intro z hz
  have hzU:z∈U:=by
    obtain ⟨w,hw,rfl⟩:=hRoom hz
    exact hφU (ball_subset_ball hr1.le hw)
  have hzM:‖z‖≤M:=by
    have h:‖z‖≤‖coord (K:=K)‖:=(coord (K:=K)).norm_coe_le_norm ⟨z,hz⟩
    dsimp[M];linarith
  have hT:‖z‖^m≤M^m:=pow_le_pow_left₀ (norm_nonneg _) hzM _
  have hE: F 0+z^m*P.eval z-F z=z^m*(P.eval z-G z):=by rw[hExact z hzU];ring
  rw[hE,norm_mul,norm_pow]
  calc
    _≤M^m*δ:=mul_le_mul hT (hP z hz).le (norm_nonneg _) (pow_nonneg hM.le _)
    _=ε/2:=by dsimp[δ];field_simp [hM.ne']
end Compact

/-- The corrected polynomial defines a genuine entire normalized
Tan direction on any bounded physical slice. -/
theorem actual_polynomial_direction {d:ℕ}{X:Set ℂ}(hX:Bornology.IsBounded X)
    (a:ℂ)(P:ℂ[X]):∃q:Tan d X,∀z:closure X,q.1 z=a+(z:ℂ)^(d+1)*P.eval (z:ℂ):=by
  let F:ℂ→ℂ:=fun z=>a+z^(d+1)*P.eval z
  have hFA:Differentiable ℂ F:= (differentiable_const a).add ((differentiable_id.pow (d+1)).mul P.differentiable)
  have hO:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^(d+1)):=by
    have hP:(fun z:ℂ=>P.eval z)=O[𝓝 (0:ℂ)](fun _=> (1:ℂ)):=P.continuous.continuousAt.isBigO
    have h: (fun z:ℂ=>z^(d+1)*P.eval z)=O[𝓝 (0:ℂ)](fun z:ℂ=>z^(d+1)*(1:ℂ)):=
      (isBigO_refl _ _).mul hP
    simpa[F,zero_pow (Nat.succ_ne_zero d)] using h
  exact exists_tan hX hFA.diffContOnCl hO

/-- Any extended high-jet witness on a compact full physical source
can be approximated in the ACTUAL Tan norm by restrictions of
entire polynomial directions from an arbitrary bounded larger
common source. -/
theorem actual_extended_tan_approximation {d:ℕ}{V X U:Set ℂ}
    (hVX:V⊆X)(hX:Bornology.IsBounded X)(hVc:IsCompact (closure V))
    (hFull:IsPreconnected (closure V)ᶜ)
    {φ F:ℂ→ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))(hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hU0:(0:ℂ)∈U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hRoom:closure V⊆φ ''ball 0 r)
    (hO:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^(d+1)))
    (q:Tan d V)(hq:∀z:closure V,q.1 z=F z)
    {ε:ℝ}(hε:0<ε):∃v:Tan d X,‖tanRestrict hVX v-q‖<ε:=by
  letI:CompactSpace (closure V):=isCompact_iff_compactSpace.1 hVc
  obtain ⟨P,hP⟩:=actual_exact_jet_polynomial_approximation (K:=closure V)
    isClosed_closure hFull hφ hφi hU hU0 hF hφU hr hr1 hRoom (Nat.zero_lt_succ d) hO hε
  obtain ⟨v,hv⟩:=actual_polynomial_direction (d:=d) hX (F 0) P
  refine ⟨v,?_⟩
  have hNorm:‖tanRestrict hVX v-q‖≤ε/2:=by
    change ‖(tanRestrict hVX v-q).1‖≤ε/2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
    intro z
    change ‖(tanRestrict hVX v).1 z-q.1 z‖≤ε/2
    rw[tanRestrict_apply,hv,hq]
    exact hP z z.2
  exact hNorm.trans_lt (half_lt_self hε)

/-- Genuine nonzero differential after restriction to any COMMON
physical Banach slice, from one nonzero extended direction. This
conclusion does not rely on nonexistent density of arbitrary
bounded-continuous restriction maps. -/
theorem actual_nonzero_scalar_restriction_from_extended_witness {d:ℕ}{V X U:Set ℂ}
    (hVX:V⊆X)(hX:Bornology.IsBounded X)(hVc:IsCompact (closure V))
    (hFull:IsPreconnected (closure V)ᶜ)
    {φ F:ℂ→ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))(hφi:InjOn φ (ball 0 1))
    (hU:IsOpen U)(hU0:(0:ℂ)∈U)(hF:DifferentiableOn ℂ F U)(hφU:MapsTo φ (ball 0 1) U)
    {r:ℝ}(hr:0<r)(hr1:r<1)(hRoom:closure V⊆φ ''ball 0 r)
    (hO:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^(d+1)))
    (q:Tan d V)(hq:∀z:closure V,q.1 z=F z)
    (L:Tan d V→L[ℂ]ℂ)(hL:L q≠0):L.comp (tanRestrict hVX)≠0:=by
  obtain ⟨ε,hε,hBall⟩:=Metric.eventually_nhds_iff_ball.1 (L.continuous.continuousAt.eventually_ne hL)
  obtain ⟨v,hv⟩:=actual_extended_tan_approximation hVX hX hVc hFull hφ hφi hU hU0 hF hφU hr hr1 hRoom hO q hq hε
  have hN:L (tanRestrict hVX v)≠0:=hBall _ (by simpa[mem_ball,dist_eq_norm] using hv)
  intro he
  apply hN
  have hh:=congrArg (fun L:Tan d X→L[ℂ]ℂ=>L v) he
  exact hh

end GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
