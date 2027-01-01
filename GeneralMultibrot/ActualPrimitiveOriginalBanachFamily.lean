/- The actual normalized polynomial return defines a holomorphic map into
the genuine Tan d X Banach space (not just pointwise holomorphic functions).
Use a single universal bivariate return jet over ℂ[c], whose finite
higher-order coefficients give a finite sum of fixed Tan monomials. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.ActualPrimitiveReturnScale
public import GeneralMultibrot.ActualPrimitiveWeakFixedTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Asymptotics
open GeneralMultibrot GeneralMultibrot.RigidityQuantitative
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open scoped BigOperators Polynomial
namespace GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
set_option maxHeartbeats 4000000

theorem actual_tan_monomial (d:ℕ){X:Set ℂ}(hX:Bornology.IsBounded X){k:ℕ}(hk:d+1≤k):
    ∃v:Tan d X,∀z:closure X,v.1 z=(z:ℂ)^k:=by
  apply exists_tan hX ((differentiable_pow k).diffContOnCl)
  have h0:k≠0:=by omega
  simp only [zero_pow h0,sub_zero]
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards[(Metric.ball_mem_nhds (0:ℂ) (by norm_num:0<(1:ℝ)))] with z hz
  have hz1:‖z‖≤1:=le_of_lt (by simpa[mem_ball,dist_zero_right] using hz)
  simp only [norm_pow,one_mul]
  rw[show k=d+1+(k-(d+1)) by omega,pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz1)

theorem actual_universal_return_jet_eval {d n:ℕ}(c w:ℂ):
    (returnPolynomial d (X:ℂ[X]) n).eval₂ (evalRingHom c) w=
      (criticalIter d c)^[n] w:=by
  induction n with
  | zero=>simp[returnPolynomial]
  | succ n ih=>
    rw[returnPolynomial,eval₂_add,eval₂_pow,eval₂_C,ih,Function.iterate_succ_apply']
    simp[criticalIter]

theorem actual_universal_critical_jet_eval (d n:ℕ)(c:ℂ):
    (criticalValue d (X:ℂ[X]) n).eval c=criticalValue d c n:=by
  induction n with
  | zero=>simp[criticalValue]
  | succ n ih=>simp[criticalValue,ih]

theorem actual_universal_first_jet_eval (d n:ℕ)(c:ℂ):
    (firstJetCoeff d (X:ℂ[X]) n).eval c=firstJetCoeff d c n:=by
  induction n with
  | zero=>simp[firstJetCoeff]
  | succ n ih=>simp[firstJetCoeff,ih,actual_universal_critical_jet_eval]

/-- The normalized return is a finite Tan-valued analytic parameter family
through every point where its actual polynomial normalization is nonzero. -/
theorem actual_original_normalized_Banach_family {d n:ℕ}(hd:2≤d)(σ:ℂ)
    (hσ:σ^(d-1)=(d:ℂ)^n){U V:Set ℂ}(hV:Bornology.IsBounded V)
    (hScale:∀c∈U,(scalePolynomial d n σ).eval c≠0):
    ∃q:ℂ→Tan d V,AnalyticOnNhd ℂ q U∧
      ∀c∈U,EqOn (fn (q c)) (normalizedReturn d (n+1)
        (fun c=>(scalePolynomial d n σ).eval c) c) (closure V):=by
  classical
  let A:ℂ→ℂ:=fun c=>(scalePolynomial d n σ).eval c
  obtain ⟨Q,hQ⟩:=returnPolynomial_jet d (by omega:1≤d) (X:ℂ[X]) n
  obtain ⟨v₀,hv₀⟩:=exists_tan (d:=d) hV (F:=fun _:ℂ=>1)
    diffContOnCl_const (by simp only [sub_self]; exact isBigO_zero _ _)
  have hm(k:ℕ):∃v:Tan d V,∀z:closure V,v.1 z=(z:ℂ)^(d+1+k):=
    actual_tan_monomial d hV (by omega)
  choose m hm using hm
  let coeff(c:ℂ)(k:ℕ):ℂ:=((Q.coeff k).eval c)*((A c)⁻¹)^(d+k)
  let q:ℂ→Tan d V:=fun c=>(A c*(criticalValue d (X:ℂ[X]) (n+1)).eval c) •v₀+
    ∑ k∈Finset.range (Q.natDegree+1),coeff c k • m k
  have hA(c:ℂ):AnalyticAt ℂ A c:=(scalePolynomial d n σ).differentiable.analyticAt c
  have hq:AnalyticOnNhd ℂ q U:=by
    intro c hc
    have hAi:AnalyticAt ℂ (fun c=>(A c)⁻¹) c:=(hA c).inv (hScale c hc)
    apply AnalyticAt.add
    · exact ((hA c).mul ((criticalValue d (X:ℂ[X]) (n+1)).differentiable.analyticAt c)).smul analyticAt_const
    · apply Finset.analyticAt_fun_sum
      intro k hk
      exact (((Q.coeff k).differentiable.analyticAt c).mul (hAi.pow _)).smul analyticAt_const
  refine ⟨q,hq,?_⟩
  intro c hc z hz
  have hAc:A c≠0:=hScale c hc
  have hQeval:=congrArg (fun P:(ℂ[X])[X]=>P.eval₂ (evalRingHom c) (z/A c)) hQ
  rw[actual_universal_return_jet_eval] at hQeval
  simp only [eval₂_add,eval₂_C,eval₂_mul,eval₂_pow,eval₂_X,coe_evalRingHom] at hQeval
  have hj:(firstJetCoeff d (X:ℂ[X]) n).eval c=(A c)^(d-1):=by
    unfold A
    rw[actual_universal_first_jet_eval,actual_scale_power d n hd σ c hσ,
      coeff_returnPolynomial d (by omega:1≤d)]
  have hsum:Q.eval₂ (evalRingHom c) (z/A c)=
      ∑ k∈Finset.range (Q.natDegree+1),(Q.coeff k).eval c*(z/A c)^k:=by
    rw[eval₂_eq_sum_range]
    rfl
  rw[fn_of _ hz]
  change (q c).1 ⟨z,hz⟩+z^d= A c*((criticalIter d c)^[n+1]) (z/A c)
  have hdA:(A c)^d=(A c)^(d-1)*A c:=by rw[←pow_succ];congr 1;omega
  have hNorm:A c*((A c)^(d-1)*(z/A c)^d)=z^d:=by
    rw[div_pow,hdA];field_simp
  calc
    (q c).1 ⟨z,hz⟩+z^d=
        A c*(criticalValue d (X:ℂ[X]) (n+1)).eval c+
          (∑ k∈Finset.range (Q.natDegree+1),coeff c k*z^(d+1+k))+z^d:=by
          simp [q,hv₀,hm]
    _=A c*((criticalIter d c)^[n+1]) (z/A c):=by
      rw[hQeval,hj,hsum]
      rw[mul_add,mul_add,hNorm,Finset.mul_sum,Finset.mul_sum]
      have hTerm(k:ℕ):coeff c k*z^(d+1+k)=
          A c*((z/A c)^(d+1)*((Q.coeff k).eval c*(z/A c)^k)):=by
        dsimp[coeff]
        simp only [pow_add,pow_one,div_pow,inv_pow]
        field_simp [hAc]
        <;> ring
      simp_rw[←hTerm]
      ring
end GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
