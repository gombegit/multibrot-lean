/- Exact stabilization of the zero-twist round pullback to a
prescribed genuine exterior commuting map. Every finite-depth
point has an entire radial path of admissible roots; the root
cannot switch because the ratio is continuous and has finite
root-of-unity image. No boundary extension of the candidate is
assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveExteriorTowerStabilization
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_exterior_tower_exact_depth
    {d:ℕ}(hd:2≤d){G:ℕ→ℂ≃ₜℂ}{A:ℂ→ℂ}
    (hA:ContinuousOn A {z:ℂ|1<‖z‖})(hAN:∀z,1<‖z‖→A z≠0)
    {ell t:ℝ}(hell:1<ell)(hlt:ell<t)
    (hOut:∀n z,ell<‖z‖→G n z=A z)
    (hPow:∀n z,‖z‖≤t→(G (n+1) z)^d=G n (z^d))
    (hAPow:∀z,1<‖z‖→‖z‖≤t→A (z^d)=(A z)^d):
    ∀k n z,k≤n→1<‖z‖→ell<‖z‖^(d^k)→G n z=A z:=by
  intro k
  induction k with
  | zero=>
    intro n z _ hz hw
    simpa using hOut n z (by simpa using hw)
  | succ k ih=>
    intro n z hn hz hw
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    have hm:k≤m:=by omega
    let v:ℝ→ℂ:=fun s=>(s:ℂ)*z
    let Q:ℝ→ℂ:=fun s=>G (m+1) (v s)/A (v s)
    have hvNorm(s:ℝ)(hs:s∈Ici 1):‖v s‖=s*‖z‖:=by
      dsimp[v];rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hs)]
    have hvOut(s:ℝ)(hs:s∈Ici 1):1<‖v s‖:=by
      rw[hvNorm s hs];exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg z) hs)
    have hvDepth(s:ℝ)(hs:s∈Ici 1):ell<‖v s‖^(d^(k+1)):=by
      apply hw.trans_le
      rw[hvNorm s hs]
      exact pow_le_pow_left₀ (norm_nonneg z) (le_mul_of_one_le_left (norm_nonneg z) hs) _
    have hvc:Continuous v:=by unfold v;fun_prop
    have hQc:ContinuousOn Q (Ici 1):=
      (((G (m+1)).continuous.comp hvc).continuousOn.div
        (hA.comp hvc.continuousOn fun s hs=>hvOut s hs) (fun s hs=>hAN _ (hvOut s hs)))
    have hRoot(s:ℝ)(hs:s∈Ici 1):Q s^d=1:=by
      by_cases he:ell<‖v s‖
      · unfold Q; rw[hOut _ _ he,div_self (hAN _ (hvOut s hs)),one_pow]
      · have hvt:‖v s‖≤t:=(le_of_not_gt he).trans hlt.le
        have hvd:1<‖(v s)^d‖:=by
          rw[norm_pow]
          exact one_lt_pow₀ (hvOut s hs) (by omega)
        have heDepth:ell<‖(v s)^d‖^(d^k):=by
          rw[norm_pow,←pow_mul,mul_comm d _,←pow_succ]
          exact hvDepth s hs
        unfold Q; rw[div_pow,hPow _ _ hvt,ih m _ hm hvd heDepth,
          hAPow _ (hvOut s hs) hvt,div_self (pow_ne_zero _ (hAN _ (hvOut s hs)))]
    let P:Polynomial ℂ:=Polynomial.X^d-Polynomial.C 1
    have hP:P≠0:=Polynomial.X_pow_sub_C_ne_zero (by omega:d>0) (1:ℂ)
    have hFin:(Q '' Ici (1:ℝ)).Finite:=by
      apply (Polynomial.finite_setOfPred_isRoot hP).subset
      rintro _ ⟨s,hs,rfl⟩
      change Polynomial.IsRoot P (Q s)
      simp[P,Polynomial.IsRoot.def,hRoot s hs]
    have hConn:IsPreconnected (Q '' Ici (1:ℝ)):=
      (convex_Ici 1).isPreconnected.image Q hQc
    let s₀:ℝ:=(ell+1)/‖z‖+1
    have hzpos:0<‖z‖:=zero_lt_one.trans hz
    have hs₀:1≤s₀:=by dsimp[s₀]; linarith[div_nonneg (by linarith:0≤ell+1) hzpos.le]
    have hsBig:ell<‖v s₀‖:=by
      rw[hvNorm s₀ hs₀]
      dsimp[s₀]
      have he:((ell+1)/‖z‖+1)*‖z‖=ell+1+‖z‖:=by field_simp
      rw[he]
      linarith
    have hQ0:Q s₀=1:=by unfold Q; rw[hOut _ _ hsBig,div_self (hAN _ (hvOut s₀ hs₀))]
    have hQ1:Q 1=1:=by
      by_contra he
      have hNon:(Q '' Ici (1:ℝ)).Nontrivial:=
        ⟨Q 1,mem_image_of_mem Q (mem_Ici.2 le_rfl),Q s₀,
          mem_image_of_mem Q hs₀,fun he' =>he (he'.trans hQ0)⟩
      exact ((hConn.infinite_of_nontrivial hNon).not_finite) hFin
    have he: G (m+1) z/A z=1:=by simpa[Q,v] using hQ1
    exact (div_eq_iff (hAN z hz)).1 he |>.trans (one_mul _)

end GeneralMultibrot.ActualPrimitiveExteriorTowerStabilization
