/- Exact iterate degree, infinity-leading coefficient, and literal
non-pole orbit of a finite Blaschke product. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2500000

lemma Product.μ_ne {m:ℕ} (P:Product m):P.μ≠0:=mul_ne_zero P.eta_ne (Finset.prod_ne_zero_iff.2 fun j _=>neg_ne_zero.2 (P.nonzero_a j))
lemma Product.conj_mu_eta {m:ℕ} (P:Product m):
    (starRingEnd ℂ) P.μ*P.eta=∏ j,-(starRingEnd ℂ) (P.a j) := by
  unfold Product.μ
  rw [map_mul,map_prod]
  simp_rw [map_neg]
  have he:(starRingEnd ℂ) P.eta*P.eta=1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,P.norm_eta]
    norm_num
  calc _=((starRingEnd ℂ) P.eta*P.eta)*∏ j,-(starRingEnd ℂ) (P.a j):=by ring
       _=_:=by rw [he,one_mul]

/-- Every physical return iterate has numerator degree (m+1)^q
and denominator exactly one smaller, with no cancellation. -/
theorem Product.iterate_degree {m:ℕ} (P:Product m) (q:ℕ):
    (P.N q).natDegree=(m+1)^q ∧ (P.D q).natDegree+1=(m+1)^q ∧ P.N q≠0 ∧ P.D q≠0:=by
  induction q with
  | zero=>simp [Product.N,Product.D,Product.pair]
  | succ q ih=>
    obtain ⟨hNd,hDd,hN,hD⟩:=ih
    have hL:(P.D q).natDegree<(P.N q).natDegree:=by omega
    obtain ⟨hdN,hdD,hNL,hDL⟩:=P.step_degree hN hD hL
    have heN:P.N (q+1)=(P.step (P.N q) (P.D q)).1:=rfl
    have heD:P.D (q+1)=(P.step (P.N q) (P.D q)).2:=rfl
    refine ⟨?_,?_,?_,?_⟩
    · rw [heN,hdN,hNd,pow_succ];ring
    · rw [heD,hdD,hNd,pow_succ,Nat.mul_add,mul_one,mul_comm m ((m+1)^q)]
      omega
    · rw [heN,←leadingCoeff_ne_zero,hNL]
      exact mul_ne_zero P.eta_ne (pow_ne_zero _ (leadingCoeff_ne_zero.2 hN))
    · rw [heD,←leadingCoeff_ne_zero,hDL]
      exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hD) (pow_ne_zero _ (leadingCoeff_ne_zero.2 hN)))
        (Finset.prod_ne_zero_iff.2 fun j _=>neg_ne_zero.2 (by intro h;exact P.nonzero_a j (by simpa using congrArg (starRingEnd ℂ) h)))

/-- Leading coefficient at infinity carries precisely the conjugate
multiplier of the fixed origin at each iterate. -/
theorem Product.iterate_lead {m:ℕ} (P:Product m) (q:ℕ):
    (P.D q).leadingCoeff=((starRingEnd ℂ) P.μ)^q*(P.N q).leadingCoeff:=by
  induction q with
  | zero=>simp [Product.N,Product.D,Product.pair]
  | succ q ih=>
    obtain ⟨hNd,hDd,hN,hD⟩:=P.iterate_degree q
    have hL:(P.D q).natDegree<(P.N q).natDegree:=by omega
    obtain ⟨_,_,hNL,hDL⟩:=P.step_degree hN hD hL
    change (P.step (P.N q) (P.D q)).2.leadingCoeff=
      ((starRingEnd ℂ) P.μ)^(q+1)*(P.step (P.N q) (P.D q)).1.leadingCoeff
    rw [hDL,hNL,ih,←P.conj_mu_eta,pow_succ,pow_succ]
    ring

theorem Product.D_succ_eval {m:ℕ} (P:Product m) (q:ℕ) (z:ℂ):
    (P.D (q+1)).eval z=(P.D q).eval z*∏ j,((P.D q).eval z-(starRingEnd ℂ) (P.a j)*(P.N q).eval z):=by
  change (P.step (P.N q) (P.D q)).2.eval z=_
  simp only [Product.step,eval_mul,eval_prod,eval_sub,eval_C]
theorem Product.N_succ_eval {m:ℕ} (P:Product m) (q:ℕ) (z:ℂ):
    (P.N (q+1)).eval z=P.eta*(P.N q).eval z*∏ j,((P.N q).eval z-P.a j*(P.D q).eval z):=by
  change (P.step (P.N q) (P.D q)).1.eval z=_
  simp only [Product.step,eval_mul,eval_prod,eval_sub,eval_C]

theorem Product.eval_iterate {m:ℕ} (P:Product m) (q:ℕ) (z:ℂ)
    (h:(P.D q).eval z≠0):
    P.B^[q] z=(P.N q).eval z/(P.D q).eval z := by
  induction q with
  | zero=>simp [Product.N,Product.D,Product.pair]
  | succ q ih=>
    have hD:(P.D q).eval z≠0:=by intro he;apply h;rw [P.D_succ_eval,he,zero_mul]
    have hDprod: (∏ j,((P.D q).eval z-(starRingEnd ℂ) (P.a j)*(P.N q).eval z))≠0:=by
      intro he;apply h;rw [P.D_succ_eval,he,mul_zero]
    have hDfac (j:Fin m):(P.D q).eval z-(starRingEnd ℂ) (P.a j)*(P.N q).eval z≠0:=
      Finset.prod_ne_zero_iff.1 hDprod j (Finset.mem_univ _)
    rw [iterate_succ_apply',ih hD,P.N_succ_eval,P.D_succ_eval]
    unfold Product.B
    have he (j:Fin m): ((P.N q).eval z/(P.D q).eval z-P.a j)/
      (1-(starRingEnd ℂ) (P.a j)*((P.N q).eval z/(P.D q).eval z))=
      ((P.N q).eval z-P.a j*(P.D q).eval z)/
        ((P.D q).eval z-(starRingEnd ℂ) (P.a j)*(P.N q).eval z):=by
      have hv:1-(starRingEnd ℂ) (P.a j)*((P.N q).eval z/(P.D q).eval z)≠0:=by
        intro he;apply hDfac j;field_simp [hD] at he;linear_combination he
      field_simp [hD,hDfac j,hv]
    simp_rw [he]
    rw [Finset.prod_div_distrib]
    field_simp [hD,hDprod]

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
