/- Literal polynomial numerator/denominator of iterated finite
Blaschke products fixing zero, with no spurious common roots. -/
module
public import GeneralMultibrot.UnboundedRationalFixedPointIndex
public import GeneralMultibrot.ActualBasinBlaschke
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2500000

structure Product (m:ℕ) where
  a:Fin m→ℂ
  eta:ℂ
  norm_eta:‖eta‖=1
  norm_a:∀ j,‖a j‖<1
  nonzero_a:∀ j,a j≠0

def Product.μ {m:ℕ} (P:Product m):ℂ:=P.eta*∏ j,-P.a j
def Product.B {m:ℕ} (P:Product m) (z:ℂ):ℂ:=
  P.eta*z*∏ j,(z-P.a j)/(1-(starRingEnd ℂ) (P.a j)*z)

def Product.step {m:ℕ} (P:Product m) (N D:Polynomial ℂ):Polynomial ℂ × Polynomial ℂ :=
  (C P.eta*N*∏ j,(N-C (P.a j)*D), D*∏ j,(D-C ((starRingEnd ℂ) (P.a j))*N))

def Product.pair {m:ℕ} (P:Product m):ℕ→Polynomial ℂ × Polynomial ℂ
  | 0=>(X,1)
  | q+1=>P.step (P.pair q).1 (P.pair q).2
def Product.N {m:ℕ} (P:Product m) (q:ℕ):Polynomial ℂ:=(P.pair q).1
def Product.D {m:ℕ} (P:Product m) (q:ℕ):Polynomial ℂ:=(P.pair q).2

lemma Product.eta_ne {m:ℕ} (P:Product m):P.eta≠0:=norm_ne_zero_iff.1 (by rw [P.norm_eta];exact one_ne_zero)

theorem Product.no_common_eval_step {m:ℕ} (P:Product m) {N D:Polynomial ℂ}
    {z:ℂ} (h:¬(N.eval z=0∧D.eval z=0)) :
    ¬((P.step N D).1.eval z=0∧(P.step N D).2.eval z=0) := by
  intro ⟨hN,hD⟩
  simp only [Product.step,eval_mul,eval_C,eval_prod,eval_sub] at hN hD
  by_cases hn:N.eval z=0
  · have hd:D.eval z≠0:=fun hd=>h ⟨hn,hd⟩
    simp [hn,hd,Finset.prod_const] at hD
  by_cases hd:D.eval z=0
  · simp [hd,hn,P.eta_ne,Finset.prod_const] at hN
  have hN':∏ j,(N.eval z-P.a j*D.eval z)=0:= (mul_eq_zero.1 hN).resolve_left (mul_ne_zero P.eta_ne hn)
  have hD':∏ j,(D.eval z-(starRingEnd ℂ) (P.a j)*N.eval z)=0:=(mul_eq_zero.1 hD).resolve_left hd
  obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.1 hN'
  obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.1 hD'
  have hi':N.eval z=P.a i*D.eval z:=sub_eq_zero.1 hi
  have hj':D.eval z=(starRingEnd ℂ) (P.a j)*N.eval z:=sub_eq_zero.1 hj
  rw [hi',←mul_assoc] at hj'
  have he:(starRingEnd ℂ) (P.a j)*P.a i=1:=mul_right_cancel₀ hd (by simpa only [one_mul] using hj'.symm)
  have e:=congrArg norm he
  rw [norm_mul,Complex.norm_conj,norm_one] at e
  have hh:‖P.a j‖*‖P.a i‖<1:=by
    calc _≤1*‖P.a i‖:=mul_le_mul_of_nonneg_right (P.norm_a j).le (norm_nonneg _)
         _<1:=by simpa using P.norm_a i
  exact hh.ne e

theorem Product.no_common_eval {m:ℕ} (P:Product m) (q:ℕ) (z:ℂ):
    ¬( (P.N q).eval z=0 ∧ (P.D q).eval z=0) := by
  induction q with
  | zero=>simp [Product.N,Product.D,Product.pair]
  | succ q ih=>exact P.no_common_eval_step ih

/-- Exact degree and leading coefficients after a literal product step. -/
theorem Product.step_degree {m:ℕ} (P:Product m) {N D:Polynomial ℂ}
    (hN:N≠0) (hD:D≠0) (hL:D.natDegree<N.natDegree):
    let Q:=P.step N D
    Q.1.natDegree=(m+1)*N.natDegree ∧
    Q.2.natDegree=D.natDegree+m*N.natDegree ∧
    Q.1.leadingCoeff=P.eta*N.leadingCoeff^(m+1) ∧
    Q.2.leadingCoeff=D.leadingCoeff*N.leadingCoeff^m*∏ j,-(starRingEnd ℂ) (P.a j) := by
  let M:=fun j:Fin m=>N-C (P.a j)*D
  let L:=fun j:Fin m=>D-C ((starRingEnd ℂ) (P.a j))*N
  have hm (j:Fin m):(M j).natDegree=N.natDegree := by
    apply natDegree_sub_eq_left_of_natDegree_lt
    exact (natDegree_C_mul_le _ _).trans_lt hL
  have hl (j:Fin m):(L j).natDegree=N.natDegree:=by
    dsimp [L]
    have ha:(starRingEnd ℂ) (P.a j)≠0:=(fun h=>P.nonzero_a j (by simpa using congrArg (starRingEnd ℂ) h))
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rwa [natDegree_C_mul ha]),natDegree_C_mul ha]
  have hpos:0<N.natDegree:=(Nat.zero_le _).trans_lt hL
  have hm0 (j:Fin m):M j≠0:=fun h=>by have he:=hm j;rw [h,natDegree_zero] at he;omega
  have hl0 (j:Fin m):L j≠0:=fun h=>by have he:=hl j;rw [h,natDegree_zero] at he;omega
  have hMlead (j:Fin m):(M j).leadingCoeff=N.leadingCoeff:=by
    apply leadingCoeff_sub_of_degree_lt
    rw [degree_eq_natDegree hN]
    exact (degree_le_natDegree (p:=C (P.a j)*D)).trans_lt (by exact_mod_cast ((natDegree_C_mul_le (P.a j) D).trans_lt hL))
  have hLlead (j:Fin m):(L j).leadingCoeff=-(starRingEnd ℂ) (P.a j)*N.leadingCoeff:=by
    dsimp [L]
    have ha:(starRingEnd ℂ) (P.a j)≠0:=(fun h=>P.nonzero_a j (by simpa using congrArg (starRingEnd ℂ) h))
    have he:D.degree<(C ((starRingEnd ℂ) (P.a j))*N).degree:=by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.2 ha) hN),natDegree_C_mul ha]
      exact (degree_le_natDegree (p:=D)).trans_lt (by exact_mod_cast hL)
    rw [leadingCoeff_sub_of_degree_lt' he,leadingCoeff_mul,leadingCoeff_C,neg_mul]
  have hMp0: (∏ j,M j)≠0:=Finset.prod_ne_zero_iff.2 fun j _=>hm0 j
  have hLp0: (∏ j,L j)≠0:=Finset.prod_ne_zero_iff.2 fun j _=>hl0 j
  have hMp:(∏ j,M j).natDegree=m*N.natDegree:=by
    rw [natDegree_prod Finset.univ M (fun j _=>hm0 j)]
    simp [hm]
  have hLp:(∏ j,L j).natDegree=m*N.natDegree:=by
    rw [natDegree_prod Finset.univ L (fun j _=>hl0 j)]
    simp [hl]
  change (C P.eta*N*∏ j,M j).natDegree=_ ∧ (D*∏ j,L j).natDegree=_ ∧
    (C P.eta*N*∏ j,M j).leadingCoeff=_ ∧ (D*∏ j,L j).leadingCoeff=_
  refine ⟨?_,?_,?_,?_⟩
  · rw [natDegree_mul (mul_ne_zero (by simp [P.eta_ne]) hN) hMp0,natDegree_C_mul P.eta_ne,hMp,Nat.add_mul,one_mul]
    omega
  · rw [natDegree_mul hD hLp0,hLp]
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_prod]
    simp_rw [hMlead]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ]
    ring
  · rw [leadingCoeff_mul,leadingCoeff_prod]
    simp_rw [hLlead]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
