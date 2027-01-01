/- Genuine small angular multiplier defect forces the entire finite
circle orbit close to the actual origin rotation, not just a point. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeIndex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.ActualBasinBlaschke (m)
set_option maxHeartbeats 2800000

private lemma prod_difference_bound {ι:Type*} (s:Finset ι) (a b:ι→ℂ)
    (ha:∀ j∈s,‖a j‖≤1) (hb:∀ j∈s,‖b j‖≤1):
    ‖(∏ j∈s,a j)-(∏ j∈s,b j)‖≤∑ j∈s,‖a j-b j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert j s hj ih=>
    have hh:=ih (fun k hk=>ha k (Finset.mem_insert_of_mem hk)) (fun k hk=>hb k (Finset.mem_insert_of_mem hk))
    have hPa:‖∏ k∈s,a k‖≤1:=by
      rw [norm_prod]
      calc _≤∏ k∈s,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun k hk=>ha k (Finset.mem_insert_of_mem hk))
           _=1:=by simp
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    rw [show a j*(∏ k∈s,a k)-b j*(∏ k∈s,b k)=
       (a j-b j)*(∏ k∈s,a k)+b j*((∏ k∈s,a k)-(∏ k∈s,b k)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h1:‖a j-b j‖*‖∏ k∈s,a k‖≤‖a j-b j‖:=by
      simpa using mul_le_mul_of_nonneg_left hPa (norm_nonneg (a j-b j))
    have h2a:‖b j‖*‖(∏ k∈s,a k)-(∏ k∈s,b k)‖≤‖(∏ k∈s,a k)-(∏ k∈s,b k)‖:=by
      simpa using mul_le_mul_of_nonneg_right (hb j (Finset.mem_insert_self _ _)) (norm_nonneg ((∏ k∈s,a k)-(∏ k∈s,b k)))
    have h2:=h2a.trans hh
    linarith

theorem moebius_error {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖=1):
    ‖m a z+a‖=(1-‖a‖^2)/‖z-a‖ := by
  have hD:=moebius_den_ne ha hz.le
  have he:m a z+a=z*(1-(starRingEnd ℂ) a*a)/(1-(starRingEnd ℂ) a*z):=by
    unfold m
    apply (eq_div_iff hD).2
    rw [add_mul,div_mul_cancel₀ _ hD]
    ring
  have hSq:(starRingEnd ℂ) a*a=(‖a‖^2:ℝ):=by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hNorm:‖z-a‖=‖1-(starRingEnd ℂ) a*z‖:=by
    have h:=moebius_norm_difference a z
    rw [hz] at h
    nlinarith [norm_nonneg (z-a),norm_nonneg (1-(starRingEnd ℂ) a*z)]
  rw [he,hSq,norm_div,norm_mul,hz,one_mul,←hNorm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith [norm_nonneg a])]

/-- Difference from the true multiplier rotation is controlled directly
by the sum of Poisson factor deficits. -/
theorem Product.rotation_error {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1):
    ‖P.B z-P.μ*z‖≤∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖ := by
  have h:=prod_difference_bound Finset.univ (fun j=>m (P.a j) z) (fun j=> -P.a j)
    (fun j _=>(moebius_circle_norm (P.norm_a j) hz).le)
    (fun j _=>by rw [norm_neg];exact (P.norm_a j).le)
  have he:P.B z-P.μ*z=P.eta*z*((∏ j,m (P.a j) z)-∏ j,-P.a j):=by
    unfold Product.B Product.μ m
    ring
  rw [he,norm_mul,norm_mul,P.norm_eta,hz,one_mul,one_mul]
  simp_rw [sub_neg_eq_add,moebius_error (P.norm_a _) hz] at h
  exact h

lemma Product.poisson_nonneg {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1) (j:Fin k):
    0≤(1-‖P.a j‖^2)/‖z-P.a j‖^2:=div_nonneg (by nlinarith [P.norm_a j,norm_nonneg (P.a j)]) (sq_nonneg _)

/-- A small actual density excess gives an angular rotation error
uniformly, without a parent-period dependent coefficient. -/
theorem Product.rotation_error_small {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1) {ε:ℝ}
    (hε:0≤ε) (hD:P.density z≤1+ε):
    ‖P.B z-P.μ*z‖≤(k:ℝ)*Real.sqrt ε:=by
  have hSum:∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖^2≤ε:=by unfold Product.density at hD;linarith
  have hTerm (j:Fin k):(1-‖P.a j‖^2)/‖z-P.a j‖≤Real.sqrt ε:=by
    have hN:z-P.a j≠0:=by intro h;have he:=congrArg norm (sub_eq_zero.1 h);rw [hz] at he;exact (P.norm_a j).ne he.symm
    have hDen:0<‖z-P.a j‖:=norm_pos_iff.2 hN
    have hV:0≤1-‖P.a j‖^2:=by nlinarith [P.norm_a j,norm_nonneg (P.a j)]
    have hLe:1-‖P.a j‖^2≤1:=by nlinarith
    have hTermLe: (1-‖P.a j‖^2)/‖z-P.a j‖^2≤ε:=
      (Finset.single_le_sum (fun i _=>P.poisson_nonneg hz i) (Finset.mem_univ j)).trans hSum
    have hSq:((1-‖P.a j‖^2)/‖z-P.a j‖)^2≤ε:=by
      rw [div_pow]
      apply le_trans _ hTermLe
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hLe hV]
    nlinarith [Real.sq_sqrt hε,Real.sqrt_nonneg ε,div_nonneg hV hDen.le]
  calc _≤∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖:=P.rotation_error hz
       _≤∑ _j:Fin k,Real.sqrt ε:=Finset.sum_le_sum fun j _=>hTerm j
       _=_:=by simp [Finset.sum_const,nsmul_eq_mul]

/-- Every phase's density is bounded by the actual product of return
densities, because all circle factors exceed one. -/
theorem Product.phase_density_le {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖=1)
    {q i:ℕ} (hi:i<q):P.density (P.B^[i] z)≤P.densityIter z q := by
  induction q with
  | zero=>omega
  | succ q ih=>
    have hD:=P.density_gt hk (P.iterate_circle_norm hz q)
    have hG:=P.iterate_density_ge hk hz q
    rw [Product.densityIter]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · subst i;exact le_mul_of_one_le_right (zero_lt_one.trans hD).le hG
    · exact (ih he).trans (le_mul_of_one_le_left (zero_le_one.trans hG) hD.le)

/-- Uniform actual orbit error at every step along a slow return. -/
theorem Product.slow_orbit_rotation {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖=1)
    {q:ℕ} {ε:ℝ} (hε:0≤ε) (hD:P.densityIter z q≤1+ε)
    {i:ℕ} (hi:i≤q):
    ‖P.B^[i] z-P.μ^i*z‖≤(i:ℝ)*(k:ℝ)*Real.sqrt ε := by
  induction i with
  | zero=>simp
  | succ i ih=>
    have hPrev:=ih (by omega)
    have hErr:=P.rotation_error_small (P.iterate_circle_norm hz i) hε
      ((P.phase_density_le hk hz (by omega : i<q)).trans hD)
    have he:P.B^[i+1] z-P.μ^(i+1)*z=
      (P.B (P.B^[i] z)-P.μ*(P.B^[i] z))+P.μ*((P.B^[i] z)-P.μ^i*z):=by
      rw [iterate_succ_apply',pow_succ];ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h2:‖P.μ‖*‖P.B^[i] z-P.μ^i*z‖≤‖P.B^[i] z-P.μ^i*z‖:=by
      simpa using mul_le_mul_of_nonneg_right (P.μ_norm_lt hk).le (norm_nonneg _)
    push_cast
    nlinarith [hErr,hPrev,h2]

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
