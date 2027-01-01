/- Exact angular derivative of the actual finite Blaschke return and
every iterated unit-circle orbit, with the true multiplier at zero. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeCircle
public import GeneralMultibrot.UnboundedSiblingBlaschkeIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.ActualBasinBlaschke (m)
set_option maxHeartbeats 2500000

private lemma hasDerivAt_finprod_log {ι:Type*} (s:Finset ι) (f:ι→ℂ→ℂ) (b:ι→ℂ)
    {z:ℂ} (h:∀ j∈s,HasDerivAt (f j) (b j) z) (h0:∀ j∈s,f j z≠0):
    HasDerivAt (fun w=>∏ j∈s,f j w)
      ((∏ j∈s,f j z)*∑ j∈s,b j/f j z) z := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using hasDerivAt_const z (1:ℂ)
  | @insert j s hj ih=>
    have hb:=h j (Finset.mem_insert_self _ _)
    have hs:=ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)) (fun k hk=>h0 k (Finset.mem_insert_of_mem hk))
    have hh:=hb.mul hs
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    convert hh using 1
    field_simp [h0 j (Finset.mem_insert_self _ _)]

def Product.density {k:ℕ} (P:Product k) (z:ℂ):ℝ:=
  1+∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖^2

lemma Product.factor_ne {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1) (j:Fin k):
    m (P.a j) z≠0:=norm_ne_zero_iff.1 (by rw [moebius_circle_norm (P.norm_a j) hz];exact one_ne_zero)

theorem Product.density_gt {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖=1):
    1<P.density z := by
  unfold Product.density
  have hPos(j:Fin k):0<(1-‖P.a j‖^2)/‖z-P.a j‖^2:=by
    have he:z-P.a j≠0:=by intro h;have hh:=congrArg norm (sub_eq_zero.1 h);rw [hz] at hh;exact (P.norm_a j).ne hh.symm
    exact div_pos (by nlinarith [P.norm_a j,norm_nonneg (P.a j)]) (pow_pos (norm_pos_iff.2 he) _)
  have hSum:0<∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖^2:=
    Finset.sum_pos (fun j _=>hPos j) ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  linarith

theorem Product.B_angular {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1):
    HasDerivAt P.B ((P.B z/z)*(P.density z:ℂ)) z := by
  have hz0:z≠0:=norm_ne_zero_iff.1 (by rw [hz];exact one_ne_zero)
  let f:=fun j:Fin k=>m (P.a j)
  let b:=fun j:Fin k=>(1-(starRingEnd ℂ) (P.a j)*P.a j)/(1-(starRingEnd ℂ) (P.a j)*z)^2
  have hProd:=hasDerivAt_finprod_log Finset.univ f b
    (fun j _=>moebius_hasDeriv (P.norm_a j) hz.le) (fun j _=>P.factor_ne hz j)
  have h1:HasDerivAt (fun w:ℂ=>P.eta*w) P.eta z:=by convert (hasDerivAt_id z).const_mul P.eta using 1 <;> simp <;> rfl
  have h:=h1.mul hProd
  have hD (j:Fin k):b j/f j z=((1-‖P.a j‖^2)/‖z-P.a j‖^2:ℝ)/z:=by
    have he:=moebius_angular_deriv (P.norm_a j) hz
    rw [(moebius_hasDeriv (P.norm_a j) hz.le).deriv] at he
    apply (eq_div_iff hz0).2
    dsimp [f,b]
    rw [div_mul_eq_mul_div,mul_comm _ z]
    exact he
  convert h using 1
  · funext w;rfl
  · unfold Product.B Product.density
    simp_rw [hD]
    rw [←Finset.sum_div,Complex.ofReal_add,Complex.ofReal_sum]
    dsimp [f,m]
    field_simp [hz0]

/-- True attracting-origin derivative of the literal product. -/
theorem Product.B_zero_deriv {k:ℕ} (P:Product k):
    HasDerivAt P.B P.μ 0 := by
  let f:=fun j:Fin k=>m (P.a j)
  let b:=fun j:Fin k=>(1-(starRingEnd ℂ) (P.a j)*P.a j)/(1-(starRingEnd ℂ) (P.a j)*0)^2
  have hProd:=hasDerivAt_finprod_log Finset.univ f b
    (fun j _=>moebius_hasDeriv (P.norm_a j) (by simp))
    (fun j _=>by simp [f,P.nonzero_a j])
  have h1:HasDerivAt (fun w:ℂ=>P.eta*w) P.eta 0:=by convert (hasDerivAt_id (0:ℂ)).const_mul P.eta using 1 <;> simp <;> rfl
  have h:=h1.mul hProd
  convert h using 1
  · funext w;rfl
  · simp [Product.μ,f]

@[simp] lemma Product.B_zero {k:ℕ} (P:Product k):P.B 0=0:=by simp [Product.B]

def Product.densityIter {k:ℕ} (P:Product k) (z:ℂ):ℕ→ℝ
  | 0=>1
  | q+1=>P.density (P.B^[q] z)*P.densityIter z q

theorem Product.iterate_circle_norm {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1) (q:ℕ):
    ‖P.B^[q] z‖=1:=by
  induction q with
  | zero=>simpa using hz
  | succ q ih=>rw [iterate_succ_apply'];exact P.B_circle_norm ih

theorem Product.iterate_circle_deriv {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1) (q:ℕ):
    HasDerivAt (P.B^[q]) ((P.B^[q] z/z)*(P.densityIter z q:ℂ)) z := by
  have hz0:z≠0:=norm_ne_zero_iff.1 (by rw [hz];exact one_ne_zero)
  induction q with
  | zero=>simpa [Product.densityIter,hz0] using hasDerivAt_id z
  | succ q ih=>
    have hN:=P.iterate_circle_norm hz q
    have hNe:(P.B^[q]) z≠0:=norm_ne_zero_iff.1 (by rw [hN];exact one_ne_zero)
    rw [iterate_succ',Product.densityIter,Complex.ofReal_mul]
    convert (P.B_angular hN).comp z ih using 1
    simp only [Function.comp_apply]
    field_simp [hz0,hNe]

theorem Product.iterate_density_ge {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖=1) (q:ℕ):
    1≤P.densityIter z q := by
  induction q with
  | zero=>simp [Product.densityIter]
  | succ q ih=>
    rw [Product.densityIter]
    have hD:=P.density_gt hk (P.iterate_circle_norm hz q)
    exact one_le_mul_of_one_le_of_one_le hD.le ih

theorem Product.iterate_density_gt {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖=1)
    {q:ℕ} (hq:0<q):1<P.densityIter z q := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Product.densityIter]
  have hD:=P.density_gt hk (P.iterate_circle_norm hz s)
  have hI:=P.iterate_density_ge hk hz s
  exact hD.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hD).le hI)

theorem Product.iterate_zero_deriv {k:ℕ} (P:Product k) (q:ℕ):
    HasDerivAt (P.B^[q]) (P.μ^q) 0 := by
  have h0:∀ m:ℕ,P.B^[m] 0=0:=by intro m;induction m with | zero=>simp | succ m ih=>rw [iterate_succ_apply',ih,P.B_zero]
  induction q with
  | zero=>simpa using hasDerivAt_id (0:ℂ)
  | succ q ih=>
    rw [iterate_succ',pow_succ,mul_comm]
    have hB:HasDerivAt P.B P.μ ((P.B^[q]) 0):=by rw [h0 q];exact P.B_zero_deriv
    exact hB.comp 0 ih

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
