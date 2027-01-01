/- Actual finite fixed points of a finite Blaschke return iterate:
zero and unit circle only, all simple, with exact multipliers. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeAngular
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2800000

theorem Product.μ_norm_lt {k:ℕ} (hk:0<k) (P:Product k):‖P.μ‖<1:=by
  let j₀:Fin k:=⟨0,hk⟩
  have hRest:(∏ j∈Finset.univ.erase j₀,‖P.a j‖)≤1:=by
    calc _≤∏ j∈Finset.univ.erase j₀,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>(P.norm_a j).le)
         _=1:=by simp
  unfold Product.μ
  rw [norm_mul,norm_prod,P.norm_eta,one_mul]
  simp_rw [norm_neg]
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
  calc _≤1*‖P.a j₀‖:=mul_le_mul_of_nonneg_right hRest (norm_nonneg _)
       _<1:=by simpa using P.norm_a j₀

lemma Product.B_inside_le {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖<1):
    ‖P.B z‖≤‖z‖:=by
  by_cases h:z=0
  · simp [h]
  exact (P.B_inside_strict hk hz h).le

lemma Product.B_closed {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖≤1):
    ‖P.B z‖≤1:=by
  rcases hz.lt_or_eq with h|h
  · exact (P.B_inside_le hk h).trans hz
  · rw [P.B_circle_norm h]

lemma Product.iterate_closed {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖≤1) (q:ℕ):
    ‖P.B^[q] z‖≤1:=by induction q with | zero=>simpa using hz | succ q ih=>rw [iterate_succ_apply'];exact P.B_closed hk ih

lemma Product.iterate_inside_le {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖<1) (q:ℕ):
    ‖P.B^[q] z‖≤‖z‖:=by
  induction q with
  | zero=>simp
  | succ q ih=>rw [iterate_succ_apply'];exact (P.B_inside_le hk (ih.trans_lt hz)).trans ih

theorem Product.D_closed_ne {k:ℕ} (hk:0<k) (P:Product k) {z:ℂ} (hz:‖z‖≤1) (q:ℕ):
    (P.D q).eval z≠0:=by
  induction q with
  | zero=>simp [Product.D,Product.pair]
  | succ q ih=>
    rw [P.D_succ_eval]
    apply mul_ne_zero ih
    apply Finset.prod_ne_zero_iff.2
    intro j _
    have hDen:=moebius_den_ne (P.norm_a j) (P.iterate_closed hk hz q)
    rw [P.eval_iterate q z ih] at hDen
    intro he
    apply hDen
    field_simp [ih]
    simpa using he

lemma Product.D_ne_down {k:ℕ} (P:Product k) {z:ℂ} {q i:ℕ} (hi:i≤q) (hq:(P.D q).eval z≠0):
    (P.D i).eval z≠0:=by
  induction q with
  | zero=>simpa [show i=0 by omega] using hq
  | succ q ih=>
    rcases eq_or_lt_of_le hi with he|he
    · simpa [he] using hq
    · apply ih (by omega)
      intro h;apply hq;rw [P.D_succ_eval,h,zero_mul]

/-- Every non-pole point strictly outside the disk moves outwards
under every full iterate that remains finite. -/
theorem Product.iterate_outside_strict {k:ℕ} (hk:0<k) (P:Product k)
    {z:ℂ} (hz:1<‖z‖) {q:ℕ} (hq:0<q) (hD:(P.D q).eval z≠0):
    ‖z‖<‖P.B^[q] z‖ := by
  induction q with
  | zero=>omega
  | succ q ih=>
    have hDprev: (P.D q).eval z≠0:=P.D_ne_down (by omega) hD
    have hDpro:∀ j,1-(starRingEnd ℂ) (P.a j)*(P.B^[q] z)≠0:=by
      intro j h
      rw [P.eval_iterate q z hDprev] at h
      have he:(P.D q).eval z-(starRingEnd ℂ) (P.a j)*(P.N q).eval z=0:=by field_simp [hDprev] at h;simpa using h
      apply hD
      rw [P.D_succ_eval,Finset.prod_eq_zero (Finset.mem_univ j) he,mul_zero]
    by_cases he:q=0
    · rw [he,iterate_zero] at hDpro
      simpa [he] using P.B_outside_strict hk hz hDpro
    · have hprev:=ih (by omega) hDprev
      rw [iterate_succ_apply']
      exact hprev.trans (P.B_outside_strict hk (hz.trans hprev) hDpro)

/-- Genuine finite fixed-point polynomial. -/
def Product.F {k:ℕ} (P:Product k) (q:ℕ):Polynomial ℂ:=P.N q-X*P.D q

theorem Product.fixed_geometry {k:ℕ} (hk:0<k) (P:Product k) {q:ℕ} (hq:0<q)
    {z:ℂ} (h:(P.F q).eval z=0):
    (P.D q).eval z≠0 ∧ P.B^[q] z=z ∧ (z=0∨‖z‖=1) := by
  have he:(P.N q).eval z=z*(P.D q).eval z:=by simpa [Product.F,eval_sub,eval_mul,eval_X,sub_eq_zero] using h
  have hD:(P.D q).eval z≠0:=by intro hz;apply P.no_common_eval q z;exact ⟨by rw [he,hz,mul_zero],hz⟩
  have hFix:P.B^[q] z=z:=by rw [P.eval_iterate q z hD,he,mul_div_cancel_right₀ _ hD]
  refine ⟨hD,hFix,?_⟩
  by_cases h0:z=0
  · exact Or.inl h0
  apply Or.inr
  rcases lt_trichotomy ‖z‖ 1 with hz|hz|hz
  · obtain ⟨p,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hFirst:=P.B_inside_strict hk hz h0
    have hRest:=P.iterate_inside_le hk (hFirst.trans hz) p
    rw [iterate_succ_apply] at hFix
    rw [hFix] at hRest
    exact False.elim (hFirst.not_ge hRest)
  · exact hz
  · have hh:=P.iterate_outside_strict hk hz hq hD
    rw [hFix] at hh
    exact False.elim (lt_irrefl _ hh)

/-- Literal quotient derivative at a finite fixed point equals the
actual analytic iterate derivative. -/
theorem Product.quotient_derivative {k:ℕ} (P:Product k) (q:ℕ) {z:ℂ}
    (hD:(P.D q).eval z≠0) :
    deriv (P.B^[q]) z=
      ((P.N q).derivative.eval z*(P.D q).eval z-(P.N q).eval z*(P.D q).derivative.eval z)/((P.D q).eval z)^2 := by
  have hDen:∀ᶠ w in 𝓝 z,(P.D q).eval w≠0:=
    (P.D q).continuous.continuousAt.eventually_ne hD
  have he:(P.B^[q])=ᶠ[𝓝 z](fun w=>(P.N q).eval w/(P.D q).eval w):=
    hDen.mono fun w hw=>P.eval_iterate q w hw
  exact (((P.N q).hasDerivAt z).div ((P.D q).hasDerivAt z) hD).congr_of_eventuallyEq he |>.deriv

theorem Product.fixed_simple {k:ℕ} (hk:0<k) (P:Product k) {q:ℕ} (hq:0<q):
    ∀ z,(P.F q).eval z=0→(P.F q).derivative.eval z≠0 := by
  intro z hz
  obtain ⟨hD,hFix,hType⟩:=P.fixed_geometry hk hq hz
  have hEq:(P.N q).eval z=z*(P.D q).eval z:=by simpa [Product.F,eval_sub,eval_mul,eval_X,sub_eq_zero] using hz
  have hFd:(P.F q).derivative.eval z=(P.N q).derivative.eval z-(P.D q).eval z-z*(P.D q).derivative.eval z:=by
    simp [Product.F,derivative_sub,derivative_mul]
    ring
  intro hzero
  have hOne:deriv (P.B^[q]) z=1:=by
    rw [P.quotient_derivative q hD,hEq]
    field_simp [hD]
    rw [hFd] at hzero
    linear_combination hzero
  rcases hType with hz0|hz1
  · rw [hz0,(P.iterate_zero_deriv q).deriv] at hOne
    have hNorm:=congrArg norm hOne
    rw [norm_pow,norm_one] at hNorm
    exact (pow_lt_one₀ (norm_nonneg _) (P.μ_norm_lt hk) hq.ne').ne hNorm
  · rw [(P.iterate_circle_deriv hz1 q).deriv,hFix,div_self (norm_ne_zero_iff.1 (by rw [hz1];exact one_ne_zero)),one_mul] at hOne
    have he:P.densityIter z q=1:=by exact_mod_cast hOne
    exact (P.iterate_density_gt hk hz1 hq).ne' he

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
