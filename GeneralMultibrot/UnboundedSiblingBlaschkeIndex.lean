/- Exact positive sum of reciprocal circle multiplier defects,
and the forced existence of an arbitrarily slow q-cycle under
a radially neutral Blaschke return. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeFixedGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open UnboundedRationalFixedPointIndex
set_option maxHeartbeats 3000000

/-- Literal fixed polynomial has full degree, and its leading
coefficient is precisely the infinity multiplier correction. -/
theorem Product.fixed_degree {k:ℕ} (hk:0<k) (P:Product k) (q:ℕ) (hq:0<q):
    P.F q≠0 ∧ (P.F q).natDegree=(k+1)^q ∧
    (P.F q).leadingCoeff=(P.N q).leadingCoeff*(1-((starRingEnd ℂ) P.μ)^q) := by
  obtain ⟨hNd,hDd,hN,hD⟩:=P.iterate_degree q
  let a:ℂ:=(P.N q).leadingCoeff
  let b:ℂ:=((starRingEnd ℂ) P.μ)^q
  have ha:a≠0:=leadingCoeff_ne_zero.2 hN
  have hb:‖b‖<1:=by unfold b;rw [norm_pow,Complex.norm_conj];exact pow_lt_one₀ (norm_nonneg _) (P.μ_norm_lt hk) hq.ne'
  have hb1:b≠1:=by intro h;rw [h,norm_one] at hb;exact (lt_irrefl _) hb
  have hLeadCoeff:(P.F q).coeff ((k+1)^q)=a*(1-b):=by
    have hp:0<(k+1)^q:=by positivity
    obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    unfold Product.F
    rw [hl,coeff_sub,coeff_X_mul,←show (P.N q).natDegree=l.succ by omega,coeff_natDegree]
    have he:(P.D q).natDegree=l:=by omega
    rw [←he,coeff_natDegree,P.iterate_lead]
    dsimp [a,b]
    ring
  have hf0:P.F q≠0:=by
    intro h
    rw [h,coeff_zero] at hLeadCoeff
    exact mul_ne_zero ha (sub_ne_zero.2 hb1.symm) hLeadCoeff.symm
  have hDegLe:(P.F q).natDegree≤(k+1)^q:=by
    unfold Product.F
    apply natDegree_sub_le _ _ |>.trans
    rw [hNd,natDegree_X_mul hD]
    omega
  have hDegGe :(k+1)^q≤(P.F q).natDegree:=le_natDegree_of_ne_zero (hLeadCoeff ▸ mul_ne_zero ha (sub_ne_zero.2 hb1.symm))
  have hEq:=le_antisymm hDegLe hDegGe
  refine ⟨hf0,hEq,?_⟩
  rw [←coeff_natDegree,hEq]
  exact hLeadCoeff

/-- At every finite fixed point, the actual multiplier quotient is
the polynomial fixed-index summand. -/
theorem Product.actual_index_sum {k:ℕ} (hk:0<k) (P:Product k) (q:ℕ) (hq:0<q):
    ∑ z∈(P.F q).roots.toFinset, 1/(1-deriv (P.B^[q]) z)=
      1-1/(1-((starRingEnd ℂ) P.μ)^q) := by
  obtain ⟨hF,hDegree,hLead⟩:=P.fixed_degree hk q hq
  obtain ⟨hNd,hDd,hN,hD⟩:=P.iterate_degree q
  have hNo:∀ r,(P.F q).eval r=0→(P.D q).eval r≠0:=fun z hz=>(P.fixed_geometry hk hq hz).1
  have hR:=rational_finite_fixed_index (P.N q) (P.D q) hF (by change 0<(P.F q).natDegree;rw [hDegree];positivity)
    (P.fixed_simple hk hq) (by change (P.D q).natDegree<(P.F q).natDegree;omega) hNo
  change ∑ r∈(P.F q).roots.toFinset, _ = _ at hR
  have hI (z:ℂ) (hz:z∈(P.F q).roots.toFinset):
      deriv (P.B^[q]) z=((P.N q).derivative.eval z*(P.D q).eval z-(P.N q).eval z*(P.D q).derivative.eval z)/((P.D q).eval z)^2 :=
    P.quotient_derivative q (hNo z ((Polynomial.mem_roots hF).1 (Multiset.mem_toFinset.1 hz)))
  calc
    _=∑ r∈(P.F q).roots.toFinset,1/(1-((P.N q).derivative.eval r*(P.D q).eval r-(P.N q).eval r*(P.D q).derivative.eval r)/((P.D q).eval r)^2):=
      Finset.sum_congr rfl (fun r hr=>by rw [hI r hr])
    _=- (P.D q).coeff ((P.F q).natDegree-1)/(P.F q).leadingCoeff:=hR
    _=_:=by
      have he:(P.F q).natDegree-1=(P.D q).natDegree:=by omega
      rw [he,coeff_natDegree,P.iterate_lead,hLead]
      have ha:(P.N q).leadingCoeff≠0:=leadingCoeff_ne_zero.2 hN
      let b:=((starRingEnd ℂ) P.μ)^q
      have hb:‖b‖<1:=by unfold b;rw [norm_pow,Complex.norm_conj];exact pow_lt_one₀ (norm_nonneg _) (P.μ_norm_lt hk) hq.ne'
      have hb1:b≠1:=by intro h;rw [h,norm_one] at hb;exact (lt_irrefl _) hb
      change -(b*(P.N q).leadingCoeff)/((P.N q).leadingCoeff*(1-b))=1-1/(1-b)
      field_simp [ha,sub_ne_zero.2 hb1.symm]
      ring

/-- Finite q-return fixed circle orbit must contain a point with
arbitrarily small positive multiplier defect as the origin
multiplier approaches a primitive unit qth root radially. -/
theorem Product.slow_circle_point {k:ℕ} (hk:0<k) (P:Product k) {q:ℕ} (hq:0<q)
    {s:ℝ} (hs:0<s) (hs1:s<1) (hμ:P.μ^q=(s:ℂ)) {ε:ℝ} (hε:0<ε)
    (hBig: ((k+1)^q:ℝ)/ε < 2/(1-s)-1):
    ∃ z,‖z‖=1 ∧ P.B^[q] z=z ∧ P.densityIter z q<1+ε := by
  classical
  obtain ⟨hF,hDeg,_⟩:=P.fixed_degree hk q hq
  let T:=(P.F q).roots.toFinset
  let R:=T.erase (0:ℂ)
  have hm0:0∈T:=by
    apply Multiset.mem_toFinset.2
    apply (Polynomial.mem_roots hF).2
    have hD:=P.D_closed_ne hk (z:=0) (by simp) q
    have hB:∀ m:ℕ,P.B^[m] 0=0:=by intro m;induction m with | zero=>simp | succ m ih=>rw [iterate_succ_apply',ih,P.B_zero]
    have he:=P.eval_iterate q (0:ℂ) hD
    rw [hB] at he
    have hn: (P.N q).eval 0=0:=(div_eq_zero_iff.1 he.symm).resolve_right hD
    simpa [Product.F] using hn
  have hR (z:ℂ) (hz:z∈R):‖z‖=1 ∧ P.B^[q] z=z:=by
    have hz' := (Finset.mem_erase.1 hz)
    obtain ⟨_,hFix,hType⟩:=P.fixed_geometry hk hq ((Polynomial.mem_roots hF).1 (Multiset.mem_toFinset.1 hz'.2))
    exact ⟨hType.resolve_left hz'.1,hFix⟩
  have hDen (z:ℂ) (hz:z∈R):0<P.densityIter z q-1:=sub_pos.2 (P.iterate_density_gt hk (hR z hz).1 hq)
  have h0:(∑ z∈T,1/(1-deriv (P.B^[q]) z))=
    1/(1-(s:ℂ))-(∑ z∈R,((1/(P.densityIter z q-1):ℝ):ℂ)):=by
    rw [←Finset.sum_erase_add _ _ hm0,(P.iterate_zero_deriv q).deriv,hμ]
    have hEq (z:ℂ) (hz:z∈R):1/(1-deriv (P.B^[q]) z)=-((1/(P.densityIter z q-1):ℝ):ℂ):=by
      obtain ⟨hzN,hzFix⟩:=hR z hz
      rw [(P.iterate_circle_deriv hzN q).deriv,hzFix,div_self (norm_ne_zero_iff.1 (by rw [hzN];exact one_ne_zero)),one_mul]
      push_cast
      rw [show (1:ℂ)-↑(P.densityIter z q)=-(↑(P.densityIter z q)-1) by ring,div_neg]
    rw [Finset.sum_congr rfl hEq,Finset.sum_neg_distrib]
    ring
  have hConj:((starRingEnd ℂ) P.μ)^q=(s:ℂ):=by rw [←map_pow,hμ];simp
  have hSum:=P.actual_index_sum hk q hq
  change ∑ z∈T,_ = _ at hSum
  rw [h0,hConj] at hSum
  have hReal:∑ z∈R,1/(P.densityIter z q-1)=2/(1-s)-1:=by
    have hh:=congrArg Complex.re hSum
    have he:(∑ z∈R,((1/(P.densityIter z q-1):ℝ):ℂ))=((∑ z∈R,1/(P.densityIter z q-1):ℝ):ℂ):=by rw [Complex.ofReal_sum]
    rw [he] at hh
    simp only [Complex.sub_re,Complex.one_re,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hh
    rw [show 2/(1-s)=1/(1-s)+1/(1-s) by ring]
    linarith
  by_contra! hBad
  have hBd (z:ℂ) (hz:z∈R):1/(P.densityIter z q-1)≤1/ε:=
    one_div_le_one_div_of_le hε (by linarith [hBad z (hR z hz).1 (hR z hz).2])
  have hCard:R.card≤(k+1)^q:=by
    calc R.card≤T.card:=Finset.card_erase_le
         _≤(P.F q).roots.card:=Multiset.toFinset_card_le _
         _≤(P.F q).natDegree:=Polynomial.card_roots' _
         _=_:=hDeg
  have hB:∑ z∈R,1/(P.densityIter z q-1)≤((k+1)^q:ℝ)/ε:=by
    calc _≤∑ z∈R,(1/ε):=Finset.sum_le_sum hBd
         _=(R.card:ℝ)/ε:=by simp [Finset.sum_const,nsmul_eq_mul];ring
         _≤_:=div_le_div_of_nonneg_right (by exact_mod_cast hCard) hε.le
  rw [hReal] at hB
  exact (not_le_of_gt hBig) hB

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
