/- Exact algebraic rational fixed point index. A square-free
polynomial interpolation identity is proved directly by divided
differences over the actual finite fixed points, with no residue
theorem assumption. -/
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedRationalFixedPointIndex
set_option maxHeartbeats 2500000

/-- Actual simple roots have no repeated root multiplicity. -/
theorem roots_nodup_of_simple (F:Polynomial ℂ) (hF:F≠0)
    (hS:∀ r,F.eval r=0→F.derivative.eval r≠0):F.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.2
  intro r
  by_contra! h
  have hr : r∈F.roots := Multiset.count_pos.1 (by omega)
  have hR:F.eval r=0 := (Polynomial.mem_roots hF).1 hr
  have hh:1<rootMultiplicity r F:=by rwa [←Polynomial.count_roots]
  have hzero:=Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity hh
  exact hS r hR (by simpa only [Function.iterate_one,Polynomial.IsRoot] using hzero)

/-- Coefficient at degree m-1 equals the sum of actual partial-fraction
residues multiplied by the leading coefficient of the simple-root
denominator. The full finite interpolation identity is verified. -/
theorem simple_polynomial_residue_sum (F H:Polynomial ℂ) (hm:0<F.natDegree)
    (hF:F≠0) (hS:∀ r,F.eval r=0→F.derivative.eval r≠0)
    (hH:H.natDegree<F.natDegree) :
    ∑ r∈F.roots.toFinset,H.eval r/F.derivative.eval r=
      H.coeff (F.natDegree-1)/F.leadingCoeff := by
  classical
  let T:=F.roots.toFinset
  let m:=F.natDegree
  let Q:=fun r:ℂ=>F /ₘ (X-C r)
  have hroot (r:ℂ) (hr:r∈T):F.eval r=0:=(Polynomial.mem_roots hF).1 (Multiset.mem_toFinset.1 hr)
  have hQ (r:ℂ): (Q r).natDegree=m-1:=by
    rw [show Q r=F /ₘ (X-C r) by rfl,natDegree_divByMonic F (monic_X_sub_C r),natDegree_X_sub_C]
  have hLead (r:ℂ):(Q r).coeff (m-1)=F.leadingCoeff:=by
    rw [←hQ r,coeff_natDegree]
    exact leadingCoeff_divByMonic_X_sub_C F (by rw [degree_eq_natDegree hF];exact_mod_cast hm.ne') r
  have hFact (r:ℂ) (hr:r∈T):(X-C r)*Q r=F:=
    (mul_divByMonic_eq_iff_isRoot).2 (hroot r hr)
  have hAt (r:ℂ) (hr:r∈T):(Q r).eval r=F.derivative.eval r:=by
    have he:=congrArg (fun p:Polynomial ℂ=>p.derivative.eval r) (hFact r hr)
    simpa only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,eval_add,eval_mul,eval_one,
      eval_sub,eval_X,eval_C,sub_self,one_mul,zero_mul,add_zero] using he
  have hAway (r s:ℂ) (hr:r∈T) (hs:s∈T) (hne:r≠s):(Q r).eval s=0:=by
    have he:=congrArg (Polynomial.eval s) (hFact r hr)
    simp only [eval_mul,eval_sub,eval_X,eval_C,hroot s hs] at he
    exact (mul_eq_zero.1 he).resolve_left (sub_ne_zero.2 hne.symm)
  let S:Polynomial ℂ:=∑ r∈T,C (H.eval r/F.derivative.eval r)*Q r
  have hSnat:S.natDegree≤m-1:=natDegree_sum_le_of_forall_le _ _ (fun r hr=>
    (natDegree_C_mul_le _ _).trans_eq (hQ r))
  have hEval (r:ℂ) (hr:r∈T):S.eval r=H.eval r:=by
    rw [show S=∑ s∈T,C (H.eval s/F.derivative.eval s)*Q s by rfl,eval_finsetSum,
      Finset.sum_eq_single_of_mem r hr]
    · rw [eval_mul,eval_C,hAt r hr,div_mul_cancel₀ _ (hS r (hroot r hr))]
    · intro s hs hne
      rw [eval_mul,hAway s r hs hr hne,mul_zero]
  have hTcard:T.card=m:=by
    dsimp [T,m]
    rw [Multiset.toFinset_card_of_nodup (roots_nodup_of_simple F hF hS),IsAlgClosed.card_roots_eq_natDegree]
  have hSH:S=H:=by
    by_contra he
    have hh:S-H≠0:=sub_ne_zero.2 he
    have hsub:T⊆(S-H).roots.toFinset:=by
      intro r hr
      apply Multiset.mem_toFinset.2
      apply (Polynomial.mem_roots hh).2
      change (S-H).eval r=0
      rw [eval_sub,hEval r hr,sub_self]
    have h1:=Finset.card_le_card hsub
    have h2:((S-H).roots.toFinset.card)≤(S-H).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have h3:(S-H).natDegree≤m-1:=
      (natDegree_sub_le _ _).trans (max_le hSnat (by dsimp [m];omega))
    rw [hTcard] at h1
    dsimp [m] at h1 h3
    omega
  have hCoeff:=congrArg (fun p:Polynomial ℂ=>p.coeff (m-1)) hSH
  dsimp [S] at hCoeff
  rw [finsetSum_coeff] at hCoeff
  simp_rw [coeff_C_mul,hLead] at hCoeff
  rw [←Finset.sum_mul] at hCoeff
  exact (eq_div_iff (leadingCoeff_ne_zero.2 hF)).2 hCoeff

/-- For a rational function N(z)/D(z) with all finite fixed points
simple, polynomial degree one greater than denominator, and
nonvanishing denominator at every fixed point, the finite index is
the exact coefficient ratio. The derivative is the literal quotient
rule, not a separately supplied multiplier. -/
theorem rational_finite_fixed_index (N D:Polynomial ℂ)
    (hF:N-X*D≠0) (hm:0<(N-X*D).natDegree)
    (hS:∀ r,(N-X*D).eval r=0→(N-X*D).derivative.eval r≠0)
    (hD:D.natDegree<(N-X*D).natDegree)
    (hNo:∀ r,(N-X*D).eval r=0→D.eval r≠0):
    ∑ r∈(N-X*D).roots.toFinset,
      1/(1-(N.derivative.eval r*D.eval r-N.eval r*D.derivative.eval r)/(D.eval r)^2)
      =-D.coeff ((N-X*D).natDegree-1)/(N-X*D).leadingCoeff := by
  classical
  let F:=N-X*D
  have h:=simple_polynomial_residue_sum F D hm hF hS hD
  have hTerm (r:ℂ) (hr:r∈F.roots.toFinset):
      1/(1-(N.derivative.eval r*D.eval r-N.eval r*D.derivative.eval r)/(D.eval r)^2)
      =-(D.eval r/F.derivative.eval r):=by
    have hR:F.eval r=0:=(Polynomial.mem_roots hF).1 (Multiset.mem_toFinset.1 hr)
    have hNe:D.eval r≠0:=hNo r hR
    have hN:N.eval r=r*D.eval r:=by
      apply sub_eq_zero.1
      simpa only [F,eval_sub,eval_mul,eval_X] using hR
    have hFd:F.derivative.eval r=N.derivative.eval r-D.eval r-r*D.derivative.eval r:=by
      simp [F,derivative_sub,derivative_mul]
      ring
    have hFne:=hS r hR
    have hCalc:1-(N.derivative.eval r*D.eval r-N.eval r*D.derivative.eval r)/(D.eval r)^2=
        -(F.derivative.eval r)/(D.eval r):=by
      rw [hN,hFd]
      field_simp
      ring
    rw [hCalc]
    field_simp
  change ∑ r∈F.roots.toFinset,_ = _
  calc
    _=∑ r∈F.roots.toFinset,-(D.eval r/F.derivative.eval r):=Finset.sum_congr rfl hTerm
    _=_:=by rw [Finset.sum_neg_distrib,h];ring

end GeneralMultibrot.UnboundedRationalFixedPointIndex
