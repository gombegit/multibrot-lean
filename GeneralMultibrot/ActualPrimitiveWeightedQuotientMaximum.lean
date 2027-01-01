/- Degree-independent analytic weighted-quotient maximum principle.
The core idea is the finite-chart comparison in Kaarel Kurik's
MLC/Quotient.lean (1927e00ddc59, Apache-2.0); this version uses
a direct holomorphic linearization of squared norms, for arbitrary
finite scalar observations. It does not assume scalar chart zeros
are simple. The actual chart-to-chart transfer is a distinct input. -/
module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped BigOperators ComplexConjugate
namespace GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
set_option maxHeartbeats 3000000

/-- Completing a complex squared norm splits it into the real
part of a holomorphic linear function and a nonnegative square. -/
theorem actual_sq_norm_linearization (z x:ℂ):
    ‖z‖^2=‖x‖^2+2*(conj x*(z-x)).re+‖z-x‖^2:=by
  simp only[Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

/-- A strictly positive quadratic term rules out a nonzero
interior maximum of a holomorphic quotient's weighted norm.
The proof uses only the ordinary maximum modulus theorem. -/
theorem actual_no_positive_weighted_local_max
    {J:Type*}[Fintype J]{Q H:ℂ→ℂ}{A:J→ℂ→ℂ}{b:ℝ}(hb:0<b)
    {x:ℂ}(hQ:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ Q z)
    (hH:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ H z)
    (hA:∀j,∀ᶠ z in 𝓝 x,DifferentiableAt ℂ (A j) z)
    (hQx:Q x≠0):
    ¬IsLocalMax (fun z:ℂ=>‖Q z‖*Real.exp ((H z).re+b*(∑j,‖A j z‖^2)+b*‖z‖^2)) x:=by
  classical
  let T(z:ℂ):ℂ:=H z+(2*b:ℝ)*(conj x*(z-x)+∑j,conj (A j x)*(A j z-A j x))
  let w(z:ℂ):ℝ:=(H z).re+b*(∑j,‖A j z‖^2)+b*‖z‖^2
  let C:ℝ:=b*(∑j,‖A j x‖^2)+b*‖x‖^2
  let V(z:ℂ):ℝ:=b*‖z-x‖^2+b*(∑j,‖A j z-A j x‖^2)
  have hTx:T x=H x:=by simp[T]
  have hVx:V x=0:=by simp[V]
  have hVnon(z:ℂ):0≤V z:=by
    dsimp[V]
    exact add_nonneg (mul_nonneg hb.le (sq_nonneg _))
      (mul_nonneg hb.le (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have hVpos(z:ℂ)(hz:z≠x):0<V z:=by
    have h1:0<b*‖z-x‖^2:=mul_pos hb (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2)
    have h2:0≤b*(∑j,‖A j z-A j x‖^2):=mul_nonneg hb.le (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    exact add_pos_of_pos_of_nonneg h1 h2
  have hSum(z:ℂ):(∑j,‖A j z‖^2)=(∑j,‖A j x‖^2)+
      2*(∑j,(conj (A j x)*(A j z-A j x)).re)+(∑j,‖A j z-A j x‖^2):=by
    simpa only[Finset.sum_add_distrib,Finset.mul_sum] using
      (Finset.sum_congr rfl fun j (_:j∈Finset.univ)=>actual_sq_norm_linearization (A j z) (A j x))
  have hEq(z:ℂ):w z=(T z).re+C+V z:=by
    dsimp[w,T,C,V]
    rw[hSum,actual_sq_norm_linearization z x]
    simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
    ring
  have hT:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ T z:=by
    have hAll:∀ᶠ z in 𝓝 x,∀j,DifferentiableAt ℂ (A j) z:=
      Filter.eventually_all.2 hA
    filter_upwards[hH,hAll] with z hhz haz
    dsimp[T]
    fun_prop
  let f(z:ℂ):ℂ:=Q z*Complex.exp (T z)
  have hf:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ f z:=by
    filter_upwards[hQ,hT] with z hq ht
    exact hq.mul ht.cexp
  have hfx:0<‖f x‖:=norm_pos_iff.2 (mul_ne_zero hQx (Complex.exp_ne_zero _))
  have hNorm(z:ℂ):‖Q z‖*Real.exp (w z)=‖f z‖*Real.exp (C+V z):=by
    rw [hEq, add_assoc,Real.exp_add (T z).re (C + V z), show ‖f z‖=‖Q z‖*Real.exp (T z).re by simp[f,norm_mul,Complex.norm_exp]]
    ring
  intro hMax
  have hMax':∀ᶠ z in 𝓝 x,‖Q z‖*Real.exp (w z)≤‖Q x‖*Real.exp (w x):=hMax
  have hMx:IsLocalMax (norm∘f) x:=by
    filter_upwards[hMax'] with z hz
    rw[hNorm,hNorm,hVx,add_zero] at hz
    change ‖f z‖≤‖f x‖
    have hm:Real.exp C≤Real.exp (C+V z):=Real.exp_le_exp.mpr (by linarith [hVnon z])
    exact (mul_le_mul_iff_left₀ (Real.exp_pos C)).1
      ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hz)
  have hConst:=Complex.norm_eventually_eq_of_isLocalMax hf hMx
  have hBad:∀ᶠ z in 𝓝[≠] x,False:=by
    filter_upwards[hMax'.filter_mono nhdsWithin_le_nhds,
      hConst.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he hne
    change z≠x at hne
    rw[hNorm,hNorm,hVx,add_zero,he] at hz
    exact not_le_of_gt (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by linarith [hVpos z hne])) hfx) hz
  exact (inferInstance : NeBot (𝓝[≠] x)).ne (eventually_false_iff_eq_bot.1 hBad)

/-- Weighted finite-atlas comparison. The actual transfer
may decrease the quotient by at most factor M, but gains a
weight gap larger than log M. No order-of-zero assertion is
used in this maximum comparison. -/
theorem actual_finite_weighted_atlas_bound
    {I:Type*}[Fintype I][Nonempty I]
    (O:I→Set ℂ)(Q:I→ℂ→ℂ)(w:I→ℂ→ℝ)(hO:∀i,IsOpen (O i))
    (hCompact:∀i,IsCompact (closure (O i)))(hNon:∀i,(closure (O i)).Nonempty)
    (hCont:∀i,ContinuousOn (fun z=>‖Q i z‖*Real.exp (w i z)) (closure (O i)))
    {B M Wlo:ℝ}(hB:0<B)(hM:0<M)
    (hSmall:∀i z,z∈closure (O i)→‖Q i z‖≤M→‖Q i z‖*Real.exp (w i z)≤B)
    (hNoMax:∀i z,z∈O i→Q i z≠0→¬IsLocalMax (fun u=>‖Q i u‖*Real.exp (w i u)) z)
    (hTransfer:∀i z,z∈frontier (O i)→M<‖Q i z‖→
      ∃j,z∈O j∧‖Q i z‖≤M*‖Q j z‖∧M*Real.exp (w i z)<Real.exp (w j z))
    (hW:∀i z,z∈closure (O i)→Wlo≤w i z):
    ∀i z,z∈closure (O i)→‖Q i z‖≤B/Real.exp Wlo:=by
  classical
  let u(i:I)(z:ℂ):ℝ:=‖Q i z‖*Real.exp (w i z)
  have hEach:∀i,∃z∈closure (O i),IsMaxOn (u i) (closure (O i)) z:=fun i=>
    (hCompact i).exists_isMaxOn (hNon i) (hCont i)
  choose p hp hpMax using hEach
  obtain ⟨i,hi⟩:=Finite.exists_max (fun i=>u i (p i))
  have hGlobal:∀j z,z∈closure (O j)→u j z≤u i (p i):=fun j z hz=>
    (hpMax j hz).trans (hi j)
  have hUB:u i (p i)≤B:=by
    by_contra! hLarge
    have hRatio:M<‖Q i (p i)‖:=by
      by_contra! hSmall'
      exact not_lt_of_ge (hSmall i _ (hp i) hSmall') hLarge
    have hNonzero:Q i (p i)≠0:=norm_pos_iff.1 (hM.trans hRatio)
    have hOutside:p i∉O i:=by
      intro hInside
      apply hNoMax i _ hInside hNonzero
      filter_upwards[(hO i).mem_nhds hInside] with z hz
      exact hpMax i (subset_closure hz)
    have hFront:p i∈frontier (O i):=by
      rw[(hO i).frontier_eq]
      exact ⟨hp i,hOutside⟩
    obtain ⟨j,hj,hQ,hGap⟩:=hTransfer i _ hFront hRatio
    have hQpos:0<‖Q j (p i)‖:=by
      by_contra! hz
      have hLe :‖Q i (p i)‖≤0:=hQ.trans (mul_nonpos_of_nonneg_of_nonpos hM.le hz)
      linarith
    apply not_lt_of_ge (hGlobal j _ (subset_closure hj))
    dsimp[u]
    calc
      ‖Q i (p i)‖*Real.exp (w i (p i))≤(M*‖Q j (p i)‖)*Real.exp (w i (p i)):=
        mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
      _=‖Q j (p i)‖*(M*Real.exp (w i (p i))):=by ring
      _<‖Q j (p i)‖*Real.exp (w j (p i)):=mul_lt_mul_of_pos_left hGap hQpos
  intro i z hz
  apply (le_div_iff₀ (Real.exp_pos Wlo)).2
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hW i z hz)) (norm_nonneg _)).trans
    ((hGlobal i z hz).trans hUB)
end GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
