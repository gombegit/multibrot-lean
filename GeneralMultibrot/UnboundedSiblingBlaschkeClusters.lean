/- The actual nearly-neutral circle orbit avoids the single cluster
of return-fixed marks. This forces a single marked fixed-angle bin
rather than merely a cyclic rotation of the degree-d circle map. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeSlowOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2200000

/-- All genuine fixed circle marks lie in one short cluster when the
nonzero zeros approach the single critical direction, and their
radial deficits have quadratic order. -/
theorem Product.fixed_cluster {k:ℕ} (hk:0<k) (P:Product k)
    {δ C ρ:ℝ} (hδ:0<δ) (hC:0<C) (hρ:0<ρ)
    (hμ:ρ≤‖1-P.μ‖)
    (hA:∀ j,‖P.a j-1‖≤C*δ)
    (hA2:∀ j,1-‖P.a j‖^2≤C*δ^2)
    (hδsmall:(k:ℝ)*C*δ<ρ)
    {z:ℂ} (hz:‖z‖=1) (hFix:P.B z=z):
    ‖z-1‖≤(C+1)*δ := by
  by_contra! h
  have hDen(j:Fin k):δ<‖z-P.a j‖:=by
    have he:‖z-1‖≤‖z-P.a j‖+‖P.a j-1‖:=by
      calc _=‖z-P.a j+(P.a j-1)‖:=by ring_nf
           _≤_:=norm_add_le _ _
    nlinarith [hA j]
  have hTm(j:Fin k):(1-‖P.a j‖^2)/‖z-P.a j‖≤C*δ:=by
    apply (div_le_iff₀ (hδ.trans (hDen j))).2
    nlinarith [hA2 j,mul_nonneg hC.le (mul_nonneg hδ.le (sub_nonneg.2 (hDen j).le))]
  have hErr:=P.rotation_error hz
  rw [hFix] at hErr
  rw [show z-P.μ*z=(1-P.μ)*z by ring,norm_mul,hz,mul_one] at hErr
  have hSum:∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖≤(k:ℝ)*C*δ:=by
    calc _≤∑ _j:Fin k,C*δ:=Finset.sum_le_sum fun j _=>hTm j
         _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring
  exact hδsmall.not_ge (hμ.trans (hErr.trans hSum))

/-- Conversely a slow angular phase cannot lie near that cluster,
because every Poisson summand from an omitted zero has a positive
lower bound there. -/
theorem Product.slow_outside_cluster {k:ℕ} (hk:0<k) (P:Product k)
    {δ C c ε:ℝ} (hδ:0<δ) (hC:0<C) (hc:0<c)
    (hA:∀ j,‖P.a j-1‖≤C*δ)
    (hA2:∀ j,c*δ^2≤1-‖P.a j‖^2)
    (hε:ε<c/(2*C+1)^2)
    {z:ℂ} (hz:‖z‖=1) (hD:P.density z≤1+ε):
    (C+1)*δ<‖z-1‖ := by
  by_contra! h
  let j₀:Fin k:=⟨0,hk⟩
  have hU:‖z-P.a j₀‖≤(2*C+1)*δ:=by
    have he:‖z-P.a j₀‖≤‖z-1‖+‖P.a j₀-1‖:=by
      calc _=‖(z-1)-(P.a j₀-1)‖:=by ring_nf
           _≤_:=norm_sub_le _ _
    linarith [hA j₀]
  have hNe:z-P.a j₀≠0:=by
    intro h
    have he:=congrArg norm (sub_eq_zero.1 h)
    rw [hz] at he
    exact (P.norm_a j₀).ne he.symm
  have hDen:0<‖z-P.a j₀‖:=norm_pos_iff.2 hNe
  have hSq:‖z-P.a j₀‖^2≤((2*C+1)*δ)^2:=by nlinarith
  have hTerm:c/(2*C+1)^2≤(1-‖P.a j₀‖^2)/‖z-P.a j₀‖^2:=by
    calc _=c*δ^2/((2*C+1)*δ)^2:=by field_simp
         _≤(1-‖P.a j₀‖^2)/((2*C+1)*δ)^2:=
           div_le_div_of_nonneg_right (hA2 j₀) (sq_nonneg _)
         _≤_:=div_le_div_of_nonneg_left (by nlinarith [P.norm_a j₀,norm_nonneg (P.a j₀)]) (sq_pos_of_pos hDen) hSq
  have hSum:∑ j,(1-‖P.a j‖^2)/‖z-P.a j‖^2≤ε:=by unfold Product.density at hD;linarith
  have he:(1-‖P.a j₀‖^2)/‖z-P.a j₀‖^2≤ε:=
    (Finset.single_le_sum (fun j _=>P.poisson_nonneg hz j) (Finset.mem_univ j₀)).trans hSum
  exact hε.not_ge (hTerm.trans he)

/-- The selected q-return point and all its q forward phases avoid
the actual cluster containing every fixed mark. -/
theorem Product.slow_cycle_cluster_separation {k:ℕ} (hk:0<k) (P:Product k)
    {δ C c ρ ε:ℝ} (hδ:0<δ) (hC:0<C) (hc:0<c) (hρ:0<ρ)
    (hμ:ρ≤‖1-P.μ‖)
    (hA:∀ j,‖P.a j-1‖≤C*δ)
    (hA2:∀ j,c*δ^2≤1-‖P.a j‖^2 ∧ 1-‖P.a j‖^2≤C*δ^2)
    (hδsmall:(k:ℝ)*C*δ<ρ) (hε:ε<c/(2*C+1)^2)
    {q:ℕ} {z:ℂ} (hz:‖z‖=1) (hD:P.densityIter z q≤1+ε):
    (∀ b,‖b‖=1→P.B b=b→‖b-1‖≤(C+1)*δ) ∧
    ∀ i<q,(C+1)*δ<‖P.B^[i] z-1‖ := by
  exact ⟨fun b hb hFix=>P.fixed_cluster hk hδ hC hρ hμ hA (fun j=>(hA2 j).2) hδsmall hb hFix,
    fun i hi=>P.slow_outside_cluster hk hδ hC hc hA (fun j=>(hA2 j).1) hε
      (P.iterate_circle_norm hz i) ((P.phase_density_le hk hz hi).trans hD)⟩

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
