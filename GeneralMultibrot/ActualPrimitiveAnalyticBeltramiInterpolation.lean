/- Holomorphic dependence of the literal Beltrami coefficient of
a small smooth collar deformation z+η(z)u(z). The exact Wirtinger
formula is kept in the uniform Banach norm; fixed measurable
pullback/rotation then gives an actual holomorphic L∞ family. -/
module
public import GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
public import Mathlib.Topology.ContinuousMap.Units
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal NNReal
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualPrimitiveAnalyticBeltramiInterpolation
set_option maxHeartbeats 2800000

/-- Exact ratio μ=η_bar*u/(1+η_z*u+η*u_z) in the sup-norm
Banach algebra on the actual compact collar; positivity estimates
derive a strict <1 bound. All charts are allowed to vary
holomorphically in an arbitrary complex Banach parameter. -/
theorem actual_holomorphic_collar_interpolation_coeff {T:Type*}
    [TopologicalSpace T][CompactSpace T] {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {V:Set E}(η ηz ηbar:C(T,ℂ))(u uz:E→C(T,ℂ))
    (hu:DifferentiableOn ℂ u V)(huz:DifferentiableOn ℂ uz V)
    {s t:ℝ}(hs:0≤s)(ht:0≤t)(hst:s+t<1)
    (hB:∀p∈V,‖ηz*u p+η*uz p‖≤s)
    (hN:∀p∈V,‖ηbar*u p‖≤t):
    ∃μ:E→C(T,ℂ),DifferentiableOn ℂ μ V∧∀p∈V,‖μ p‖≤t/(1-s)∧‖μ p‖<1∧
      ∀z:T,μ p z=(ηbar z*u p z)/(1+ηz z*u p z+η z*uz p z):=by
  let B p:=ηz*u p+η*uz p
  let D p:=1+B p
  let N p:=ηbar*u p
  have hDs(p:E)(hp:p∈V)(z:T):1-s≤‖D p z‖:=by
    have hh:=((B p).norm_coe_le_norm z).trans (hB p hp)
    have he:‖(1:ℂ)‖≤‖D p z‖+‖B p z‖:=by
      calc _=‖D p z-B p z‖:=by simp [D]
           _≤_:=norm_sub_le _ _
    rw [norm_one] at he
    linarith
  have hDpos(p:E)(hp:p∈V)(z:T):0<‖D p z‖:=lt_of_lt_of_le (by linarith) (hDs p hp z)
  have hUnit(p:E)(hp:p∈V):IsUnit (D p):=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 (fun z=>norm_pos_iff.1 (hDpos p hp z))
  have hDd:DifferentiableOn ℂ D V:=(differentiableOn_const (1:C(T,ℂ))).add
    (((differentiableOn_const ηz).mul hu).add ((differentiableOn_const η).mul huz))
  have hNd:DifferentiableOn ℂ N V:=(differentiableOn_const ηbar).mul hu
  let μ p:=N p*Ring.inverse (D p)
  have hμ:DifferentiableOn ℂ μ V:=hNd.mul (hDd.inverse hUnit)
  refine ⟨μ,hμ,fun p hp=>?_⟩
  have hEq(z:T):μ p z=N p z/D p z:=by
    have he:=Ring.mul_inverse_cancel (D p) (hUnit p hp)
    have hz:=congrArg (fun f:C(T,ℂ)=>f z) he
    change D p z*(Ring.inverse (D p)) z=1 at hz
    have h0:=norm_pos_iff.1 (hDpos p hp z)
    change N p z*(Ring.inverse (D p)) z=N p z/D p z
    apply (eq_div_iff h0).2
    rw [mul_assoc,mul_comm _ (D p z),hz,mul_one]
  have hDen:0<1-s:=by linarith
  have hBound:‖μ p‖≤t/(1-s):=by
    apply (ContinuousMap.norm_le _ (div_nonneg ht hDen.le)).2
    intro z
    rw [hEq,norm_div]
    exact div_le_div₀ ht (((N p).norm_coe_le_norm z).trans (hN p hp)) hDen (hDs p hp z)
  refine ⟨hBound,hBound.trans_lt ((div_lt_one hDen).2 (by linarith)),?_⟩
  intro z;rw [hEq];simp [N,D,B,add_assoc]

/-- Fixed measurable transport followed by pointwise rotation is a
genuine bounded complex-linear map from the compact collar space
to L∞. This models repeated pullback on a fixed annulus tower
without assuming analytic dependence of its inverse charts. -/
def fixedBeltramiTransport {T:Type*}[TopologicalSpace T][CompactSpace T]
    [MeasurableSpace T][BorelSpace T]
    (τ:ℂ→T)(hτ:Measurable τ)(α:ℂ→ℂ)(hα:Measurable α)(hαB:∀z,‖α z‖≤1):
    C(T,ℂ)→L[ℂ]Linf:=by
  let F(g:C(T,ℂ))(z:ℂ):ℂ:=α z*g (τ z)
  have hF(g:C(T,ℂ)):MemLp (F g) ⊤ volume:=by
    apply memLp_top_of_bound ((hα.mul (g.continuous.measurable.comp hτ)).aestronglyMeasurable) ‖g‖
    filter_upwards [] with z
    change ‖α z*g (τ z)‖≤‖g‖
    rw [norm_mul]
    exact (mul_le_mul (hαB z) (g.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  let Q(g:C(T,ℂ)):Linf:=(hF g).toLp (F g)
  let L:C(T,ℂ)→ₗ[ℂ]Linf:=
    { toFun:=Q
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hF (f+g)),MemLp.coeFn_toLp (hF f),MemLp.coeFn_toLp (hF g),
          Lp.coeFn_add (Q f) (Q g)] with z h1 h2 h3 h4
        simp only [Pi.add_apply] at h4
        change Q (f+g) z=(Q f+Q g) z
        rw [h4]
        unfold Q
        rw [h1,h2,h3];simp [F,mul_add]
      map_smul' := by
        intro a g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hF (a•g)),MemLp.coeFn_toLp (hF g),Lp.coeFn_smul a (Q g)]
          with z h1 h2 h3
        change Q (a•g) z=(a•Q g) z
        rw [h3]
        simp only [Pi.smul_apply]
        unfold Q
        rw [h1,h2]
        simp [F,smul_eq_mul,mul_left_comm] }
  refine L.mkContinuous 1 (fun g=>?_ )
  rw [one_mul]
  change ‖Q g‖≤‖g‖
  unfold Q
  rw [Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp (hF g))]
  have hLe:eLpNorm (F g) ⊤ volume≤ENNReal.ofReal ‖g‖:=by
    rw [eLpNorm_exponent_top (hF g).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [] with z
    change ‖α z*g (τ z)‖≤‖g‖
    rw [norm_mul]
    exact (mul_le_mul (hαB z) (g.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))

/-- Exact pointwise readout of the fixed transport. -/
theorem fixedBeltramiTransport_ae {T:Type*}[TopologicalSpace T][CompactSpace T]
    [MeasurableSpace T][BorelSpace T]
    (τ:ℂ→T)(hτ:Measurable τ)(α:ℂ→ℂ)(hα:Measurable α)(hαB:∀z,‖α z‖≤1)(g:C(T,ℂ)):
    (fixedBeltramiTransport τ hτ α hα hαB g:ℂ→ℂ)=ᵐ[volume](fun z=>α z*g (τ z)):=by
  refine MemLp.coeFn_toLp ?_
  apply memLp_top_of_bound ((hα.mul (g.continuous.measurable.comp hτ)).aestronglyMeasurable) ‖g‖
  filter_upwards [] with z
  change ‖α z*g (τ z)‖≤‖g‖
  rw [norm_mul]
  exact (mul_le_mul (hαB z) (g.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Actual fixed-annulus pullback of a uniform-norm holomorphic
Beltrami interpolation is an L∞-holomorphic coefficient family. -/
theorem actual_holomorphic_fixed_beltrami_pullback {T E:Type*}
    [TopologicalSpace T][CompactSpace T][MeasurableSpace T][BorelSpace T]
    [NormedAddCommGroup E][NormedSpace ℂ E]{V:Set E}{μ:E→C(T,ℂ)}
    (hμ:DifferentiableOn ℂ μ V)
    (τ:ℂ→T)(hτ:Measurable τ)(α:ℂ→ℂ)(hα:Measurable α)(hαB:∀z,‖α z‖≤1):
    DifferentiableOn ℂ (fun t=>fixedBeltramiTransport τ hτ α hα hαB (μ t)) V:=
  (fixedBeltramiTransport τ hτ α hα hαB).differentiable.comp_differentiableOn hμ

end GeneralMultibrot.ActualPrimitiveAnalyticBeltramiInterpolation
