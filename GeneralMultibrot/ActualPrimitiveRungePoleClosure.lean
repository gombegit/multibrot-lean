/- Elementary pole moving for Runge approximation on compact full
physical sets. Uses analytic inversion of a genuine Banach algebra,
its closed polynomial subalgebra and analytic continuation in the
connected complement. No general Mergelyan or hyperbolicity theorem. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Ring
namespace GeneralMultibrot.ActualPrimitiveRungePoleClosure
set_option autoImplicit false
set_option maxHeartbeats 5000000

section Abstract
variable {A:Type*}[NormedCommRing A][NormedAlgebra ℂ A][CompleteSpace A]

def polyClosure(z:A):Subalgebra ℂ A:=(Algebra.adjoin ℂ ({z}:Set A)).topologicalClosure

def resolvent(z:A)(a:ℂ):A:=Ring.inverse (algebraMap ℂ A a-z)

/-- The distant pole belongs to the closed polynomial algebra by the
actual convergent geometric series. -/
theorem actual_far_resolvent_mem {z:A}{a:ℂ}(ha:‖z‖<‖a‖)
    (hUnit:IsUnit (algebraMap ℂ A a-z)):
    resolvent z a∈polyClosure z:=by
  let S:=polyClosure z
  have hz:z∈S:=(Algebra.adjoin ℂ ({z}:Set A)).le_topologicalClosure (Algebra.subset_adjoin (by simp))
  have ha0:a≠0:=norm_pos_iff.1 ((norm_nonneg z).trans_lt ha)
  let x:A:=a⁻¹•z
  have hx:‖x‖<1:=by
    rw[show x=a⁻¹•z from rfl,norm_smul,norm_inv,←div_eq_inv_mul,div_lt_one ((norm_nonneg z).trans_lt ha)]
    exact ha
  have hxS:x∈S:=S.smul_mem hz _
  have hClosed:IsClosed (S:Set A):=(Algebra.adjoin ℂ ({z}:Set A)).isClosed_topologicalClosure
  have hGeo:Ring.inverse (1-x)∈S:=by
    apply hClosed.mem_of_tendsto (hasSum_geom_series_inverse x hx)
    exact Eventually.of_forall (fun s=>S.sum_mem (fun i _=>S.pow_mem hxS i))
  have hProd:(algebraMap ℂ A a-z)*(a⁻¹•Ring.inverse (1-x))=1:=by
    have he:(algebraMap ℂ A a-z)*(a⁻¹•(1:A))=1-x:=by
      rw[Algebra.smul_def,mul_one,sub_mul,←map_mul,mul_inv_cancel₀ ha0,map_one]
      dsimp[x]
      rw[Algebra.smul_def,mul_comm z]
    calc
      _=((algebraMap ℂ A a-z)*(a⁻¹•(1:A)))*Ring.inverse (1-x):=by
        simp only[Algebra.smul_def,map_one,mul_one,mul_assoc]
      _=1:=by rw[he,Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hx)]
  have hEq:resolvent z a=a⁻¹•Ring.inverse (1-x):=by
    rw[resolvent]
    calc
      _=Ring.inverse (algebraMap ℂ A a-z)*1:=by simp
      _=Ring.inverse (algebraMap ℂ A a-z)*((algebraMap ℂ A a-z)*(a⁻¹•Ring.inverse (1-x))):=by rw[hProd]
      _=_:=Ring.inverse_mul_cancel_left _ _ hUnit
  rw[hEq]
  exact S.smul_mem hGeo _

/-- The quotient by the closed polynomial algebra has analytic zero
resolvent at every connected pole position once it is zero near one
far pole. This is exact pole moving, including unbounded distances. -/
theorem actual_connected_resolvent_mem {z:A}{U:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)
    (hUnit:∀a∈U,IsUnit (algebraMap ℂ A a-z))
    {a₀:ℂ}(ha₀:a₀∈U)(hFar:‖z‖<‖a₀‖):
    ∀a∈U,resolvent z a∈polyClosure z:=by
  let S:Submodule ℂ A:=(polyClosure z).toSubmodule
  letI:IsClosed (S:Set A):=(Algebra.adjoin ℂ ({z}:Set A)).isClosed_topologicalClosure
  let Q:A→L[ℂ](A ⧸ S):=S.mkQL
  let F:ℂ→A ⧸ S:=Q∘resolvent z
  have hAnalytic:AnalyticOnNhd ℂ F U:=by
    intro a ha
    have hLin:AnalyticAt ℂ (fun a:ℂ=>algebraMap ℂ A a-z) a:=by
      have ha':AnalyticAt ℂ (fun a:ℂ=>a•(1:A)) a:=analyticAt_id.smul analyticAt_const
      simpa only[Algebra.smul_def,mul_one] using! ha'.sub (analyticAt_const (v:=z))
    have hInv:AnalyticAt ℂ Ring.inverse (algebraMap ℂ A a-z):=
      analyticOnNhd_inverse _ (hUnit a ha)
    have hComp : AnalyticAt ℂ (resolvent z) a := hInv.comp (f := fun w : ℂ => algebraMap ℂ A w - z) hLin
    exact (Q.analyticAt _).comp (f := resolvent z) hComp
  have hFarEv:∀ᶠ a in 𝓝 a₀,‖z‖<‖a‖:=continuous_norm.continuousAt.eventually (Ioi_mem_nhds hFar)
  have hEvt:F=ᶠ[𝓝 a₀]0:=by
    filter_upwards[hFarEv,hU.mem_nhds ha₀] with a ha hA
    change S.mkQL (resolvent z a)=0
    rw[Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact actual_far_resolvent_mem ha (hUnit a hA)
  have hAll:=hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ha₀ hEvt
  intro a ha
  have h:=hAll ha
  change S.mkQL (resolvent z a)=0 at h
  rwa[Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
end Abstract

section Physical
variable {K:Set ℂ}[CompactSpace K]

def coord:BoundedContinuousFunction K ℂ:=BoundedContinuousFunction.mkOfCompact
    ⟨fun z:K=>(z:ℂ),continuous_subtype_val⟩

/-- A literal off-compact Cauchy kernel is the Banach inverse of the
coordinate difference. The compactness class supplies boundedness. -/
theorem actual_coordinate_resolvent_unit {a:ℂ}(ha:a∉K):
    IsUnit (algebraMap ℂ (BoundedContinuousFunction K ℂ) a-(coord (K:=K))):=by
  let z:=coord (K:=K)
  let r:BoundedContinuousFunction K ℂ:=BoundedContinuousFunction.mkOfCompact
    ⟨fun w:K=>(a-(w:ℂ))⁻¹,(continuous_const.sub continuous_subtype_val).inv₀
      (fun w=>sub_ne_zero.2 (fun he=>ha (by change a = (w:ℂ) at he; rw [he]; exact w.2)))⟩
  have he:(algebraMap ℂ (BoundedContinuousFunction K ℂ) a-z)*r=1:=by
    ext w
    change (a-(w:ℂ))*(a-(w:ℂ))⁻¹=1
    exact mul_inv_cancel₀ (sub_ne_zero.2 (fun h=>ha (h.symm ▸ w.2)))
  exact ⟨⟨_,r,he,by rw[mul_comm];exact he⟩,rfl⟩

theorem actual_coordinate_resolvent_apply {a:ℂ}(ha:a∉K)(w:K):
    resolvent (coord (K:=K)) a w=(a-(w:ℂ))⁻¹:=by
  have he:=Ring.mul_inverse_cancel _ (actual_coordinate_resolvent_unit (K:=K) ha)
  have h:=congrArg (fun f:BoundedContinuousFunction K ℂ=>f w) he
  change (a-(w:ℂ))*resolvent (coord (K:=K)) a w=1 at h
  have hne : a - (w : ℂ) ≠ 0 := sub_ne_zero.2 (fun e => ha (by rw [e]; exact w.2))
  apply mul_left_cancel₀ hne
  rw [h, mul_inv_cancel₀ hne]

/-- Actual all-pole polynomial-closure theorem on any compact full
physical K. No bound on shape or Jordan regularity of K is assumed. -/
theorem actual_all_off_compact_poles_in_poly_closure (hK:IsClosed K)(hConn:IsPreconnected Kᶜ):
    ∀a∉K,resolvent (coord (K:=K)) a∈polyClosure (coord (K:=K)):=by
  let z:=coord (K:=K)
  let a₀:ℂ:=((‖z‖+1:ℝ):ℂ)
  have haNorm:‖a₀‖=‖z‖+1:=by simp only[a₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤‖z‖+1)]
  have hFar:‖z‖<‖a₀‖:=by rw[haNorm];linarith
  have ha₀:a₀∉K:=by
    intro h
    have hN:=z.norm_coe_le_norm ⟨a₀,h⟩
    change ‖a₀‖≤‖z‖ at hN
    exact (not_lt_of_ge hN) hFar
  exact actual_connected_resolvent_mem hK.isOpen_compl hConn
    (fun a ha=>actual_coordinate_resolvent_unit ha) ha₀ hFar
end Physical

end GeneralMultibrot.ActualPrimitiveRungePoleClosure
