/- The actual marked frontier contour pulls back to finitely many
genuine differentiable real curves (no artificial or abstract lifted
island). Continuous covering lift over ℝ is unique, and the true
iterate inverse function theorem supplies differentiability at every
point. All preimage-fibers of the contour are exhausted. -/
module
public import GeneralMultibrot.PrimitiveActualRegularCover
public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.ActualPrimitiveClosedMarkedTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PullbackTailPersistence
namespace GeneralMultibrot.ActualPrimitiveContourLifts
set_option maxHeartbeats 3000000

/-- The true complete finite inverse sheet enumeration of any
noncritical differentiable physical contour. The index size is the
actual finite fiber at its chosen parameter, not a stipulated degree. -/
theorem actual_full_contour_lifts {d n:ℕ}(hd:2≤d)(c:ℂ)
    (C:ℝ→ℂ)(hC:∀t,DifferentiableAt ℝ C t)
    (hAvoid:∀t,C t∉criticalValueSet d c n):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀ i t,DifferentiableAt ℝ (Q i) t)∧
      (∀ i t,(criticalIter d c)^[n] (Q i t)=C t)∧
      (∀ t z,(criticalIter d c)^[n] z=C t→∃i,Q i t=z):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=regularTarget (d:=d) c n (univ:Set ℂ)
  let V:=regularSource (d:=d) c n (univ:Set ℂ)
  let π:=regularProjection (d:=d) c n (univ:Set ℂ)
  let S:={z:ℂ|F z=C 0}
  have hFin:S.Finite:=finite_actual_iterate_fiber hd c (C 0) n
  haveI:Finite S:=hFin.to_subtype
  letI:Fintype S:=Fintype.ofFinite S
  have hCc:Continuous C:=continuous_iff_continuousAt.2 fun t=>(hC t).continuousAt
  let f:C(ℝ,U):=⟨fun t=>⟨C t,mem_univ _,hAvoid t⟩,hCc.subtype_mk _⟩
  let x:S→V:=fun s=>⟨s.val,mem_univ _,by change F s.val ∉ criticalValueSet d c n;rw [s.property];exact hAvoid 0⟩
  have hx(s:S):π (x s)=f 0:=Subtype.ext s.property
  have hCov:=actual_regular_projection_covering hd c n (univ:Set ℂ)
  have hEx (s:S) : ∃! L : C(ℝ,V), L 0 = x s ∧ π ∘ L = f := hCov.existsUnique_continuousMap_lifts f 0 (x s) (hx s)
  let L:S→C(ℝ,V):=fun s=>Classical.choose (hEx s)
  have hL(s:S):L s 0=x s ∧ π ∘ L s = f := (Classical.choose_spec (hEx s)).1
  let q:S→ℝ→ℂ:=fun s t=>L s t
  have hq(s:S)(t:ℝ):F (q s t)=C t:=congrArg Subtype.val (congrFun (hL s).2 t)
  have hQc(s:S):Continuous (q s):=continuous_subtype_val.comp (L s).continuous
  have hQdiff(s:S)(t:ℝ):DifferentiableAt ℝ (q s) t:=by
    have hReg:=iterate_deriv_ne_zero hd c n (show F (q s t)∉criticalValueSet d c n by rw [hq];exact hAvoid t)
    have hs:=((iterate_holo d c n).analyticAt (q s t)).hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
    let e:=hs.toOpenPartialHomeomorph F
    have hsE:q s t∈e.source:=hs.mem_toOpenPartialHomeomorph_source
    have hId:DifferentiableAt ℂ e.symm (C t):=by
      rw [←hq s t]
      exact hs.to_localInverse.differentiableAt
    have hComp:DifferentiableAt ℝ (e.symm∘C) t:=(hId.restrictScalars ℝ).comp t (hC t)
    have hEv:∀ᶠ v in 𝓝 t,q s v∈e.source:=(hQc s).continuousAt.eventually (e.open_source.mem_nhds hsE)
    have hEq:(e.symm∘C)=ᶠ[𝓝 t]q s:=by
      filter_upwards [hEv] with v hv
      change e.symm (C v)=q s v
      rw [←hq s v]
      exact e.left_inv hv
    exact hComp.congr_of_eventuallyEq hEq.symm
  have hAll(t:ℝ)(z:ℂ)(hz:F z=C t):∃s:S,q s t=z:=by
    let zV:V:=⟨z,mem_univ _,by change F z ∉ criticalValueSet d c n;rw [hz];exact hAvoid t⟩
    obtain ⟨A,⟨hAt,hA⟩,_⟩:=hCov.existsUnique_continuousMap_lifts f t zV (Subtype.ext hz)
    let s:S:=⟨A 0,congrArg Subtype.val (congrFun hA 0)⟩
    have hAs:A 0=x s:=Subtype.ext rfl
    have hEq:A=L s:=(Classical.choose_spec (hEx s)).2 A ⟨hAs,hA⟩
    exact ⟨s,congrArg Subtype.val ((congrArg (fun B:C(ℝ,V)=>B t) hEq).symm.trans hAt)⟩
  let e:=Fintype.equivFin S
  refine ⟨Fintype.card S,fun i=>q (e.symm i),fun i=>hQdiff _,fun i=>hq _,?_⟩
  intro t z hz
  obtain ⟨s,hs⟩:=hAll t z hz
  exact ⟨e s,by simpa using hs⟩

end GeneralMultibrot.ActualPrimitiveContourLifts
