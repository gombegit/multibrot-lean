/- Recovery reconstruction from the checked actual primitive contour
lift proof, with the literal sewn projection and regular cover. -/
module
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.ActualPrimitiveContourLifts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.ActualFilledFineObstacles
namespace GeneralMultibrot.ActualALSewnContourLifts
set_option maxHeartbeats 3000000

theorem actual_sewn_contour_lifts {d t e:ℕ}{c:ℂ}
    {Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
    (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    (C:ℝ→ℂ)(hC:∀t,DifferentiableAt ℝ C t)
    (hAvoid:∀t,C t∈target R):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀i t,DifferentiableAt ℝ (Q i) t)∧
      (∀i t,Q i t∈A.D∧R.G (Q i t)=C t)∧
      ∀t z,z∈A.D→R.G z=C t→∃i,Q i t=z:=by
  let U:=target R
  let V:=source R
  let π:=proj R
  let f:C(ℝ,U):=⟨fun t=>⟨C t,hAvoid t⟩,(continuous_iff_continuousAt.2 fun t=>(hC t).continuousAt).subtype_mk _⟩
  let S:=(π ⁻¹' {f 0})
  letI:Finite S:=(D.fiberFinite (f 0)).to_subtype
  letI:Fintype S:=Fintype.ofFinite S
  have hEx (s:S) : ∃! L : C(ℝ,V), L 0 = s.val ∧ π ∘ L = f :=
    D.cover.existsUnique_continuousMap_lifts f 0 s.val s.property
  let L:S→C(ℝ,V):=fun s=>Classical.choose (hEx s)
  have hL (s:S) : L s 0 = s.val ∧ (π ∘ (L s : ℝ → V)) = (f : ℝ → U) :=(Classical.choose_spec (hEx s)).1
  let q:S→ℝ→ℂ:=fun s t=>(L s t).val
  have hq(s:S)(t:ℝ):R.G (q s t)=C t:=congrArg Subtype.val (congrFun (hL s).2 t)
  have hqD(s:S)(t:ℝ):q s t∈A.D:=(L s t).property.1
  have hQc(s:S):Continuous (q s):=continuous_subtype_val.comp (L s).continuous
  have hExact:B.D∩B.Q ⁻¹'criticalValueSet d c t=punctures R:=
    exact_fine_obstacle_in_filled_chart B.CD B.HC (fun z hz=>B.QH (B.KV hz)) B.exterior hCV
  have hQdiff(s:S)(u:ℝ):DifferentiableAt ℝ (q s) u:=by
    have hAvoid':B.Q (R.G (q s u))∉criticalValueSet d c t:=by
      intro h
      have hMem:R.G (q s u)∈B.D∩B.Q⁻¹'criticalValueSet d c t:=⟨R.maps (hqD s u),h⟩
      rw[hExact,hq s u] at hMem
      exact (hAvoid u).2 hMem
    have hReg:=noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff R.diff R.maps A.Qregular R.rel (hqD s u) hAvoid'
    have hs:=((R.diff.analyticOnNhd A.Dopen) _ (hqD s u)).hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
    let E:=hs.toOpenPartialHomeomorph R.G
    have hE:q s u∈E.source:=hs.mem_toOpenPartialHomeomorph_source
    have hId:DifferentiableAt ℂ E.symm (C u):=by
      rw[←hq s u];exact hs.to_localInverse.differentiableAt
    have hComp:DifferentiableAt ℝ (E.symm∘C) u:=(hId.restrictScalars ℝ).comp u (hC u)
    have hEv:∀ᶠ v in 𝓝 u,q s v∈E.source:=(hQc s).continuousAt.eventually (E.open_source.mem_nhds hE)
    have hEq:(E.symm∘C)=ᶠ[𝓝 u]q s:=by
      filter_upwards[hEv] with v hv
      change E.symm (C v)=q s v
      rw[←hq s v];exact E.left_inv hv
    exact hComp.congr_of_eventuallyEq hEq.symm
  have hAll(u:ℝ)(z:ℂ)(hz:z∈A.D)(he:R.G z=C u):∃s:S,q s u=z:=by
    have hzT:R.G z∈target R:=by rw[he];exact hAvoid u
    let zV:V:=⟨z,hz,hzT⟩
    obtain ⟨L',⟨hLt,hL'⟩,_⟩:=D.cover.existsUnique_continuousMap_lifts f u zV (Subtype.ext he)
    let s:S:=⟨L' 0,congrFun hL' 0⟩
    have hEq:L'=L s:=(Classical.choose_spec (hEx s)).2 L' ⟨rfl,hL'⟩
    exact ⟨s,congrArg Subtype.val ((congrArg (fun H:C(ℝ,V)=>H u) hEq).symm.trans hLt)⟩
  let E:=Fintype.equivFin S
  refine ⟨Fintype.card S,fun i=>q (E.symm i),fun i=>hQdiff _,fun i u=>⟨hqD _ u,hq _ u⟩,?_⟩
  intro u z hz he
  obtain ⟨s,hs⟩:=hAll u z hz he
  exact ⟨E s,by simpa using hs⟩

end GeneralMultibrot.ActualALSewnContourLifts
