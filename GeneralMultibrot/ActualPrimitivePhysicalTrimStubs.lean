/- Exact inverse of the physical outer radial stub. It is the literal
original punctured disk radius before the compact-core collapse.
This ensures the inverse path stays near the actual G, not a chosen
fictitious source boundary point. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualPrimitiveRadialPointExpansion
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
namespace GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame
set_option maxHeartbeats 3500000
variable {n:ℕ}{V:Set ℂ}(F:Frame (n:=n) V)
def radialPoint(i:Fin n)(x:ℂ)(t:ℝ):ℂ:=F.A i ((t:ℂ)*(F.A i).symm x)
theorem radialPoint_cont(i:Fin n)(x:ℂ):Continuous (F.radialPoint i x):=by unfold radialPoint;fun_prop
theorem radialPoint_zero(i:Fin n)(x:ℂ):F.radialPoint i x 0=F.mark i:=by simp [radialPoint,mark]
theorem radialPoint_norm(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1){t:ℝ}(ht:0≤t):
    ‖(F.A i).symm (F.radialPoint i x t)‖=t:=by
  simp [radialPoint,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,hx]
theorem radialPoint_hole(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1){t:ℝ}(ht:t∈Icc (0:ℝ) 1):F.radialPoint i x t∈F.hole i:=
  (F.hole_mem i _).2 ((F.radialPoint_norm i x hx ht.1).symm ▸ ht.2)
theorem radialPoint_punct(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1){t:ℝ}(ht:t∈Ioc (0:ℝ) 1):F.radialPoint i x t∈F.punct:=by
  have hIn:=F.hole_sub_host i (F.radialPoint_hole i x hx ⟨ht.1.le,ht.2⟩)
  refine ⟨F.host_sub i hIn,?_⟩
  rintro ⟨j,hj⟩
  by_cases he:j=i
  · subst j
    have hN:=congrArg (fun z=>‖(F.A i).symm z‖) hj
    rw [F.radialPoint_norm i x hx ht.1.le,mark,(F.A i).symm_apply_apply,norm_zero] at hN
    exact ht.1.ne' hN.symm
  · exact disjoint_left.1 (F.host_disj he) (F.mark_host j) (hj.symm ▸ hIn)
theorem expand_radialPoint(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(t:unitInterval)(ht:0<(t:ℝ)):
    F.expand 1 (F.radialPoint i x t)=F.stub i x t:=by
  have hIn:=F.hole_sub_host i (F.radialPoint_hole i x hx t.property)
  rw [F.expand_on i 1 hIn,locPush]
  change F.A i (push (F.R i) 1 ((F.A i).symm (F.radialPoint i x t)))=F.A i (((1+(t:ℝ)*(1-1/F.R i):ℝ):ℂ)*(F.A i).symm x)
  congr 1
  have he:(F.A i).symm (F.radialPoint i x t)=((t:ℝ):ℂ)*(F.A i).symm x:=by simp [radialPoint]
  rw [push,F.radialPoint_norm i x hx ht.le,newR_inner _ (F.pos i) (t.property.2.trans (F.pos i).le),he,←mul_assoc,←Complex.ofReal_mul]
  congr 1
  field_simp [ht.ne', (zero_lt_one.trans (F.pos i)).ne'] <;> ring

theorem contract_stub(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(t:unitInterval)(ht:0<(t:ℝ)):
    F.contract (F.stub i x t)=F.radialPoint i x t:=by
  rw [←F.expand_radialPoint i x hx t ht,F.contract_expand (F.radialPoint_punct i x hx ⟨ht,t.property.2⟩)]
end GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame
namespace GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.TrimFrame
open GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
variable {n:ℕ}{W G:Fin n→Set ℂ}{V:Set ℂ}(D:TrimFrame W G V)
theorem inverse_stub_map(i:Fin n)(x:ℂ)(hx:‖(D.F.A i).symm x‖=1)(t:unitInterval)(ht:0<(t:ℝ)):
    D.C.map (D.T.symm ⟨D.F.stub i x t,D.F.stub_thin i x hx t ht⟩)=D.F.radialPoint i x t:=by
  rw [D.T_inv_map,D.F.contract_stub i x hx t ht]
theorem inverse_stub_in(i:Fin n)(x:ℂ)(hx:‖(D.F.A i).symm x‖=1)(t:unitInterval)(ht:0<(t:ℝ)):
    (D.T.symm ⟨D.F.stub i x t,D.F.stub_thin i x hx t ht⟩:ℂ)∈closure (W i)\G i:=by
  refine ⟨(D.map_closure_iff i _).1 ?_,fun h=>(D.T.symm ⟨_,D.F.stub_thin i x hx t ht⟩).property.2 (mem_iUnion.2 ⟨i,h⟩)⟩
  rw [D.inverse_stub_map i x hx t ht,←D.hole_eq]
  exact D.F.radialPoint_hole i x hx t.property

theorem inverse_stub_low(i:Fin n)(x:ℂ)(hx:‖(D.F.A i).symm x‖=1)(O:Set ℂ)(hO:IsOpen O)(hGO:G i⊆O):
    ∃δ>0,∀t:unitInterval,0<(t:ℝ)→(t:ℝ)<δ→∀ht:0<(t:ℝ),
      (D.T.symm ⟨D.F.stub i x t,D.F.stub_thin i x hx t ht⟩:ℂ)∈O:=by
  obtain ⟨U,hU,hMark,hMap⟩:=D.actual_inverse_near i O hO hGO
  have h0:D.F.radialPoint i x 0∈U:=by rw [D.F.radialPoint_zero];exact hMark
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.1 ((hU.preimage (D.F.radialPoint_cont i x)).mem_nhds h0)
  refine ⟨δ,hδ,fun t ht htd ht'=>hMap _ ?_⟩
  rw [D.inverse_stub_map i x hx t ht']
  apply hBall
  change dist (t:ℝ) (0:ℝ)<δ
  rwa [Real.dist_eq,sub_zero,abs_of_pos ht]
end GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.TrimFrame
#print axioms GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.TrimFrame.inverse_stub_low
#print axioms GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.TrimFrame.inverse_stub_in
