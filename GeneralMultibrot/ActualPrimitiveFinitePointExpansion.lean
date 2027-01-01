/- The finite physical expansion is jointly continuous over the true
punctured source, has a continuous inverse on the true thin source,
and is a homeomorphism at final time. Finite closed gluing uses only
actual disjoint larger physical Jordan charts. -/
module
public import GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
public import GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualPrimitiveRadialPointExpansion
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse (actual_continuousOn_finite_closed_union)
namespace GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame
set_option maxHeartbeats 3500000
variable {n:ℕ}{V:Set ℂ}(F:Frame (n:=n) V)
theorem expand_joint_cont:Continuous (fun q:unitInterval×↥F.punct=>F.expand q.1 q.2):=by
  let X:=unitInterval×↥F.punct
  let A:Fin n→Set X:=fun i=>{q|(q.2:ℂ)∈F.big i}
  let B:Set X:={q|(q.2:ℂ)∉F.allHost}
  have hA(i:Fin n):IsClosed (A i):=(F.closed_big i).preimage (continuous_subtype_val.comp continuous_snd)
  have hU:IsOpen F.allHost:=isOpen_iUnion F.open_host
  have hB:IsClosed B:=hU.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  let f:X→ℂ:=fun q=>F.expand q.1 q.2
  have hF:∀i,ContinuousOn f (A i):=by
    intro i
    let q:X→ℝ × ℂ:=fun z=>(z.1,(F.A i).symm z.2)
    have hc:Continuous q:=(continuous_subtype_val.comp continuous_fst).prodMk ((F.A i).symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have hm:MapsTo q univ (univ×ˢ ({0}ᶜ:Set ℂ)):=fun z _=>⟨mem_univ _,F.punct_ne i z.2.property⟩
    have hLoc:Continuous (fun z:X=>F.locPush i z.1 z.2):=(F.A i).continuous.comp
      (continuousOn_univ.1 ((push_joint_cont (F.R i)).comp hc.continuousOn hm))
    exact hLoc.continuousOn.congr (fun q hq=>F.expand_big i q.1 hq)
  have hFb:ContinuousOn f B:=(continuous_subtype_val.comp continuous_snd).continuousOn.congr (fun z hz=>F.expand_off z.1 hz)
  have hCover:(⋃i,A i)∪B=univ:=by
    ext q;constructor
    · intro _;trivial
    · intro _
      by_cases h:(q.2:ℂ)∈F.allHost
      · obtain ⟨i,hi⟩:=mem_iUnion.1 h;exact Or.inl (mem_iUnion.2 ⟨i,F.host_sub_big i hi⟩)
      · exact Or.inr h
  apply continuousOn_univ.1
  rw [←hCover]
  exact ContinuousOn.union_of_isClosed (actual_continuousOn_finite_closed_union A hA hF) hFb (isClosed_iUnion_of_finite hA) hB

theorem contract_cont:Continuous (fun z:↥F.thin=>F.contract z):=by
  let X:=↥F.thin
  let A:Fin n→Set X:=fun i=>{z|(z:ℂ)∈F.big i}
  let B:Set X:={z|(z:ℂ)∉F.allHost}
  have hA(i:Fin n):IsClosed (A i):=(F.closed_big i).preimage continuous_subtype_val
  have hU:IsOpen F.allHost:=isOpen_iUnion F.open_host
  have hB:IsClosed B:=hU.isClosed_compl.preimage continuous_subtype_val
  let f:X→ℂ:=fun z=>F.contract z
  have hF:∀i,ContinuousOn f (A i):=by
    intro i
    have hLoc:Continuous (fun z:X=>F.locPull i z):=(F.A i).continuous.comp
      ((pull_cont (F.R i)).comp_continuous ((F.A i).symm.continuous.comp continuous_subtype_val)
        (fun z=>F.thin_norm i z.property))
    exact hLoc.continuousOn.congr (fun z hz=>F.contract_big i hz)
  have hFb:ContinuousOn f B:=continuous_subtype_val.continuousOn.congr (fun z hz=>F.contract_off hz)
  have hCover:(⋃i,A i)∪B=univ:=by
    ext z;constructor
    · intro _;trivial
    · intro _
      by_cases h:(z:ℂ)∈F.allHost
      · obtain ⟨i,hi⟩:=mem_iUnion.1 h;exact Or.inl (mem_iUnion.2 ⟨i,F.host_sub_big i hi⟩)
      · exact Or.inr h
  apply continuousOn_univ.1
  rw [←hCover]
  exact ContinuousOn.union_of_isClosed (actual_continuousOn_finite_closed_union A hA hF) hFb (isClosed_iUnion_of_finite hA) hB

def finalHomeo:↥F.punct≃ₜ↥F.thin where
  toFun z:=⟨F.expand 1 z,F.expand_one_thin z.property⟩
  invFun z:=⟨F.contract z,F.contract_punct z.property⟩
  left_inv z:=Subtype.ext (F.contract_expand z.property)
  right_inv z:=Subtype.ext (F.expand_contract z.property)
  continuous_toFun:=(F.expand_joint_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun:=F.contract_cont.subtype_mk _

/-- Literal physical radial stub in the SAME larger Jordan chart. The
coordinate of the original boundary point remains fixed at all times. -/
def stub(i:Fin n)(x:ℂ):C(unitInterval,ℂ):=⟨fun t=>F.A i (((1+(t:ℝ)*(1-1/F.R i):ℝ):ℂ)*(F.A i).symm x),by fun_prop⟩
theorem stub_zero(i:Fin n)(x:ℂ):F.stub i x 0=x:=by simp [stub]
theorem expand_boundary(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(s:unitInterval):F.expand s x=F.stub i x s:=by
  have hIn:x∈F.host i:=(F.host_mem i x).2 (hx.symm ▸ F.pos i)
  rw [F.expand_on i s hIn,locPush]
  change F.A i (push (F.R i) s ((F.A i).symm x))=F.A i (((1+(s:ℝ)*(1-1/F.R i):ℝ):ℂ)*(F.A i).symm x)
  congr 1
  have hp:0≤1-1/F.R i:=sub_nonneg.2 ((div_le_one (zero_lt_one.trans (F.pos i))).2 (F.pos i).le)
  rw [push,hx,newR,max_eq_right hp,div_one]
theorem stub_norm(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(s:unitInterval):‖(F.A i).symm (F.stub i x s)‖=newR (F.R i) s 1:=by
  have hn:0≤newR (F.R i) (s:ℝ) 1:=zero_le_one.trans (newR_ge _ s.property.1)
  have he:1+(s:ℝ)*(1-1/F.R i)=newR (F.R i) (s:ℝ) 1:=by
    rw [newR,max_eq_right (sub_nonneg.2 ((div_le_one (zero_lt_one.trans (F.pos i))).2 (F.pos i).le))]
  change ‖(F.A i).symm (F.A i (((1+(s:ℝ)*(1-1/F.R i):ℝ):ℂ)*(F.A i).symm x))‖=_
  rw [(F.A i).symm_apply_apply,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,hx,mul_one]
theorem stub_inside(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(s:unitInterval):F.stub i x s∈F.host i:=by
  rw [F.host_mem,F.stub_norm i x hx]
  exact (newR_inside_iff _ (F.pos i) s.property.2).2 (F.pos i)
theorem stub_thin(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(s:unitInterval)(hs:0<(s:ℝ)):F.stub i x s∈F.thin:=by
  have hIn:=F.stub_inside i x hx s
  refine ⟨F.host_sub i hIn,?_⟩
  intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h
  by_cases hji:j=i
  · subst j
    rw [F.hole_mem,F.stub_norm i x hx,newR,max_eq_right (sub_nonneg.2 ((div_le_one (zero_lt_one.trans (F.pos i))).2 (F.pos i).le))] at hj
    have hPos:0<1-1/F.R i:=sub_pos.2 ((div_lt_one (zero_lt_one.trans (F.pos i))).2 (F.pos i))
    linarith [mul_pos hs hPos]
  · exact disjoint_left.1 (F.host_disj hji) (F.hole_sub_host j hj) hIn
end GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame
#print axioms GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame.finalHomeo
#print axioms GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame.stub_thin
