/- Recovery reconstruction: actual exact escape contact endpoints.
This lemma keeps the genuine boundary contacts of the physical
trace, before any proper-class pruning or measurable registry. -/
module
public import GeneralMultibrot.ActualPrimitiveEscapeTrim
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualALEscapeTrimBounds
set_option maxHeartbeats 2300000
variable {X Isl:Type}[TopologicalSpace X]
theorem actual_escape_trim_bounds (A:Arch X Isl){γ:ℝ→X}
    (hc:ContinuousOn γ (Ioo 0 1))(P:Finset Isl)(J:Isl)(hJP:J∉P)
    {l r:ℝ}(hl:l∈Ioo 0 1)(hr:r∈Ioo 0 1)(hlr:l<r)
    (hStart:∃I∈P,γ l∈A.isle I)(hEnd:γ r∈A.isle J):
    ∃a b:ℝ,∃I∈P,l≤a∧a<b∧b≤r∧
      γ a∈A.isle I∧γ a∉A.intr I∧γ b∈A.isle J∧γ b∉A.intr J∧
      (∀y∈Ioo a b,∀K∈P,γ y∉A.isle K)∧
      (∀y∈Icc l b,γ y∈A.isle J→y=b):=by
  classical
  let K:=⋃I∈P,A.isle I
  have hK:IsClosed K:=isClosed_biUnion_finset fun I hI=>A.closed I
  have hlK:γ l∈K:=by obtain ⟨I,hI,hlI⟩:=hStart;exact mem_iUnion₂.2 ⟨I,hI,hlI⟩
  have hDis:Disjoint K (A.isle J):=disjoint_left.2 (by
    intro x hx hxJ
    obtain ⟨I,hI,hxI⟩:=mem_iUnion₂.1 hx
    exact hJP ((A.disj I J x hxI hxJ) ▸ hI))
  have hSub:Icc l r⊆Ioo 0 1:=fun z hz=>⟨hl.1.trans_le hz.1,hz.2.trans_lt hr.2⟩
  let S:=Icc l r∩γ ⁻¹' A.isle J
  have hSc:IsCompact S:=isCompact_Icc.of_isClosed_subset
    ((hc.mono hSub).preimage_isClosed_of_isClosed isClosed_Icc (A.closed J)) inter_subset_left
  obtain ⟨b,hb,hMin⟩:=hSc.exists_isLeast ⟨r,⟨hlr.le,le_rfl⟩,hEnd⟩
  have hlb:l<b:=lt_of_le_of_ne hb.1.1 (fun he=>disjoint_left.1 hDis hlK (he.symm ▸ hb.2))
  have hbr:b≤r:=hb.1.2
  have hMinJ:∀y∈Icc l b,γ y∈A.isle J→y=b:=by
    intro y hy hJ
    exact le_antisymm hy.2 (hMin ⟨⟨hy.1,hy.2.trans hbr⟩,hJ⟩)
  let T:=Icc l b∩γ ⁻¹' K
  have hTc:IsCompact T:=isCompact_Icc.of_isClosed_subset
    ((hc.mono (show Icc l b⊆Ioo 0 1 from fun y hy=>hSub ⟨hy.1,hy.2.trans hbr⟩)).preimage_isClosed_of_isClosed isClosed_Icc hK) inter_subset_left
  obtain ⟨a,ha,hMax⟩:=hTc.exists_isGreatest ⟨l,⟨le_rfl,hlb.le⟩,hlK⟩
  have hab:a<b:=lt_of_le_of_ne ha.1.2 (fun he=>disjoint_left.1 hDis (he ▸ ha.2) hb.2)
  have hla:l≤a:=ha.1.1
  obtain ⟨I,hI,haI⟩:=mem_iUnion₂.1 ha.2
  have hNoPrim:∀ y∈Ioo a b,∀ R∈P,γ y∉A.isle R:=by
    intro y hy R hR hMem
    exact (not_le_of_gt hy.1) (hMax ⟨⟨hla.trans hy.1.le,hy.2.le⟩,mem_iUnion₂.2 ⟨R,hR,hMem⟩⟩)
  have haB:a∈Ioo 0 1:=hSub ⟨hla,hab.le.trans hbr⟩
  have hbB:b∈Ioo 0 1:=hSub hb.1
  have hAFr:γ a∉A.intr I:=by
    intro hInt
    have hN:γ ⁻¹' A.intr I∈𝓝 a:=
      (hc.continuousAt (isOpen_Ioo.mem_nhds haB)).preimage_mem_nhds ((A.io I).mem_nhds hInt)
    obtain ⟨ε,hε,hεsub⟩:=Metric.mem_nhds_iff.1 hN
    let y:=a+min ε (b-a)/2
    have hPos:0<min ε (b-a):=lt_min hε (sub_pos.2 hab)
    have hy:y∈Ioo a b:=by dsimp [y];constructor <;> linarith [min_le_right ε (b-a)]
    have hyB:y∈ball a ε:=by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hy.1)]
      dsimp [y];linarith [min_le_left ε (b-a)]
    exact hNoPrim y hy I hI (A.sub I (hεsub hyB))
  have hBFr:γ b∉A.intr J:=by
    intro hInt
    have hN:γ ⁻¹' A.intr J∈𝓝 b:=
      (hc.continuousAt (isOpen_Ioo.mem_nhds hbB)).preimage_mem_nhds ((A.io J).mem_nhds hInt)
    obtain ⟨ε,hε,hεsub⟩:=Metric.mem_nhds_iff.1 hN
    let y:=b-min ε (b-l)/2
    have hPos:0<min ε (b-l):=lt_min hε (sub_pos.2 hlb)
    have hy:y∈Ioo l b:=by dsimp [y];constructor <;> linarith [min_le_right ε (b-l)]
    have hyB:y∈ball b ε:=by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.2 hy.2)]
      dsimp [y];linarith [min_le_left ε (b-l)]
    exact hy.2.ne (hMinJ y ⟨hy.1.le,hy.2.le⟩ (A.sub J (hεsub hyB)))
  exact ⟨a,b,I,hI,hla,hab,hbr,haI,hAFr,hb.2,hBFr,hNoPrim,hMinJ⟩

/-- Local continuity on the actual maximal-lift window is enough;
constant clamping is used only to transfer continuity, never to
count new boundary contacts. -/
theorem actual_escape_trim_bounds_local (A:Arch X Isl){γ:ℝ→X}{l r:ℝ}
    (hc:ContinuousOn γ (Icc l r))(P:Finset Isl)(J:Isl)(hJP:J∉P)
    (hl:l∈Ioo 0 1)(hr:r∈Ioo 0 1)(hlr:l<r)
    (hStart:∃I∈P,γ l∈A.isle I)(hEnd:γ r∈A.isle J):
    ∃a b:ℝ,∃I∈P,l≤a∧a<b∧b≤r∧
      γ a∈A.isle I∧γ a∉A.intr I∧γ b∈A.isle J∧γ b∉A.intr J∧
      (∀y∈Ioo a b,∀K∈P,γ y∉A.isle K)∧
      (∀y∈Icc l b,γ y∈A.isle J→y=b):=by
  let v:ℝ→ℝ:=fun t=>max l (min r t)
  have hv:Continuous v:=by unfold v;fun_prop
  have hvMap:MapsTo v univ (Icc l r):=fun t ht=>⟨le_max_left _ _,max_le hlr.le (min_le_left _ _)⟩
  have hC:Continuous (γ∘v):=hc.comp_continuous hv (fun t=>hvMap (mem_univ t))
  have hEq(t:ℝ)(ht:t∈Icc l r):v t=t:=by dsimp[v];rw[min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨I,hI,hL⟩:=hStart
  obtain ⟨a,b,J₀,hJ₀,hla,hab,hbr,ha,hna,hb,hnb,hNo,hFirst⟩:=
    actual_escape_trim_bounds A hC.continuousOn P J hJP hl hr hlr
      ⟨I,hI,by change γ (v l)∈_;rw[hEq l ⟨le_rfl,hlr.le⟩];exact hL⟩
      (by change γ (v r)∈_;rw[hEq r ⟨hlr.le,le_rfl⟩];exact hEnd)
  have haEq:v a=a:=hEq _ ⟨hla,hab.le.trans hbr⟩
  have hbEq:v b=b:=hEq _ ⟨hla.trans hab.le,hbr⟩
  refine ⟨a,b,J₀,hJ₀,hla,hab,hbr,?_,?_,?_,?_,?_,?_⟩
  · simpa only[comp_apply,haEq] using ha
  · simpa only[comp_apply,haEq] using hna
  · simpa only[comp_apply,hbEq] using hb
  · simpa only[comp_apply,hbEq] using hnb
  · intro y hy K hK
    simpa only[comp_apply,hEq y ⟨hla.trans hy.1.le,hy.2.le.trans hbr⟩] using hNo y hy K hK
  · intro y hy hY
    apply hFirst y hy
    simpa only[comp_apply,hEq y ⟨hy.1,hy.2.trans hbr⟩] using hY
end GeneralMultibrot.ActualALEscapeTrimBounds
