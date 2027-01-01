/- Genuine escaping physical leaf trim: first outer-island contact,
last preceding primary-island contact. The full finite contact
decomposition retains an ordered literal subpath and no intervening
primary visit. This is the geometric trim before deleting
homotopically trivial gaps; it does not claim a final Seg class. -/
module
public import GeneralMultibrot.ActualFiniteContactWalkPassages
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualFiniteContactWalkPassages
namespace GeneralMultibrot.ActualPrimitiveEscapeTrim
set_option maxHeartbeats 2500000

variable {X Isl:Type}[TopologicalSpace X]
theorem actual_escape_trim_walk (A:Arch X Isl){γ:ℝ→X}
    (hc:ContinuousOn γ (Ioo 0 1))(hW:MapsTo γ (Ioo 0 1) A.W)
    (hFinite:{y∈Ioo (0:ℝ) 1|∃J,γ y∈A.isle J∧γ y∉A.intr J}.Finite)
    (P:Finset Isl)(J:Isl)(hJP:J∉P)
    {l r:ℝ}(hl:l∈Ioo 0 1)(hr:r∈Ioo 0 1)(hlr:l<r)
    (hStart:∃I∈P,γ l∈A.isle I)(hEnd:γ r∈A.isle J):
    ∃a b:ℝ,∃I∈P,∃m:ℕ,∃v:ℕ→Option Isl,∃c d:ℕ→ℝ,
      l≤a∧a<b∧b≤r∧Wk A v m γ c d∧c 0=a∧d (m-1)=b∧v 0=some I∧v m=some J∧
      (∀y∈Ioo a b,∀R∈P,γ y∉A.isle R)∧
      (∀y∈Icc l b,γ y∈A.isle J→y=b)∧
      (∀n,n+1<m→∃R,v (n+1)=some R∧MapsTo γ (Icc (d n) (c (n+1))) (A.isle R)):=by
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
  have hLbSub:Icc l b⊆Ioo (0:ℝ) 1:=fun y hy=>hSub ⟨hy.1,hy.2.trans hbr⟩
  have hTc:IsCompact T:=isCompact_Icc.of_isClosed_subset
    ((hc.mono hLbSub).preimage_isClosed_of_isClosed isClosed_Icc hK) inter_subset_left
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
  have hTsub:Icc a b⊆Ioo 0 1:=fun y hy=>hSub ⟨hla.trans hy.1,hy.2.trans hbr⟩
  have hF:(boundaryContacts A γ a b).Finite:=hFinite.subset (fun y hy=>⟨hTsub hy.1,hy.2⟩)
  have hNoEnd:∀y∈Ioo a b,γ y∉A.isle J:=fun y hy h=>hy.2.ne (hMinJ y ⟨hla.trans hy.1.le,hy.2.le⟩ h)
  obtain ⟨m,v,c,d,w,hc0,hdm,hv0,hvm,hPass⟩:=actual_finite_contact_walk_passages hab (hc.mono hTsub)
    (hW.mono_left hTsub) hF haI hAFr hb.2 hBFr (fun y hy=>hNoPrim y hy I hI) hNoEnd
  exact ⟨a,b,I,hI,m,v,c,d,hla,hab,hbr,w,hc0,hdm,hv0,hvm,hNoPrim,hMinJ,hPass⟩

end GeneralMultibrot.ActualPrimitiveEscapeTrim
