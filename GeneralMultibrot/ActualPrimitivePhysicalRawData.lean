/- The two different attachments of a literal physical raw gap are
now combined in RawData. The chosen one is the actual simultaneously
compactified embedded source path, while the canonical one is the
actual radial trim inverse. The proper class certificate is supplied
by that radial construction. -/
module
public import GeneralMultibrot.ActualPrimitiveChosenAttachmentData
public import GeneralMultibrot.ActualPrimitiveCompactKahnClass
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion middleAt)
open GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery (MappedSeed)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveChosenAttachmentData
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitivePhysicalRawData
set_option maxHeartbeats 4200000
variable {ι κ:Type*}{W G:ι→Set ℂ}{i j:ι}
variable (γ:C(I₀,ℂ))(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥((coreUnion G)ᶜ)≃ₜext E)(k:ℂ→ℂ)(idx:ι≃κ)
variable (S:MappedSeed W G (i:=i) (j:=j) γ E B M k idx)
variable (O:ℂ≃ₜℂ)(R:ℝ)(hR:R<1)
variable {X:Set ℂ}(hX:X⊆Y O (K:=coreUnion G))
variable (v:J→X)(hv:∀t:J,(v t:ℂ)=γ (clos t))(hProper:IsProperMap v)
variable (hg:∀t:I₀,‖O.symm (γ t)‖<R)
variable (hWi:∀z∈closure (W i),‖O.symm z‖<R)
variable (hWj:∀z∈closure (W j),‖O.symm z‖<R)
variable (T:↥(Y O (K:=coreUnion G))≃ₜX)
variable (A₀ A₁:ℂ≃ₜℂ)(r₀ r₁:ℝ)
variable (h0:‖A₀.symm (γ 0)‖<r₀)(h1:‖A₁.symm (γ 1)‖<r₁)
variable (Q:Attachment O R E B M hX (idx i) (idx j) v)
variable (hQ:PHom (T∘Q.path) v)
include hR hv hProper hg hWi hWj h0 h1 hQ in
theorem actual_raw_data_of_seed:
    ∃D:RawData O R T E B M hX (idx i) (idx j) A₀ A₁ r₀ r₁,
      D.raw=γ∧D.path=v∧markPath O E M D.chosen.path=S.path:=by
  obtain ⟨P,hP⟩:=actual_chosen_attachment_data γ E B M k idx S O R hR hX v hv hg hWi hWj
  exact ⟨⟨γ,v,hProper,hv,h0,h1,P,Q,hQ⟩,rfl,rfl,hP⟩

/-- Every genuine compact proper disk-to-disk path has its ends on
exact frontiers. No landing on the tested original (possibly non-LC)
source continuum is needed. -/
theorem interior_near_zero(r:ℝ)(hr:0<r):∃t:I₀,t≠0∧t≠1∧dist t 0<r:=by
  let s:=min (r/2) (1/2)
  have hs:0<s:=lt_min (half_pos hr) (by norm_num)
  have hs₁:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  refine ⟨⟨s,hs.le,hs₁.le⟩,fun h=>hs.ne' (congrArg Subtype.val h),fun h=>hs₁.ne (congrArg Subtype.val h),?_⟩
  change dist s (0:ℝ)<r
  rw [Real.dist_eq,sub_zero,abs_of_pos hs]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)
theorem interior_near_one(r:ℝ)(hr:0<r):∃t:I₀,t≠0∧t≠1∧dist t 1<r:=by
  let s:=min (r/2) (1/2)
  have hs:0<s:=lt_min (half_pos hr) (by norm_num)
  have hs₁:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  refine ⟨⟨1-s,by linarith,by linarith⟩,fun h=>hs₁.ne (by have he:=congrArg Subtype.val h;change 1-s=0 at he;linarith),
    fun h=>hs.ne' (by have he:=congrArg Subtype.val h;change 1-s=1 at he;linarith),?_⟩
  change dist (1-s) (1:ℝ)<r
  rw [Real.dist_eq,show 1-s-1=-s by ring,abs_neg,abs_of_pos hs]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)
theorem actual_endpoint_on_circle (a:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a)
    (j₀:κ)(e:I₀)(he:a e∈disk E j₀)
    (hNear:∀r>0,∃t:I₀,t≠0∧t≠1∧dist t e<r):‖(E j₀).symm (a e)‖=1:=by
  obtain ⟨z,hz,hEq⟩:=he
  have hle:‖(E j₀).symm (a e)‖≤1:=by
    rw [←hEq,(E j₀).symm_apply_apply];exact mem_closedBall_zero_iff.1 hz
  by_contra hne
  have hlt:‖(E j₀).symm (a e)‖<1:=lt_of_le_of_ne hle hne
  let V:Set I₀:={t|‖(E j₀).symm (a t)‖<1}
  have hV:IsOpen V:=isOpen_Iio.preimage (continuous_norm.comp ((E j₀).symm.continuous.comp a.continuous))
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.1 (hV.mem_nhds hlt)
  obtain ⟨t,ht0,ht1,ht⟩:=hNear r hr
  have htV:‖(E j₀).symm (a t)‖<1:=hBall ht
  have hD:a t∈disk E j₀:=⟨(E j₀).symm (a t),mem_closedBall_zero_iff.2 htV.le,(E j₀).apply_symm_apply _⟩
  exact ha.2.2 t ht0 ht1 (mem_iUnion.2 ⟨j₀,hD⟩)

section
variable {K X':Set ℂ}{Λ:Type*}
variable (O':ℂ≃ₜℂ)(R':ℝ)(hR0:0<R')(hR1:R'<1)(hCore:K⊆O' ''ball (0:ℂ) R')
variable (T':↥(Y O' (K:=K))≃ₜX')(E':Λ→ℂ≃ₜℂ)(B':Λ→ℝ)
variable (M':↥(Kᶜ)≃ₜext E')(hX':X'⊆Y O' (K:=K))
variable (hB:∀j,1<B' j)(hD:Pairwise (Disjoint on broad E' B'))(i' j':Λ)
variable (A'₀ A'₁:ℂ≃ₜℂ)(r'₀ r'₁:ℝ)
variable (hS₀:A'₀ ''sphere 0 r'₀⊆X')(hS₁:A'₁ ''sphere 0 r'₁⊆X')
variable (hSh₀:∀z:X',‖A'₀.symm (z:ℂ)‖<r'₀→(markRaw O' E' M' hX' z:ℂ)∈broad E' B' i')
variable (hSh₁:∀z:X',‖A'₁.symm (z:ℂ)‖<r'₁→(markRaw O' E' M' hX' z:ℂ)∈broad E' B' j')
variable (p q:RawData O' R' T' E' B' M' hX' i' j' A'₀ A'₁ r'₀ r'₁)
variable (a b:C(I₀,ℂ))(ha:Proper (⋃u,disk E' u) a)(hb:Proper (⋃u,disk E' u) b)
variable (ha0:a 0∈disk E' i')(ha1:a 1∈disk E' j')
variable (hA:PHom (markPath O' E' M' p.chosen.path) (actualGap E' a ha))
variable (hB':PHom (markPath O' E' M' q.chosen.path) (actualGap E' b hb))
include hR0 hR1 hCore hB hD hS₀ hS₁ hSh₀ hSh₁ ha0 ha1 hA hB' in
/-- Exact equivalence used by the physical raw `same` and `test`
fields, after the actual RawData built above. Neither direction uses
a proposed marked homotopy as a premise other than the actual compact
representative's constructed open class. -/
theorem actual_raw_compact_class_iff:PHom p.path q.path↔Hom (⋃u,disk E' u) a b:=by
  have h0:=actual_endpoint_on_circle E' a ha i' (0:I₀) ha0 interior_near_zero
  have h1:=actual_endpoint_on_circle E' a ha j' (1:I₀) ha1 interior_near_one
  rw [actual_raw_marked_class_iff O' R' hR0 hR1 hCore T' E' B' M' hX' hB hD i' j' A'₀ A'₁ r'₀ r'₁ hS₀ hS₁ hSh₀ hSh₁ p q,
    actual_compact_kahn_open_equivalence E' B' hB hD a b i' j' h0 h1 ha hb]
  exact ⟨fun h=>phom_trans (phom_symm hA) (phom_trans h hB'),fun h=>phom_trans hA (phom_trans h (phom_symm hB'))⟩
end
end GeneralMultibrot.ActualPrimitivePhysicalRawData
#print axioms GeneralMultibrot.ActualPrimitivePhysicalRawData.actual_raw_data_of_seed
#print axioms GeneralMultibrot.ActualPrimitivePhysicalRawData.actual_raw_compact_class_iff
