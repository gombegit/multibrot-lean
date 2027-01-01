/- Two literal smooth physical cutoffs with common lower transition,
independent upper bands and compact real-coordinate support. No
smoothness of the mated Green coordinate or its level curves is
assumed; the smooth Urysohn functions are constructed in ℂ itself.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
namespace GeneralMultibrot.ActualPrimitiveSharedLowerCutoffs
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_shared_lower_cutoffs
    {d:ℕ}(hd:2≤d)(y:ℂ)(H:ℂ≃ₜℂ)
    {a' a b₁ c₁ b₂ c₂:ℝ}(ha':0<a')(haa:a'<a)
    (hab₁:a<b₁)(hb₁:b₁<c₁)(hab₂:a<b₂)(hb₂:b₂<c₂):
    let τ:=physicalGreen d y H
    ∃χ₁ χ₂:ℂ→ℝ,
      ContDiff ℝ 1 χ₁ ∧ ContDiff ℝ 1 χ₂ ∧
      (∀z,χ₁ z∈Icc (0:ℝ) 1∧χ₂ z∈Icc (0:ℝ) 1)∧
      (∀z,τ z≤a'→χ₁ z=0∧χ₂ z=0)∧
      (∀z,τ z≤min b₁ b₂→χ₁ z=χ₂ z)∧
      (∀z,τ z∈Icc a b₁→χ₁ z=1)∧
      (∀z,τ z∈Icc a b₂→χ₂ z=1)∧
      (∀z,c₁≤τ z→χ₁ z=0)∧
      (∀z,c₂≤τ z→χ₂ z=0):=by
  dsimp only
  let τ:=physicalGreen d y H
  have hτ:Continuous τ:=physicalGreen_continuous hd y H
  have hClosed(r:ℝ):IsClosed {z:ℂ|τ z≤r}:=isClosed_le hτ continuous_const
  have hOpen(r:ℝ):IsOpen {z:ℂ|τ z<r}:=isOpen_lt hτ continuous_const
  have hSub{r t:ℝ}(hrt:r<t):{z:ℂ|τ z≤r}⊆{z:ℂ|τ z<t}:=
    fun z hz=>hz.trans_lt hrt
  obtain ⟨ψ,hψ,hψran,hψsupp,hψone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) (hOpen a) (hClosed a') (hSub haa)
  obtain ⟨η₁,hη₁,hη₁ran,hη₁supp,hη₁one⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) (hOpen c₁) (hClosed b₁) (hSub hb₁)
  obtain ⟨η₂,hη₂,hη₂ran,hη₂supp,hη₂one⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) (hOpen c₂) (hClosed b₂) (hSub hb₂)
  let χ₁:ℂ→ℝ:=fun z=>(1-ψ z)*η₁ z
  let χ₂:ℂ→ℝ:=fun z=>(1-ψ z)*η₂ z
  have hψzero(z:ℂ)(hz:a≤τ z):ψ z=0:=by
    apply notMem_support.1
    rw[hψsupp]
    exact not_lt_of_ge hz
  have hη₁zero(z:ℂ)(hz:c₁≤τ z):η₁ z=0:=by
    apply notMem_support.1
    rw[hη₁supp]
    exact not_lt_of_ge hz
  have hη₂zero(z:ℂ)(hz:c₂≤τ z):η₂ z=0:=by
    apply notMem_support.1
    rw[hη₂supp]
    exact not_lt_of_ge hz
  have hRange:(∀z,χ₁ z∈Icc (0:ℝ) 1∧χ₂ z∈Icc (0:ℝ) 1):=by
    intro z
    have hp:=hψran (mem_range_self z)
    have h₁:=hη₁ran (mem_range_self z)
    have h₂:=hη₂ran (mem_range_self z)
    have hb:0≤1-ψ z:=sub_nonneg.2 hp.2
    have hB:1-ψ z≤1:=sub_le_self _ hp.1
    refine ⟨⟨mul_nonneg hb h₁.1,?_⟩,⟨mul_nonneg hb h₂.1,?_⟩⟩
    · exact (mul_le_mul hB h₁.2 h₁.1 (by norm_num)).trans_eq (by norm_num)
    · exact (mul_le_mul hB h₂.2 h₂.1 (by norm_num)).trans_eq (by norm_num)
  refine ⟨χ₁,χ₂,(contDiff_const.sub hψ).mul hη₁,(contDiff_const.sub hψ).mul hη₂,
    hRange,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hp:ψ z=1:=(hψone z).mp hz
    simp[χ₁,χ₂,hp]
  · intro z hz
    have h₁:η₁ z=1:=(hη₁one z).mp (hz.trans (min_le_left _ _))
    have h₂:η₂ z=1:=(hη₂one z).mp (hz.trans (min_le_right _ _))
    simp[χ₁,χ₂,h₁,h₂]
  · intro z hz
    simp[χ₁,hψzero z hz.1,(hη₁one z).mp hz.2]
  · intro z hz
    simp[χ₂,hψzero z hz.1,(hη₂one z).mp hz.2]
  · intro z hz
    simp[χ₁,hη₁zero z hz]
  · intro z hz
    simp[χ₂,hη₂zero z hz]
end GeneralMultibrot.ActualPrimitiveSharedLowerCutoffs
