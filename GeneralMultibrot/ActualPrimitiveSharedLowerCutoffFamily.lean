/- One literal common lower smooth cutoff for all finitely many
actual nested projector bands. The upper transitions can differ;
the product construction forces exact pairwise agreement below
both upper bands. No smoothness of the Green coordinate used.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedLowerCutoffs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
namespace GeneralMultibrot.ActualPrimitiveSharedLowerCutoffFamily
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem actual_shared_lower_cutoff_family
    {ι:Type*}{d:ℕ}(hd:2≤d)(y:ℂ)(H:ℂ≃ₜℂ)
    {a' a:ℝ}(haa:a'<a)(b c:ι→ℝ)
    (hab:∀i,a<b i)(hbc:∀i,b i<c i):
    let τ:=physicalGreen d y H
    ∃χ:ι→ℂ→ℝ,
      (∀i,ContDiff ℝ 1 (χ i))∧
      (∀i z,χ i z∈Icc (0:ℝ) 1)∧
      (∀i z,τ z≤a'→χ i z=0)∧
      (∀i j z,τ z≤min (b i) (b j)→χ i z=χ j z)∧
      (∀i z,τ z∈Icc a (b i)→χ i z=1)∧
      ∀i z,c i≤τ z→χ i z=0:=by
  dsimp only
  let τ:=physicalGreen d y H
  have hτ:Continuous τ:=physicalGreen_continuous hd y H
  have hClosed(r:ℝ):IsClosed {z:ℂ|τ z≤r}:=isClosed_le hτ continuous_const
  have hOpen(r:ℝ):IsOpen {z:ℂ|τ z<r}:=isOpen_lt hτ continuous_const
  have hSub{r t:ℝ}(hrt:r<t):{z:ℂ|τ z≤r}⊆{z:ℂ|τ z<t}:=
    fun z hz=>hz.trans_lt hrt
  obtain ⟨ψ,hψ,hψran,hψsupp,hψone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) (hOpen a) (hClosed a') (hSub haa)
  have hUpper:∀i:ι,∃η:ℂ→ℝ,ContDiff ℝ 1 η∧range η⊆Icc 0 1∧
      Function.support η={z:ℂ|τ z<c i}∧∀z:ℂ,(τ z≤b i↔η z=1):=by
    intro i
    exact exists_contDiff_support_eq_eq_one_iff (n:=1) (hOpen (c i))
      (hClosed (b i)) (hSub (hbc i))
  choose η hη hηran hηsupp hηone using hUpper
  let χ:ι→ℂ→ℝ:=fun i z=>(1-ψ z)*η i z
  have hψzero(z:ℂ)(hz:a≤τ z):ψ z=0:=by
    apply notMem_support.1
    rw[hψsupp]
    exact not_lt_of_ge hz
  have hηzero(i:ι)(z:ℂ)(hz:c i≤τ z):η i z=0:=by
    apply notMem_support.1
    rw[hηsupp i]
    exact not_lt_of_ge hz
  refine ⟨χ,fun i=>(contDiff_const.sub hψ).mul (hη i),?_,?_,?_,?_,?_⟩
  · intro i z
    have hp:=hψran (mem_range_self z)
    have hi:=hηran i (mem_range_self z)
    have hb:0≤1-ψ z:=sub_nonneg.2 hp.2
    have hB:1-ψ z≤1:=sub_le_self _ hp.1
    exact ⟨mul_nonneg hb hi.1,(mul_le_mul hB hi.2 hi.1 (by norm_num)).trans_eq (by norm_num)⟩
  · intro i z hz
    have hp:ψ z=1:=(hψone z).mp hz
    simp[χ,hp]
  · intro i j z hz
    have hi:η i z=1:=(hηone i z).mp (hz.trans (min_le_left _ _))
    have hj:η j z=1:=(hηone j z).mp (hz.trans (min_le_right _ _))
    simp[χ,hi,hj]
  · intro i z hz
    simp[χ,hψzero z hz.1,(hηone i z).mp hz.2]
  · intro i z hz
    simp[χ,hηzero i z hz]
end GeneralMultibrot.ActualPrimitiveSharedLowerCutoffFamily
