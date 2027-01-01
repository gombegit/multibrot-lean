/- Extend the exact lower cutoff of an ALREADY constructed small
projector into any larger band. The lower part is preserved pointwise,
not independently reselected. Smooth cutoffs are built from closed/open
Green sublevels, so no spatial smoothness of Green is assumed.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedLowerCutoffFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
namespace GeneralMultibrot.ActualPrimitivePreservedLowerCutoffExtend
set_option autoImplicit false

theorem actual_preserved_lower_cutoff_extend
    {ι:Type*}{d:ℕ}(hd:2≤d)(y:ℂ)(H:ℂ≃ₜℂ)
    {a' a b₀:ℝ}(haa:a'<a)(hab₀:a<b₀)
    (χ₀:ℂ→ℝ)(hχ₀:ContDiff ℝ 1 χ₀)(hI₀:∀z,χ₀ z∈Icc (0:ℝ) 1)
    (hLow₀:∀z,physicalGreen d y H z≤a'→χ₀ z=0)
    (hPlateau₀:∀z,physicalGreen d y H z∈Icc a b₀→χ₀ z=1)
    (b c:ι→ℝ)(hb:∀i,b₀≤b i)(hc:∀i,b i<c i):
    ∃χ:ι→ℂ→ℝ,
      (∀i,ContDiff ℝ 1 (χ i))∧(∀i z,χ i z∈Icc (0:ℝ) 1)∧
      (∀i z,physicalGreen d y H z≤a'→χ i z=0)∧
      (∀i z,physicalGreen d y H z∈Icc a (b i)→χ i z=1)∧
      (∀i z,c i≤physicalGreen d y H z→χ i z=0)∧
      (∀i z,physicalGreen d y H z≤b₀→χ i z=χ₀ z)∧
      ∀i j z,physicalGreen d y H z≤min (b i) (b j)→χ i z=χ j z:=by
  let τ:=physicalGreen d y H
  have hτ:Continuous τ:=physicalGreen_continuous hd y H
  let l:ℝ:=(2*a+b₀)/3
  let r:ℝ:=(a+2*b₀)/3
  have hal:a<l:=by dsimp[l];linarith
  have hlr:l<r:=by dsimp[l,r];linarith
  have hrb:r<b₀:=by dsimp[r];linarith
  have hCl(t:ℝ):IsClosed {z:ℂ|τ z≤t}:=isClosed_le hτ continuous_const
  have hOp(t:ℝ):IsOpen {z:ℂ|τ z<t}:=isOpen_lt hτ continuous_const
  have hSub {u v:ℝ}(huv:u<v):{z:ℂ|τ z≤u}⊆{z:ℂ|τ z<v}:=fun z hz=>hz.trans_lt huv
  obtain ⟨ψ,hψ,hψran,hψsupp,hψone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) (hOp r) (hCl l) (hSub hlr)
  let κ:ℂ→ℝ:=fun z=>1-(1-χ₀ z)*ψ z
  have hκ:ContDiff ℝ 1 κ:=contDiff_const.sub ((contDiff_const.sub hχ₀).mul hψ)
  have hκI:∀z,κ z∈Icc (0:ℝ) 1:=by
    intro z
    have hp:=hψran (mem_range_self z)
    have hc:=hI₀ z
    have hP:0≤(1-χ₀ z)*ψ z:=mul_nonneg (sub_nonneg.2 hc.2) hp.1
    have hQ:(1-χ₀ z)*ψ z≤1:=by
      calc _≤1*1:=mul_le_mul (sub_le_self _ hc.1) hp.2 hp.1 (by norm_num)
           _=1:=one_mul _
    exact ⟨sub_nonneg.2 hQ,sub_le_self _ hP⟩
  have hκEq:∀z,τ z≤b₀→κ z=χ₀ z:=by
    intro z hz
    by_cases h:τ z≤l
    · dsimp[κ];rw[(hψone z).mp h];ring
    · have hone:χ₀ z=1:=hPlateau₀ z ⟨hal.le.trans (lt_of_not_ge h).le,hz⟩
      simp[κ,hone]
  have hκOne:∀z,a≤τ z→κ z=1:=by
    intro z hz
    by_cases h:τ z≤b₀
    · rw[hκEq z h,hPlateau₀ z ⟨hz,h⟩]
    · have hp:ψ z=0:=by
        apply notMem_support.1
        rw[hψsupp]
        exact not_lt_of_ge (hrb.le.trans (lt_of_not_ge h).le)
      simp[κ,hp]
  have hUpper:∀i:ι,∃η:ℂ→ℝ,ContDiff ℝ 1 η∧range η⊆Icc 0 1∧
      Function.support η={z:ℂ|τ z<c i}∧∀z:ℂ,(τ z≤b i↔η z=1):=by
    intro i
    exact exists_contDiff_support_eq_eq_one_iff (n:=1) (hOp (c i)) (hCl (b i)) (hSub (hc i))
  choose η hη hηI hηsupp hηone using hUpper
  let χ:ι→ℂ→ℝ:=fun i z=>κ z*η i z
  refine ⟨χ,fun i=>hκ.mul (hη i),?_,?_,?_,?_,?_,?_⟩
  · intro i z
    have hp:=hκI z
    have hq:=hηI i (mem_range_self z)
    exact ⟨mul_nonneg hp.1 hq.1,(mul_le_mul hp.2 hq.2 hq.1 (by norm_num)).trans_eq (by norm_num)⟩
  · intro i z hz
    have hl:τ z≤b₀:=hz.trans (haa.trans hab₀).le
    simp[χ,hκEq z hl,hLow₀ z hz]
  · intro i z hz
    simp[χ,hκOne z hz.1,(hηone i z).mp hz.2]
  · intro i z hz
    have he:η i z=0:=by apply notMem_support.1;rw[hηsupp i];exact not_lt_of_ge hz
    simp[χ,he]
  · intro i z hz
    simp[χ,hκEq z hz,(hηone i z).mp (hz.trans (hb i))]
  · intro i j z hz
    simp[χ,(hηone i z).mp (hz.trans (min_le_left _ _)),(hηone j z).mp (hz.trans (min_le_right _ _))]
end GeneralMultibrot.ActualPrimitivePreservedLowerCutoffExtend
