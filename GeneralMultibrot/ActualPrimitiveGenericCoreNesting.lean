/- Reconstructed actual compact phase-isolation and nested inverse
core results; the lost artifact was checked, this rewritten source
requires a new kernel check. -/
module
public import GeneralMultibrot.ActualPrimitiveGenericInverseParts
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveGenericCoreNesting
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000

/-- A compact injective section of a locally injective map has a
genuine injective open neighborhood. -/
theorem actual_compact_section_neighborhood {F:ℂ→ℂ}(hF:Continuous F)
    {K:Set ℂ}(hK:IsCompact K)(hI:InjOn F K)
    (hLocal:∀z∈K,∃U:Set ℂ,IsOpen U∧z∈U∧InjOn F U):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧InjOn F W:=by
  let good: Set (ℂ × ℂ):={x|F x.1=F x.2→x.1=x.2}
  have hSub:K×ˢK⊆interior good:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases he:x=y
    · subst y
      obtain ⟨U,hU,hxU,hIU⟩:=hLocal x hx
      exact mem_interior.2 ⟨U×ˢU,fun w hw=>fun h=>hIU hw.1 hw.2 h,hU.prod hU,hxU,hxU⟩
    · let O:Set (ℂ × ℂ):={z|F z.1≠F z.2}
      have hO:IsOpen O:=isOpen_ne_fun (hF.comp continuous_fst) (hF.comp continuous_snd)
      exact mem_interior.2 ⟨O,fun w hw h=>False.elim (hw h),hO,fun h=>he (hI hx hy h)⟩
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩:=generalized_tube_lemma hK hK isOpen_interior hSub
  exact ⟨U∩V,hU.inter hV,subset_inter hKU hKV,
    fun x hx y hy h=> (show (x,y)∈good from interior_subset (hUV (show (x,y)∈U×ˢV from ⟨hx.1,hy.2⟩))) h⟩

theorem actual_compact_section_isolated {F:ℂ→ℂ}(hF:Continuous F){K L:Set ℂ}
    (hK:IsCompact K)(hMap:F '' K=L)(hI:InjOn F K)
    (hLocal:∀z∈K,∃U:Set ℂ,IsOpen U∧z∈U∧InjOn F U):
    ∃W:Set ℂ,IsOpen W∧K=F⁻¹'L∩W:=by
  obtain ⟨W,hWo,hKW,hW⟩:=actual_compact_section_neighborhood hF hK hI hLocal
  refine ⟨W,hWo,subset_antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨hMap▸mem_image_of_mem F hz,hKW hz⟩
  · rintro z ⟨hz,hw⟩
    have hIm:F z∈F ''K:=hMap.symm▸hz
    obtain ⟨x,hx,he⟩:=hIm
    rwa[←hW (hKW hx) hw he]

theorem actual_phase_union_isolated {ι:Type}[Fintype ι]{F:ℂ→ℂ}(hF:Continuous F)
    (K:ι→Set ℂ)(next:ι→ι)(hK:∀i,IsCompact (K i))
    (hDis:Pairwise (Disjoint on K))(hMap:∀i,F ''K i=K (next i))
    (hIso:∀i,∃V:Set ℂ,IsOpen V∧K i=F⁻¹'K (next i)∩V):
    ∃V:Set ℂ,IsOpen V∧(⋃i,K i)=F⁻¹'(⋃i,K i)∩V:=by
  choose U hU hEq using hIso
  let B(i:ι):Set ℂ:=⋃j:{j:ι//j≠next i},K j.val
  have hB(i:ι):IsClosed (B i):=isClosed_iUnion_of_finite (fun j=>(hK j.val).isClosed)
  let W(i:ι):Set ℂ:=U i∩(F⁻¹'(B i))ᶜ
  have hW(i:ι):IsOpen (W i):=(hU i).inter ((hB i).preimage hF).isOpen_compl
  have hKW(i:ι):K i⊆W i:=by
    intro z hz
    have hzU:z∈U i:=(show z∈F⁻¹'K (next i)∩U i from hEq i▸hz).2
    refine ⟨hzU,?_⟩
    intro hzB
    have hFz:F z∈K (next i):=hMap i▸mem_image_of_mem F hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzB
    exact disjoint_left.1 (hDis j.property) hj hFz
  refine ⟨⋃i,W i,isOpen_iUnion hW,subset_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨mem_iUnion.2 ⟨next i,hMap i▸mem_image_of_mem F hi⟩,mem_iUnion.2 ⟨i,hKW i hi⟩⟩
  · rintro z ⟨hz,hw⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hw
    have he:j=next i:=by
      by_contra hne
      exact hi.2 (mem_iUnion.2 ⟨⟨j,hne⟩,hj⟩)
    exact mem_iUnion.2 ⟨i,(hEq i).symm▸⟨he▸hj,hi.1⟩⟩

/-- Literal inverse levels preserve the isolation neighborhood. -/
theorem actual_core_relative_open {F:ℂ→ℂ}(hF:Continuous F){K:Set ℂ}
    (hIso:∃O:Set ℂ,IsOpen O∧K=F⁻¹'K∩O)(n:ℕ):
    ∃O:Set ℂ,IsOpen O∧core F K n=core F K (n+1)∩O:=by
  obtain ⟨U,hU,hK⟩:=hIso
  refine ⟨(F^[n])⁻¹'U,hU.preimage (hF.iterate n),?_⟩
  calc
    core F K n=(F^[n])⁻¹'K:=rfl
    _=(F^[n])⁻¹'(F⁻¹'K∩U):=congrArg (fun S:Set ℂ=>(F^[n])⁻¹'S) hK
    _=core F K (n+1)∩(F^[n])⁻¹'U:=by rw[preimage_inter,←preimage_comp,←iterate_succ'];rfl

theorem actual_core_mono {F:ℂ→ℂ}{K:Set ℂ}(hK:MapsTo F K K):Monotone (core F K):=by
  apply monotone_nat_of_le_succ
  intro n z hz
  change F^[n+1] z∈K
  rw[iterate_succ_apply']
  exact hK hz

end GeneralMultibrot.ActualPrimitiveGenericCoreNesting
