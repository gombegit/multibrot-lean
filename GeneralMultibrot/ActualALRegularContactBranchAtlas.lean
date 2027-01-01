/-
A finite regular level of a true compact contour parameter set has
exact continuous inverse branches in one common open label interval.
No additional branch can enter the compact set. Its physical contact
heights retain their strict order after shrinking that interval.
-/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace GeneralMultibrot.ActualALRegularContactBranchAtlas
set_option maxHeartbeats 1600000
set_option Elab.async false

/-- The compact contour under consideration can be a compact
subinterval, or any compact good-chart portion of the parameter
domain. All level roots must be regular and in its interior. The
second continuous coordinate is the actual vertical contact height. -/
theorem actual_regular_contact_branch_atlas
    (K:Set ℝ)(hK:IsCompact K)(f df z:ℝ→ℝ)
    (hf:ContinuousOn f K)(hz:ContinuousOn z K)(x₀:ℝ)
    (hFin:{t∈K|f t=x₀}.Finite)
    (hInterior:∀t∈K,f t=x₀→t∈interior K)
    (hDer:∀t∈K,f t=x₀→HasStrictDerivAt f (df t) t)
    (hNon:∀t∈K,f t=x₀→df t≠0)
    (hDistinct:∀t∈K,∀s∈K,f t=x₀→f s=x₀→t≠s→z t≠z s):
    ∃V:Set ℝ,IsOpen V∧x₀∈V∧
      ∃b:↥{t∈K|f t=x₀}→ℝ→ℝ,
      (∀i,ContinuousOn (b i) V∧b i x₀=i.val)∧
      (∀y∈V,∀t:ℝ,(t∈K∧f t=y)↔∃i,t=b i y)∧
      (∀y∈V,Injective (fun i=>z (b i y)))∧
      ∀y∈V,∀i j,z i.val<z j.val→z (b i y)<z (b j y):=by
  let R:Set ℝ:={t∈K|f t=x₀}
  letI:Fintype R:=hFin.fintype
  let E(i:R):OpenPartialHomeomorph ℝ ℝ:=
    ((hDer i.val i.property.1 i.property.2).hasStrictFDerivAt_equiv
      (hNon i.val i.property.1 i.property.2)).toOpenPartialHomeomorph f
  have hSrc(i:R):i.val∈(E i).source:=
    ((hDer i.val i.property.1 i.property.2).hasStrictFDerivAt_equiv
      (hNon i.val i.property.1 i.property.2)).mem_toOpenPartialHomeomorph_source
  have hEf(i:R)(t:ℝ):E i t=f t:=rfl
  let U(i:R):Set ℝ:=(E i).source∩interior K
  have hUo(i:R):IsOpen (U i):=(E i).open_source.inter isOpen_interior
  have hU(i:R):i.val∈U i:=⟨hSrc i,hInterior i.val i.property.1 i.property.2⟩
  have hTar(i:R):x₀∈(E i).target:=by
    have h: E i i.val∈(E i).target:=(E i).map_source (hSrc i)
    rwa [hEf,i.property.2] at h
  have hInv(i:R):(E i).symm x₀=i.val:=by
    have h: (E i).symm (E i i.val)=i.val:=(E i).left_inv (hSrc i)
    rwa [hEf,i.property.2] at h
  let W(i:R):Set ℝ:=(E i).target∩(E i).symm ⁻¹' U i
  have hWo(i:R):IsOpen (W i):=
    (E i).continuousOn_symm.isOpen_inter_preimage (E i).open_target (hUo i)
  have hW(i:R):x₀∈W i:=⟨hTar i,by change (E i).symm x₀∈U i; rw [hInv];exact hU i⟩
  let Bad:Set ℝ:=K\(⋃i:R,U i)
  have hBad:IsCompact Bad:=hK.diff (isOpen_iUnion hUo)
  have hBadImage:IsCompact (f '' Bad):=hBad.image_of_continuousOn (hf.mono diff_subset)
  have hNoBad:x₀∉f '' Bad:=by
    rintro ⟨t,ht,htEq⟩
    let i:R:=⟨t,⟨ht.1,htEq⟩⟩
    exact ht.2 (mem_iUnion.2 ⟨i,hU i⟩)
  let V₀:Set ℝ:=(⋂i:R,W i)∩(f '' Bad)ᶜ
  have hV₀o:IsOpen V₀:=(isOpen_iInter_of_finite hWo).inter hBadImage.isClosed.isOpen_compl
  have hV₀:x₀∈V₀:=⟨mem_iInter.2 hW,hNoBad⟩
  let b(i:R):ℝ→ℝ:=(E i).symm
  have hBmap(i:R):MapsTo (b i) V₀ K:=by
    intro y hy
    have hi:b i y∈U i:=(mem_iInter.1 hy.1 i).2
    exact interior_subset hi.2
  have hBc(i:R):ContinuousOn (b i) V₀:=
    (E i).continuousOn_symm.mono (fun y hy=>(mem_iInter.1 hy.1 i).1)
  have hZc(i:R):ContinuousOn (z∘b i) V₀:=hz.comp (hBc i) (hBmap i)
  have hClass(y:ℝ)(hy:y∈V₀)(t:ℝ):
      (t∈K∧f t=y)↔∃i:R,t=b i y:=by
    constructor
    · rintro ⟨ht,hEq⟩
      have htU:t∈⋃i:R,U i:=by
        by_contra hnot
        exact hy.2 ⟨t,⟨ht,hnot⟩,hEq⟩
      obtain ⟨i,hi⟩:=mem_iUnion.1 htU
      have he:(E i).symm (E i t)=t:=(E i).left_inv hi.1
      have hForward:E i t=y:=(hEf i t).trans hEq
      exact ⟨i,by change t=(E i).symm y;rw [←hForward,he]⟩
    · rintro ⟨i,rfl⟩
      have hEq:E i ((E i).symm y)=y:=(E i).right_inv (mem_iInter.1 hy.1 i).1
      exact ⟨hBmap i hy,(hEf i ((E i).symm y)).symm.trans hEq⟩
  let Q(i:R×R):Set ℝ:=if z i.1.val<z i.2.val then
    V₀∩{y:ℝ|z (b i.1 y)<z (b i.2 y)} else V₀
  have hQo(i:R×R):IsOpen (Q i):=by
    by_cases h:z i.1.val<z i.2.val
    · simp only [Q, if_pos h]
      exact ((hZc i.1).prodMk (hZc i.2)).isOpen_inter_preimage hV₀o
        (show IsOpen {p:ℝ×ℝ|p.1<p.2} from isOpen_lt continuous_fst continuous_snd)
    · simp only [Q, if_neg h]
      exact hV₀o
  have hQ(i:R×R):x₀∈Q i:=by
    by_cases h:z i.1.val<z i.2.val
    · simp only [Q, if_pos h]
      refine ⟨hV₀,?_⟩
      change z ((E i.1).symm x₀)<z ((E i.2).symm x₀)
      rw [hInv i.1,hInv i.2]
      exact h
    · simp only [Q, if_neg h]
      exact hV₀
  let V:Set ℝ:=V₀∩⋂i:R×R,Q i
  have hV:∀y∈V,y∈V₀:=fun _ hy=>hy.1
  have hOrder(y:ℝ)(hy:y∈V)(i j:R)(hij:z i.val<z j.val):z (b i y)<z (b j y):=by
    have hmem:y∈Q (i,j):=mem_iInter.1 hy.2 (i,j)
    simp only [Q, if_pos hij] at hmem
    exact hmem.2
  refine ⟨V,hV₀o.inter (isOpen_iInter_of_finite hQo),⟨hV₀,mem_iInter.2 hQ⟩,b,
    (fun i=>⟨(hBc i).mono (fun y hy=>hV y hy),hInv i⟩),
    (fun y hy=>hClass y (hV y hy)),?_,hOrder⟩
  intro y hy i j he
  by_contra hne
  have hij:i.val≠j.val:=fun hh=>hne (Subtype.ext hh)
  have hn:z i.val≠z j.val:=hDistinct i.val i.property.1 j.val j.property.1 i.property.2 j.property.2 hij
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact (ne_of_lt (hOrder y hy i j hlt)) he
  · exact (ne_of_lt (hOrder y hy j i hgt)) he.symm

end GeneralMultibrot.ActualALRegularContactBranchAtlas
