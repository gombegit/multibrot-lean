/-
Private general-degree Multibrot.
A genuine finite crosscut of a bounded Jordan cell splits it into
two Jordan cells. We use the verified plane Jordan theorem and the
actual connected components, without any global boundary local
connectivity assumption.
-/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Separation
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.ActualJordanCrosscutCells
set_option maxHeartbeats 1800000

/-- Two genuine simple arcs joining opposite endpoints and otherwise
disjoint form a Jordan curve. -/
theorem opposite_arcs_jordan {p q:ℂ} (α:Path p q) (β:Path q p)
    (hα:Injective α) (hβ:Injective β)
    (hInter:range α∩range β={p,q}) :
    TauCeti.IsJordanCurve (range α∪range β) := by
  let g:ℝ→ℂ:=fun t=>β.extend (t-1)
  let l:ℝ→ℂ:=fun t=>if t≤1 then α.extend t else g t
  have hg:Continuous g:=β.continuous_extend.comp (by fun_prop)
  have hl:Continuous l:=by
    change Continuous ((Iic (1:ℝ)).piecewise α.extend g)
    refine α.continuous_extend.piecewise ?_ hg
    intro t ht
    have e:t=1:=by simpa using ht
    subst t
    simp [g]
  have h0:l 0=p:=by simp [l,α.extend_zero]
  have h2:l 2=p:=by norm_num [l,g]
  have hCross (s t:ℝ) (hs:s∈Icc 0 1) (ht1:1<t) (ht2:t<2) :
      α.extend s≠g t:=by
    intro e
    let s':I:=⟨s,hs⟩
    let t':I:=⟨t-1,⟨by linarith,by linarith⟩⟩
    have e':α s'=β t':=by
      rw [←α.extend_extends' s',←β.extend_extends' t']
      exact e
    have he:β t'∈range α∩range β:=⟨⟨s',e'⟩,mem_range_self t'⟩
    rw [hInter,mem_insert_iff,mem_singleton_iff] at he
    rcases he with h|h
    · have eq1:t'=1:=hβ (h.trans β.target.symm)
      have hval: t-1=1:=congrArg Subtype.val eq1
      linarith
    · have eq0:t'=0:=hβ (h.trans β.source.symm)
      have hval:t-1=0:=congrArg Subtype.val eq0
      linarith
  have hli:InjOn l (Ico 0 2):=by
    intro s hs t ht he
    by_cases hs1:s≤1 <;> by_cases ht1:t≤1
    · rw [show l s=α.extend s from if_pos hs1,show l t=α.extend t from if_pos ht1] at he
      let s':I:=⟨s,hs.1,hs1⟩
      let t':I:=⟨t,ht.1,ht1⟩
      change α.extend (s':ℝ)=α.extend (t':ℝ) at he
      rw [α.extend_extends' s',α.extend_extends' t'] at he
      exact congrArg Subtype.val (hα he)
    · rw [show l s=α.extend s from if_pos hs1,show l t=g t from if_neg ht1] at he
      exact (hCross s t ⟨hs.1,hs1⟩ (lt_of_not_ge ht1) ht.2 he).elim
    · rw [show l s=g s from if_neg hs1,show l t=α.extend t from if_pos ht1] at he
      exact (hCross t s ⟨ht.1,ht1⟩ (lt_of_not_ge hs1) hs.2 he.symm).elim
    · rw [show l s=g s from if_neg hs1,show l t=g t from if_neg ht1] at he
      let s':I:=⟨s-1,⟨by linarith,by linarith [hs.2]⟩⟩
      let t':I:=⟨t-1,⟨by linarith,by linarith [ht.2]⟩⟩
      change β.extend (s':ℝ)=β.extend (t':ℝ) at he
      rw [β.extend_extends' s',β.extend_extends' t'] at he
      have hval:s-1=t-1:=congrArg Subtype.val (hβ he)
      linarith
  have hRange:l '' Icc 0 2=range α∪range β:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases h:t≤1
      · exact Or.inl ⟨⟨t,ht.1,h⟩,by rw [show l t=α.extend t from if_pos h,α.extend_apply ⟨ht.1,h⟩]⟩
      · let t':I:=⟨t-1,⟨by linarith,by linarith [ht.2]⟩⟩
        exact Or.inr ⟨t',by rw [show l t=g t from if_neg h];change β t'=β.extend (t':ℝ);rw [β.extend_extends' t']⟩
    · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      · refine ⟨t,⟨t.2.1,by linarith [t.2.2]⟩,?_⟩
        rw [show l t=α.extend t from if_pos t.2.2,α.extend_extends' t]
      · by_cases ht:t=0
        · subst t
          exact ⟨1,by norm_num,by simp [l]⟩
        · let s:ℝ:=1+t
          have htpos:0<(t:ℝ):=lt_of_le_of_ne t.2.1 (fun h=>ht (Subtype.ext h.symm))
          refine ⟨s,⟨by dsimp [s];linarith [t.2.1],by dsimp [s];linarith [t.2.2]⟩,?_⟩
          rw [show l s=g s from if_neg (by dsimp [s];linarith)]
          change β.extend (s-1)=β t
          rw [show s-1=(t:ℝ) by dsimp [s];ring,β.extend_extends' t]
  rw [←hRange]
  exact TauCeti.isJordanCurve_image_Icc (by norm_num) hl.continuousOn (h0.trans h2.symm) hli

/-- Opposite injective boundary arcs between two specified points of an
actual Jordan curve, with exact ranges and endpoint intersection. -/
theorem jordan_boundary_two_arcs {C:Set ℂ} (hC:TauCeti.IsJordanCurve C)
    {p q:ℂ} (hp:p∈C) (hq:q∈C) (hpq:p≠q) :
    ∃ α:Path p q,∃β:Path q p,Injective α∧Injective β∧range α∪range β=C∧range α∩range β={p,q} := by
  obtain ⟨e⟩:=TauCeti.isJordanCurve_iff.mp hC
  let z:=e ⟨p,hp⟩
  let w:=e ⟨q,hq⟩
  let f:=TauCeti.jordanParam e
  have hz:f z=p:=TauCeti.jordanParam_apply_apply e hp
  have hw:f w=q:=TauCeti.jordanParam_apply_apply e hq
  have hzw:z≠w:=fun h=>hpq (hz.symm.trans ((congrArg f h).trans hw))
  have hf:=TauCeti.continuous_jordanParam e
  let α:Path p q:=((Circle.path z w).map hf).cast hz.symm hw.symm
  let β:Path q p:=((Circle.path w z).map hf).cast hw.symm hz.symm
  have hi:=TauCeti.jordanParam_injective e
  have hA:range α=f '' range (Circle.path z w):=by change range (f∘Circle.path z w)=_;rw [range_comp]
  have hB:range β=f '' range (Circle.path w z):=by change range (f∘Circle.path w z)=_;rw [range_comp]
  refine ⟨α,β,?_,?_,?_,?_⟩
  · exact hi.comp (Circle.path_injective_of_ne hzw)
  · exact hi.comp (Circle.path_injective_of_ne hzw.symm)
  · rw [hA,hB,←image_union,Circle.range_path_union_range_path hzw,image_univ,TauCeti.range_jordanParam]
  · rw [hA,hB,←image_inter hi,Circle.range_path_inter_range_path hzw,image_pair]
    change {f z,f w}={p,q}
    rw [hz,hw]

/-- Exact Jordan split: once the two true open connected components
of a physical crosscut in a Jordan domain have been identified, both
components have Jordan boundaries. No boundary smoothness is needed. -/
theorem jordan_crosscut_two_cells {Ω D E:Set ℂ} (hΩ:TauCeti.IsJordanDomain Ω)
    {p q:ℂ} (hp:p∈frontier Ω) (hq:q∈frontier Ω) (hpq:p≠q)
    (γ:Path p q) (hγ:Injective γ)
    (hγSub:range γ⊆closure Ω) (hγBound:range γ∩frontier Ω={p,q})
    (hD:IsOpen D) (hE:IsOpen E) (hDc:IsPreconnected D) (hEc:IsPreconnected E)
    (hDis:Disjoint D E) (hPart:D∪E=Ω\range γ) :
    TauCeti.IsJordanDomain D∧TauCeti.IsJordanDomain E := by
  obtain ⟨α,β,hα,hβ,hUnion,hInter⟩:=jordan_boundary_two_arcs hΩ.isJordanCurve_frontier hp hq hpq
  have hA:range α⊆frontier Ω:=by rw [←hUnion];exact subset_union_left
  have hB:range β⊆frontier Ω:=by rw [←hUnion];exact subset_union_right
  have hEnd:({p,q}:Set ℂ)⊆range γ:=by
    intro z hz;rcases mem_insert_iff.1 hz with rfl|h
    · exact ⟨0,γ.source⟩
    · have e:z=q:=h
      exact ⟨1,e.symm ▸ γ.target⟩
  have hEndA:({p,q}:Set ℂ)⊆range α:=by
    intro z hz;rcases mem_insert_iff.1 hz with rfl|h
    · exact ⟨0,α.source⟩
    · have e:z=q:=h
      exact ⟨1,e.symm ▸ α.target⟩
  have hEndB:({p,q}:Set ℂ)⊆range β:=by
    intro z hz;rcases mem_insert_iff.1 hz with rfl|h
    · exact ⟨1,β.target⟩
    · have e:z=q:=h
      exact ⟨0,e.symm ▸ β.source⟩
  have hGA:range γ∩range α={p,q}:=subset_antisymm
    (by rw [←hγBound];exact inter_subset_inter_right _ hA) (subset_inter hEnd hEndA)
  have hGB:range γ∩range β={p,q}:=subset_antisymm
    (by rw [←hγBound];exact inter_subset_inter_right _ hB) (subset_inter hEnd hEndB)
  let C1:=range γ∪range α
  let C2:=range γ∪range β
  have hC1:TauCeti.IsJordanCurve C1:=by
    have hi:Injective α.symm:=by
      intro s t he
      exact unitInterval.symm_bijective.injective (hα he)
    have h:=opposite_arcs_jordan γ α.symm hγ hi (by rw [Path.symm_range,hGA])
    rwa [Path.symm_range] at h
  have hC2:TauCeti.IsJordanCurve C2:=opposite_arcs_jordan γ β hγ hβ hGB
  have hCne:C1≠C2:=by
    let t:I:=⟨1/2,by norm_num⟩
    let x:=α t
    have hxA:x∈range α:=mem_range_self t
    have hx1:x∈C1:=Or.inr hxA
    have hxp:x≠p:=fun e=>by
      have ht:t=0:=hα (e.trans α.source.symm)
      have hv:(t:ℝ)=0:=congrArg Subtype.val ht
      norm_num [t] at hv
    have hxq:x≠q:=fun e=>by
      have ht:t=1:=hα (e.trans α.target.symm)
      have hv:(t:ℝ)=1:=congrArg Subtype.val ht
      norm_num [t] at hv
    intro e
    have hx2:x∈C2:=e ▸ hx1
    have hpair:x∈({p,q}:Set ℂ):=by
      rcases hx2 with h|h
      · rw [←hγBound];exact ⟨h,hA hxA⟩
      · rw [←hInter];exact ⟨hxA,h⟩
    exact (mem_insert_iff.1 hpair).elim hxp hxq
  have hΩeq:Ω=TauCeti.filledHull (frontier Ω)\frontier Ω:=
    hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩ.isOpen hΩ.isBounded
  let H:=TauCeti.filledHull (frontier Ω)
  have hHclosed:IsClosed H:=hΩ.isJordanCurve_frontier.isCompact.isClosed.isClosed_filledHull
  have hHbound:Bornology.IsBounded H:=TauCeti.isBounded_filledHull.mpr hΩ.isJordanCurve_frontier.isCompact.isBounded
  have hHcompl:IsPreconnected Hᶜ:=(TauCeti.isConnected_compl_filledHull
    (by rw [Complex.rank_real_complex];norm_num : 1<Module.rank ℝ ℂ)
    hΩ.isJordanCurve_frontier.isCompact.isBounded).isPreconnected
  have hHnb:¬Bornology.IsBounded Hᶜ:=fun h=>NormedSpace.unbounded_univ ℂ ℂ
    ((hHbound.union h).subset (by simp))
  have hHH:TauCeti.filledHull H=H:=TauCeti.filledHull_eq_self hHcompl hHnb
  have hClH:closure Ω⊆H:=closure_minimal (by rw [hΩeq];exact sdiff_subset) hHclosed
  have hCommon {C:Set ℂ} (hC:TauCeti.IsJordanCurve C)
      (hRange:range γ⊆C) (hCSub:C⊆range γ∪frontier Ω) :
      TauCeti.filledHull C\C=D∨TauCeti.filledHull C\C=E:=by
    let W:=TauCeti.filledHull C\C
    have hWo:TauCeti.IsJordanDomain W:=hC.isJordanDomain_filledHull_sdiff
    have hCH:C⊆H:=hCSub.trans (union_subset (hγSub.trans hClH)
      (frontier_subset_closure.trans hClH))
    have hWH:W⊆H:=by
      have h:=TauCeti.filledHull_mono hCH
      rw [hHH] at h
      exact sdiff_subset.trans h
    have hWdis:Disjoint W (frontier Ω):=hΩ.isJordanCurve_frontier.disjoint_of_isOpen_of_subset_filledHull hWo.isOpen hWH
    have hWΩ:W⊆Ω:=by rw [hΩeq];exact fun x hx=>⟨hWH hx,fun hn=>disjoint_left.1 hWdis hx hn⟩
    have hWS:W⊆D∪E:=by rw [hPart];exact fun x hx=>⟨hWΩ hx,fun h=>hx.2 (hRange h)⟩
    obtain ⟨x,hx⟩:=hWo.nonempty
    have hWC:W=connectedComponentIn Cᶜ x:=hC.filledHull_sdiff_eq_connectedComponentIn hx
    have hAvoid {M:Set ℂ} (hM:M⊆D∪E):M⊆Cᶜ:=by
      intro z hz hzC
      have he:=hM hz
      rw [hPart] at he
      rcases hCSub hzC with h|h
      · exact he.2 h
      · have hf:=h
        rw [hΩ.isOpen.frontier_eq] at hf
        exact hf.2 he.1
    rcases hWo.isConnected.isPreconnected.subset_or_subset hD hE hDis hWS with hWD|hWE
    · apply Or.inl
      refine subset_antisymm hWD ?_
      change D⊆W
      rw [hWC]
      exact hDc.subset_connectedComponentIn (hWD hx) (hAvoid subset_union_left)
    · apply Or.inr
      refine subset_antisymm hWE ?_
      change E⊆W
      rw [hWC]
      exact hEc.subset_connectedComponentIn (hWE hx) (hAvoid subset_union_right)
  have hW1:=hCommon hC1 subset_union_left (union_subset subset_union_left (hA.trans subset_union_right))
  have hW2:=hCommon hC2 subset_union_left (union_subset subset_union_left (hB.trans subset_union_right))
  have hWne:TauCeti.filledHull C1\C1≠TauCeti.filledHull C2\C2:=fun e=>
    hCne (hC1.frontier_filledHull_sdiff.symm.trans ((congrArg frontier e).trans hC2.frontier_filledHull_sdiff))
  rcases hW1 with h1|h1 <;> rcases hW2 with h2|h2
  · exact (hWne (h1.trans h2.symm)).elim
  · exact ⟨h1 ▸ hC1.isJordanDomain_filledHull_sdiff,h2 ▸ hC2.isJordanDomain_filledHull_sdiff⟩
  · exact ⟨h2 ▸ hC2.isJordanDomain_filledHull_sdiff,h1 ▸ hC1.isJordanDomain_filledHull_sdiff⟩
  · exact (hWne (h1.trans h2.symm)).elim

end GeneralMultibrot.ActualJordanCrosscutCells
