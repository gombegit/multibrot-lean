/- Literal compact-component end bijection for a true homeomorphism
of two physical finite-hole complements preserving bounded sets in
both directions. The puncture reduction uses actual proper quotient
maps and exact fibers, not a local-connectivity assumption.
Reconstructed source; new validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
public import GeneralMultibrot.ActualPrimitivePuncturedEndEquiv
public import GeneralMultibrot.ActualPrimitiveBoundedMarkTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteCollapse GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
open GeneralMultibrot.ActualPrimitiveMarkedCollapse GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds GeneralMultibrot.ActualPrimitivePuncturedEndEquiv
open GeneralMultibrot.ActualPrimitiveBoundedMarkTower GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
namespace GeneralMultibrot.ActualPrimitiveCompactEndEquiv
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem actual_collapse_bounded {n:ℕ}{A:Fin n→Set ℂ}(C:CollapseData A)
    (hN:∀i,(A i).Nonempty)(hDis:Pairwise (Disjoint on A)):
    BoundedOn (extend (C.exteriorHomeo hN hDis)) (⋃i,A i)ᶜ∧
      BoundedOn (extend (C.exteriorHomeo hN hDis).symm) (range (C.pt hN))ᶜ:=by
  let E:=C.exteriorHomeo hN hDis
  constructor
  · apply actual_bounded_congr (actual_continuous_bounded C.map C.proper.continuous _)
    intro z hz
    rw[extend_at E hz]
    rfl
  · intro R
    obtain ⟨S,hS⟩:=actual_proper_reverse_bounded C.proper R
    refine ⟨S,?_⟩
    intro z hz he
    let w:=extend E.symm z
    have hw:w∈(⋃i,A i)ᶜ:=actual_extend_maps E.symm hz
    have hEq:C.map w=z:=by
      have h:=actual_extend_inverse E.symm hz
      change extend E w=z at h
      rw[extend_at E hw] at h
      exact h
    apply hS
    rwa[hEq]

/-- Marked compact end correspondence transfers through actual
proper collapse maps, preserving the same compact components. -/
theorem actual_compact_end_equiv {n m:ℕ}{A:Fin n→Set ℂ}{B:Fin m→Set ℂ}
    (C:CollapseData A)(D:CollapseData B)
    (hA:∀i,IsCompact (A i))(hB:∀i,IsCompact (B i))
    (hAN:∀i,(A i).Nonempty)(hBN:∀i,(B i).Nonempty)
    (hAD:Pairwise (Disjoint on A))(hBD:Pairwise (Disjoint on B))
    (H:↥((⋃i,A i)ᶜ)≃ₜ↥((⋃i,B i)ᶜ))
    (hH:BoundedOn (extend H) (⋃i,A i)ᶜ)
    (hH':BoundedOn (extend H.symm) (⋃i,B i)ᶜ):
    ∃e:Fin n≃Fin m,
      (∀i,EndTo (A i) (B (e i)) (extend H))∧
      (∀j,EndTo (B j) (A (e.symm j)) (extend H.symm)):=by
  let E:=C.exteriorHomeo hAN hAD
  let F:=D.exteriorHomeo hBN hBD
  let G:↥((range (C.pt hAN))ᶜ)≃ₜ↥((range (D.pt hBN))ᶜ):=(E.symm.trans H).trans F
  have hC:=actual_collapse_bounded C hAN hAD
  have hD:=actual_collapse_bounded D hBN hBD
  have hGE:EqOn (extend F∘extend H∘extend E.symm) (extend G) (range (C.pt hAN))ᶜ:=by
    intro z hz
    have hE:=actual_extend_maps E.symm hz
    have hY:=actual_extend_maps H hE
    change extend F (extend H (extend E.symm z))=extend G z
    have hEeq:(⟨extend E.symm z,hE⟩ : ↥((⋃i,A i)ᶜ))=E.symm ⟨z,hz⟩:=Subtype.ext (extend_at E.symm hz)
    have hHeq:(⟨extend H (extend E.symm z),hY⟩ : ↥((⋃i,B i)ᶜ))=H (E.symm ⟨z,hz⟩):=by
      apply Subtype.ext
      exact (extend_at H hE).trans (congrArg (fun w=>(H w:ℂ)) hEeq)
    rw[extend_at G hz,extend_at F hY,hHeq]
    rfl
  have hGE':EqOn (extend E∘extend H.symm∘extend F.symm) (extend G.symm) (range (D.pt hBN))ᶜ:=by
    intro z hz
    have hF:=actual_extend_maps F.symm hz
    have hX:=actual_extend_maps H.symm hF
    change extend E (extend H.symm (extend F.symm z))=extend G.symm z
    have hFeq:(⟨extend F.symm z,hF⟩ : ↥((⋃i,B i)ᶜ))=F.symm ⟨z,hz⟩:=Subtype.ext (extend_at F.symm hz)
    have hHeq:(⟨extend H.symm (extend F.symm z),hX⟩ : ↥((⋃i,A i)ᶜ))=H.symm (F.symm ⟨z,hz⟩):=by
      apply Subtype.ext
      exact (extend_at H.symm hF).trans (congrArg (fun w=>(H.symm w:ℂ)) hFeq)
    rw[extend_at G.symm hz,extend_at E hX,hHeq]
    rfl
  have hG:=actual_bounded_congr (actual_bounded_comp
    (actual_bounded_comp hC.2 hH (actual_extend_maps E.symm))
      hD.1 ((actual_extend_maps H).comp (actual_extend_maps E.symm))) hGE
  have hG':=actual_bounded_congr (actual_bounded_comp
    (actual_bounded_comp hD.2 hH' (actual_extend_maps F.symm))
      hC.1 ((actual_extend_maps H.symm).comp (actual_extend_maps F.symm))) hGE'
  obtain ⟨e,he,he'⟩:=actual_punctured_end_equiv (C.pt_injective hAN hAD)
    (D.pt_injective hBN hBD) G hG hG'
  -- Generic one-direction transfer, used below with both families.
  have hOne : ∀i,EndTo (A i) (B (e i)) (extend H):=by
    intro i V hV hVB
    obtain ⟨W,hW,hDW,hDmap⟩:=actual_collapse_inverse_end D hBN hBD (e i) V hV hVB
    obtain ⟨U,hU,hCU,hGmap⟩:=he i W hW hDW
    obtain ⟨O,hO,hAO,hCmap⟩:=actual_collapse_forward_end C hAN hAD hA i U hU hCU
    let Z:=⋃k:{k:Fin n//k≠i},A k.val
    have hZ:IsClosed Z:=isClosed_iUnion_of_finite fun k=>(hA k.val).isClosed
    refine ⟨O∩Zᶜ,hO.inter hZ.isOpen_compl,?_,?_⟩
    · intro z hz
      refine ⟨hAO hz,?_⟩
      intro hm
      obtain ⟨k,hk⟩:=mem_iUnion.1 hm
      exact disjoint_left.1 (hAD k.property) hk hz
    · intro z hz
      have hzX:z∈(⋃k,A k)ᶜ:=by
        intro hm
        obtain ⟨k,hk⟩:=mem_iUnion.1 hm
        by_cases hh:k=i
        · exact hz.2 (hh▸hk)
        · exact hz.1.2 (mem_iUnion.2 ⟨⟨k,hh⟩,hk⟩)
      have hEz:extend E z∈(range (C.pt hAN))ᶜ:=actual_extend_maps E hzX
      have hGz:extend G (extend E z)∈(range (D.pt hBN))ᶜ:=actual_extend_maps G hEz
      have heq:extend F.symm (extend G (extend E z))=extend H z:=by
        have hEeq:(⟨extend E z,hEz⟩:↥((range (C.pt hAN))ᶜ))=E ⟨z,hzX⟩:=Subtype.ext (extend_at E hzX)
        have hGzeq:(⟨extend G (extend E z),hGz⟩:↥((range (D.pt hBN))ᶜ))=G (E ⟨z,hzX⟩):=by
          apply Subtype.ext
          exact (extend_at G hEz).trans (congrArg (fun w=>(G w:ℂ)) hEeq)
        rw[extend_at F.symm hGz,hGzeq,extend_at H hzX]
        change (F.symm (F (H (E.symm (E ⟨z,hzX⟩)))):ℂ)=_
        rw[F.symm_apply_apply,E.symm_apply_apply]
      rw[←heq]
      have hCmap':extend E z∈U:=hCmap ⟨hz.1.1,hz.2⟩
      have hGmap':extend G (extend E z)∈W:=hGmap ⟨hCmap',fun hh=>hEz ⟨i,hh.symm⟩⟩
      exact hDmap ⟨hGmap',fun hh=>hGz ⟨e i,hh.symm⟩⟩
  -- Reverse direction is identical, retaining the literal inverse labels.
  have hTwo:∀j,EndTo (B j) (A (e.symm j)) (extend H.symm):=by
    intro j V hV hVA
    obtain ⟨W,hW,hCW,hCmap⟩:=actual_collapse_inverse_end C hAN hAD (e.symm j) V hV hVA
    obtain ⟨U,hU,hDU,hGmap⟩:=he' j W hW hCW
    obtain ⟨O,hO,hBO,hDmap⟩:=actual_collapse_forward_end D hBN hBD hB j U hU hDU
    let Z:=⋃k:{k:Fin m//k≠j},B k.val
    have hZ:IsClosed Z:=isClosed_iUnion_of_finite fun k=>(hB k.val).isClosed
    refine ⟨O∩Zᶜ,hO.inter hZ.isOpen_compl,?_,?_⟩
    · intro z hz
      refine ⟨hBO hz,?_⟩
      intro hm
      obtain ⟨k,hk⟩:=mem_iUnion.1 hm
      exact disjoint_left.1 (hBD k.property) hk hz
    · intro z hz
      have hzY:z∈(⋃k,B k)ᶜ:=by
        intro hm
        obtain ⟨k,hk⟩:=mem_iUnion.1 hm
        by_cases hh:k=j
        · exact hz.2 (hh▸hk)
        · exact hz.1.2 (mem_iUnion.2 ⟨⟨k,hh⟩,hk⟩)
      have hFz:extend F z∈(range (D.pt hBN))ᶜ:=actual_extend_maps F hzY
      have hGz:extend G.symm (extend F z)∈(range (C.pt hAN))ᶜ:=actual_extend_maps G.symm hFz
      have heq:extend E.symm (extend G.symm (extend F z))=extend H.symm z:=by
        have hFeq:(⟨extend F z,hFz⟩:↥((range (D.pt hBN))ᶜ))=F ⟨z,hzY⟩:=Subtype.ext (extend_at F hzY)
        have hGzeq:(⟨extend G.symm (extend F z),hGz⟩:↥((range (C.pt hAN))ᶜ))=G.symm (F ⟨z,hzY⟩):=by
          apply Subtype.ext
          exact (extend_at G.symm hFz).trans (congrArg (fun w=>(G.symm w:ℂ)) hFeq)
        rw[extend_at E.symm hGz,hGzeq,extend_at H.symm hzY]
        change (E.symm (E (H.symm (F.symm (F ⟨z,hzY⟩)))):ℂ)=_
        rw[E.symm_apply_apply,F.symm_apply_apply]
      rw[←heq]
      have hDmap':extend F z∈U:=hDmap ⟨hz.1.1,hz.2⟩
      have hGmap':extend G.symm (extend F z)∈W:=hGmap ⟨hDmap',fun hh=>hFz ⟨j,hh.symm⟩⟩
      exact hCmap ⟨hGmap',fun hh=>hGz ⟨e.symm j,hh.symm⟩⟩
  exact ⟨e,hOne,hTwo⟩

end GeneralMultibrot.ActualPrimitiveCompactEndEquiv
