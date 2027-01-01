/- Recovered generic physical core partition prerequisites specialized
to the literal corrected map. Reconstructed proof, not yet rechecked. -/
module
public import GeneralMultibrot.ActualPrimitiveGenericCoreNesting
public import GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import GeneralMultibrot.ActualPrimitiveCycleIndex
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.LevinStrict
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveGenericCoreNesting
open GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveCycleIndex
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoCoreParts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem actual_pseudo_finite_for_parts {d:ℕ}(hd:0<d){c:ℂ}{φ:ℂ≃ₜℂ}
    (n:ℕ){S:Set ℂ}(hS:S.Finite):
    (((criticalIter d c∘φ)^[n])⁻¹' S).Finite:=by
  induction n with
  |zero=>simpa using hS
  |succ n ih=>
    rw[iterate_succ,preimage_comp,preimage_comp]
    exact (GeneralMultibrot.Levin.finite_preimage_finset hd c ih).preimage φ.injective.injOn

theorem actual_pseudo_iterate_finite_preimage {d:ℕ}(hd:0<d){c:ℂ}{φ:ℂ≃ₜℂ}
    (n:ℕ){S:Set ℂ}(hS:S.Finite):
    (((criticalIter d c∘φ)^[n])⁻¹' S).Finite:=
  actual_pseudo_finite_for_parts hd n hS

theorem actual_pseudo_phase_isolation {d p:ℕ}[NeZero p]{c:ℂ}
    (φ:ℂ≃ₜℂ)(hd:2≤d)(hφ0:φ 0=0)(K:Fin p→Set ℂ)
    (hCompact:∀i,IsCompact (K i))
    (hDis:∀{i j},i≠j→Disjoint (K i) (K j))
    (hZ:(0:ℂ)∈K (phase 0))
    (hMap:∀i,(criticalIter d c∘φ) ''K i=K (next i))
    (hComplete:(criticalIter d c∘φ)⁻¹'K (next (phase 0))=K (phase 0))
    (hRegular:∀i,i≠phase 0→InjOn (criticalIter d c∘φ) (K i)):
    ∃V:Set ℂ,IsOpen V∧(⋃i,K i)=(criticalIter d c∘φ)⁻¹'(⋃i,K i)∩V:=by
  apply actual_phase_union_isolated (actual_pseudo_proper_for_parts hd c φ).continuous
    K next hCompact (fun _ _ h=>hDis h) hMap
  intro i
  by_cases hi:i=phase 0
  · subst i
    exact ⟨univ,isOpen_univ,by rw[inter_univ,hComplete]⟩
  · apply actual_compact_section_isolated (actual_pseudo_proper_for_parts hd c φ).continuous
      (hCompact i) (hMap i) (hRegular i hi)
    intro z hz
    apply actual_pseudo_local_injective_for_parts hd c φ hφ0
    intro he
    exact disjoint_left.1 (hDis hi) hz (he.symm▸hZ)

/-- Every actual full inverse domain containing the finite critical orbit
is again open, bounded, connected and full. -/
theorem actual_pseudo_full_preimage_geometry {d:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}
    (hφ0:φ 0=0){O:Set ℂ}(hOo:IsOpen O)(hOc:IsConnected O)
    (hOb:IsBounded O)(hOf:IsPreconnected Oᶜ)
    (n:ℕ)(hValues:actualPseudoValues (criticalIter d c∘φ) n⊆O):
    IsOpen (((criticalIter d c∘φ)^[n])⁻¹'O)∧
    IsConnected (((criticalIter d c∘φ)^[n])⁻¹'O)∧
    IsBounded (((criticalIter d c∘φ)^[n])⁻¹'O)∧
    IsPreconnected (((criticalIter d c∘φ)^[n])⁻¹'O)ᶜ:=by
  let F:=criticalIter d c∘φ
  have hF:=actual_pseudo_proper_for_parts hd c φ
  have hFo:=actual_pseudo_open_for_parts hd c φ
  induction n with
  |zero=>simpa using And.intro hOo (And.intro hOc (And.intro hOb hOf))
  |succ n ih=>
    obtain ⟨hVo,hVc,hVb,hVf⟩:=ih (fun z hz=>by
      apply hValues; obtain ⟨i,hi,rfl⟩:=hz;exact ⟨i,⟨hi.1,by have:=hi.2;omega⟩,rfl⟩)
    let V:=F^[n]⁻¹'O
    have hFc:F 0=c:=by change criticalIter d c (φ 0)=c;rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
    have hc:c∈V:=by
      change F^[n] c∈O
      rw[←hFc,←iterate_succ_apply]
      exact hValues ⟨n+1,⟨by omega,le_rfl⟩,rfl⟩
    have hWc:IsConnected (F⁻¹'V):=by
      have h0:0∈F⁻¹'V:=by change F 0∈V;rw[hFc];exact hc
      have he:connectedComponentIn (F⁻¹'V) 0=F⁻¹'V:=by
        refine (connectedComponentIn_subset _ _).antisymm ?_
        intro z hz
        obtain ⟨w,hw,he⟩:c∈F '' connectedComponentIn (F⁻¹'V) z:=by
          rw[actual_open_component_onto hF hFo hVo hVc.isPreconnected hz];exact hc
        have hw0:w=0:=by
          have h: (φ w)^d=0:=by change (φ w)^d+c=c at he;linear_combination he
          exact φ.injective ((pow_eq_zero_iff (by omega:d≠0)).1 h |>.trans hφ0.symm)
        rw[hw0] at hw
        rw[←connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hz
      exact ⟨⟨0,h0⟩,he▸isPreconnected_connectedComponentIn⟩
    have hWo:IsOpen (F⁻¹'V):=hVo.preimage hF.continuous
    have hWb:IsBounded (F⁻¹'V):=(hF.isCompact_preimage hVb.isCompact_closure).isBounded.subset (preimage_mono subset_closure)
    obtain ⟨x,hx⟩:=hWc.nonempty
    have hComp:connectedComponentIn (F⁻¹'V) x=F⁻¹'V:=
      (connectedComponentIn_subset _ _).antisymm (hWc.isPreconnected.subset_connectedComponentIn hx (Subset.rfl))
    have hWf:IsPreconnected (F⁻¹'V)ᶜ:=by
      rw[←hComp]
      exact actual_open_preimage_component_full hF.continuous hFo hVo hVb hVf (hWb.subset (connectedComponentIn_subset _ _))
    rw[iterate_succ,preimage_comp]
    exact ⟨hWo,hWc,hWb,hWf⟩
end GeneralMultibrot.ActualPrimitivePseudoCoreParts
