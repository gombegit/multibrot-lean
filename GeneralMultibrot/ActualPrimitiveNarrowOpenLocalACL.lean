/- Exact previously checked baseline proof with narrower direct QC/ACL imports and a distinct namespace. -/
/- The genuine ACL of global QC maps gives local line absolute
continuity on any true open set covered by their local germs,
simultaneously on almost every horizontal/vertical line. The
countable cover is actual Lindelöf, not a finite smoothness assumption. -/
module
public import NoWanderingDomains.QC.LengthArea.ReverseLengthArea
public import NoWanderingDomains.QC.LengthArea.LengthAreaInverse
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import NoWanderingDomains.QC.LengthArea.ReverseLengthAreaEnergy
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
namespace GeneralMultibrot.ActualPrimitiveNarrowOpenLocalACL
set_option maxHeartbeats 2500000

theorem actual_local_ACL_of_QC_germs {H:ℂ→ℂ}{O:Set ℂ}(hO:IsOpen O)
    (hLocal:∀z∈O,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]H):
    (∀ᵐ y:ℝ,∀x:ℝ,(⟨x,y⟩:ℂ)∈O→
      ∃p q:ℝ,p<x∧x<q∧AbsolutelyContinuousOnInterval (fun t:ℝ=>H ⟨t,y⟩) p q)∧
    (∀ᵐ x:ℝ,∀y:ℝ,(⟨x,y⟩:ℂ)∈O→
      ∃p q:ℝ,p<y∧y<q∧AbsolutelyContinuousOnInterval (fun t:ℝ=>H ⟨x,t⟩) p q):=by
  classical
  by_cases hEmpty:O.Nonempty
  · letI:Nonempty O:=⟨⟨hEmpty.choose,hEmpty.choose_spec⟩⟩
    have hL:∀z:O,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 (z:ℂ)]H:=
      fun z=>hLocal z z.2
    choose g b hg heq using hL
    have hU(z:O):∃U:Set ℂ,U⊆{w|g z w=H w}∧IsOpen U∧(z:ℂ)∈U:=
      _root_.mem_nhds_iff.mp (heq z)
    choose U hEq hUo hUmem using hU
    have hCover:O⊆⋃z:O,U z:=fun z hz=>mem_iUnion.2 ⟨⟨z,hz⟩,hUmem ⟨z,hz⟩⟩
    obtain ⟨F,hF⟩:=(HereditarilyLindelofSpace.isLindelof O).indexed_countable_subcover
      U hUo hCover
    have hBox(n:ℕ):
        (∀ᵐ y:ℝ,∀p q:ℝ,AbsolutelyContinuousOnInterval (fun t:ℝ=>g (F n) ⟨t,y⟩) p q)∧
        (∀ᵐ x:ℝ,∀p q:ℝ,AbsolutelyContinuousOnInterval (fun t:ℝ=>g (F n) ⟨x,t⟩) p q):=by
      have hK:1≤(b (F n)).K:=(b (F n)).one_le_K
      have hNorm:=(GeneralMultibrot.ActualAKLSLocalQCGlobal.normInf_bound_of_K_le hK
        (le_rfl:(b (F n)).K≤(b (F n)).K))
      have hG:=NoWanderingDomains.isQCGeometric_of_isQCAnalytic hK hNorm (hg (F n))
      obtain ⟨gx,gy,hX,hY,_,_⟩:=hG.exists_acl_memLp_sliceGradient
      exact ⟨hX.mono (fun _ h=>h.1),hY.mono (fun _ h=>h.1)⟩
    constructor
    · have hALL:=ae_all_iff.2 (fun n=>(hBox n).1)
      filter_upwards [hALL] with y hy
      intro x hx
      obtain ⟨n,hn⟩:=mem_iUnion.mp (hF hx)
      let l:ℝ→ℂ:=fun t=>⟨t,y⟩
      have hl:Continuous l:=by
        have e:l=(fun t:ℝ=>(t:ℂ)+(y:ℂ)*I):=by funext t;apply Complex.ext <;> simp [l]
        rw [e];fun_prop
      have hOpen:IsOpen (l ⁻¹' U (F n)):=(hUo _).preimage hl
      obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.mp hOpen x hn
      refine ⟨x-r/2,x+r/2,by linarith,by linarith,(hy n _ _).congr ?_⟩
      intro t ht
      have hB:t∈ball x r:=by
        rw [mem_ball,Real.dist_eq,abs_lt]
        rw [uIcc_of_le (by linarith:x-r/2≤x+r/2)] at ht
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact hEq _ (hR hB)
    · have hALL:=ae_all_iff.2 (fun n=>(hBox n).2)
      filter_upwards [hALL] with x hx
      intro y hy
      obtain ⟨n,hn⟩:=mem_iUnion.mp (hF hy)
      let l:ℝ→ℂ:=fun t=>⟨x,t⟩
      have hl:Continuous l:=by
        have e:l=(fun t:ℝ=>(x:ℂ)+(t:ℂ)*I):=by funext t;apply Complex.ext <;> simp [l]
        rw [e];fun_prop
      have hOpen:IsOpen (l ⁻¹' U (F n)):=(hUo _).preimage hl
      obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.mp hOpen y hn
      refine ⟨y-r/2,y+r/2,by linarith,by linarith,(hx n _ _).congr ?_⟩
      intro t ht
      have hB:t∈ball y r:=by
        rw [mem_ball,Real.dist_eq,abs_lt]
        rw [uIcc_of_le (by linarith:y-r/2≤y+r/2)] at ht
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact hEq _ (hR hB)
  · have h:O=∅:=not_nonempty_iff_eq_empty.mp hEmpty
    simp [h]

end GeneralMultibrot.ActualPrimitiveNarrowOpenLocalACL
