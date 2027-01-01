/- Genuine compact injective circle thickening: combine local
holomorphic inverses at diagonal pairs with separated images at
off-diagonal pairs, then use one product compactness argument.
No global injectivity of the analytic continuation is assumed. -/
module
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.ActualJordanCollarFilling

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualJordanCollarFilling
namespace GeneralMultibrot.ActualAKLSCompactCollarInj
set_option maxHeartbeats 2500000

theorem actual_compact_inj_neighborhood {U K:Set ℂ}{f:ℂ→ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)(hf:ContinuousOn f U)(hKi:InjOn f K)
    (hLoc:∀z∈K,∃V:Set ℂ,IsOpen V∧z∈V∧V⊆U∧InjOn f V):
    ∃δ>0,thickening δ K⊆U∧InjOn f (thickening δ K):=by
  classical
  choose V hVo hVz hVU hVi using hLoc
  let D:Set (ℂ × ℂ):=⋃ z:K,(V z z.2)×ˢ(V z z.2)
  have hDo:IsOpen D:=isOpen_iUnion fun z=>(hVo z z.2).prod (hVo z z.2)
  let N:Set (ℂ × ℂ):=(U×ˢU)∩{p:ℂ × ℂ|f p.1≠f p.2}
  have hNo:IsOpen N:=by
    have hC₁:ContinuousOn (fun p:ℂ × ℂ=>f p.1) (U×ˢU):=hf.comp continuous_fst.continuousOn (fun p hp=>hp.1)
    have hC₂:ContinuousOn (fun p:ℂ × ℂ=>f p.2) (U×ˢU):=hf.comp continuous_snd.continuousOn (fun p hp=>hp.2)
    have hco:ContinuousOn (fun p:ℂ × ℂ=>(f p.1,f p.2)) (U×ˢU):=hC₁.prodMk hC₂
    exact hco.isOpen_inter_preimage (hU.prod hU) isClosed_diagonal.isOpen_compl
  let O:=D∪N
  have hOo:IsOpen O:=hDo.union hNo
  have hKO:K×ˢK⊆O:=by
    intro p hp
    by_cases h:p.1=p.2
    · refine Or.inl (mem_iUnion.2 ⟨⟨p.1,hp.1⟩,hVz p.1 hp.1,?_⟩)
      change p.2∈V p.1 hp.1
      exact Eq.mp (congrArg (fun w:ℂ=>w∈V p.1 hp.1) h) (hVz p.1 hp.1)
    · exact Or.inr ⟨⟨hKU hp.1,hKU hp.2⟩,fun he=>h (hKi hp.1 hp.2 he)⟩
  obtain ⟨δ,hδ,hDO⟩:=(hK.prod hK).exists_thickening_subset_open hOo hKO
  obtain ⟨e,he,hEU⟩:=hK.exists_thickening_subset_open hU hKU
  let t:=min δ e
  have ht:0<t:=lt_min hδ he
  refine ⟨t,ht,?_,?_⟩
  · exact (thickening_mono (min_le_right _ _) K).trans hEU
  · intro z hz w hw hEq
    obtain ⟨x,hx,hxz⟩:=Metric.mem_thickening_iff.1 hz
    obtain ⟨y,hy,hyw⟩:=Metric.mem_thickening_iff.1 hw
    have hM:(z,w)∈thickening δ (K×ˢK):=Metric.mem_thickening_iff.2
      ⟨(x,y),⟨hx,hy⟩,by
        rw [Prod.dist_eq]
        exact max_lt (hxz.trans_le (min_le_left _ _)) (hyw.trans_le (min_le_left _ _))⟩
    rcases hDO hM with h|h
    · obtain ⟨q,hq⟩:=mem_iUnion.1 h
      exact hVi q q.2 hq.1 hq.2 hEq
    · exact False.elim (h.2 hEq)

theorem actual_analytic_circle_thickening {U:Set ℂ}{f:ℂ→ℂ}
    (hU:IsOpen U)(hS:sphere (0:ℂ) 1⊆U)(hf:DifferentiableOn ℂ f U)
    (hFi:InjOn f (sphere (0:ℂ) 1))
    (hDer:∀z∈sphere (0:ℂ) 1,deriv f z≠0):
    ∃e>0,e<1 ∧ {z:ℂ|1-e<‖z‖∧‖z‖<1+e}⊆U∧
      InjOn f {z:ℂ|1-e<‖z‖∧‖z‖<1+e}:=by
  have hLocal(z:ℂ)(hz:z∈sphere (0:ℂ) 1):∃V:Set ℂ,IsOpen V∧z∈V∧V⊆U∧InjOn f V:=by
    have hA:=hf.analyticAt (hU.mem_nhds (hS hz))
    obtain ⟨g,_,_,_,hL,_⟩:=GeneralMultibrot.UnboundedPLYLin.exists_local_inverse hA rfl
      hA.differentiableAt.hasDerivAt (hDer z hz)
    obtain ⟨V,hEq,hVo,hVz⟩:=_root_.mem_nhds_iff.mp hL
    exact ⟨V∩U,hVo.inter hU,⟨hVz,hS hz⟩,inter_subset_right,
      fun z hz w hw he=>by rw [←hEq hz.1,←hEq hw.1,he]⟩
  obtain ⟨δ,hδ,hU',hI⟩:=actual_compact_inj_neighborhood hU
    (isCompact_sphere (0:ℂ) 1) hS hf.continuousOn hFi hLocal
  have hOpen:IsOpen (thickening δ (sphere (0:ℂ) 1)):=isOpen_thickening
  have hSub:sphere (0:ℂ) 1⊆thickening δ (sphere (0:ℂ) 1):=self_subset_thickening hδ _
  obtain ⟨e,he,he1,hE⟩:=actual_annular_thickening hOpen hSub
  exact ⟨e,he,he1,hE.trans hU',hI.mono hE⟩

end GeneralMultibrot.ActualAKLSCompactCollarInj
