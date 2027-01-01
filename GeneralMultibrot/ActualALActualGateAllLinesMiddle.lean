/- Simultaneous actual full-cover gate avoidance. The individual
comparison is for EACH lifted standard line, not merely each
physical cut. Thus whole proper vertical-class equivalence suffices
without assuming a single horizontal representative avoiding an
entire physical line. Keep the exact two horizontal collar regions.
Recovered source pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALLiftedGateCollarNonseparation
public import GeneralMultibrot.CanonicalActualProperSimultaneousMiddle

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualStripStandardAvoidance
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5200000

theorem actual_AL_gate_all_lines_middle {ι κ:Type*}[Finite κ]
    {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y)(a:Arc P h){out:ι}(hae:a.e≠out)(haf:a.f≠out)
    (β₀:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {τ υ:ℝ}(hτ:0<τ)(hτh:τ<h a.e)(hυ:0<υ)(hυh:υ<h a.f)
    (ℓ:κ→ℝ→Y)(hℓ:∀j,IsClosedEmbedding (ℓ j))
    (hDis:∀i j,i≠j→Disjoint (range (ℓ i)) (range (ℓ j)))
    (hEach:∀i:κ,∃D E:Arc P h,D.Eqv E∧D.f=out∧D.e≠out∧
      ∃α:ProperIdealPath (h D.e) 0 (h D.e) univ D.J,
      ∃β:ProperIdealPath (h E.e) 0 (h E.e) univ E.J,
      (P D.e∘α.path) '' Ioo (0:I) 1=Subtype.val '' range (ℓ i)∧
      InjOn (P E.e∘β.path) (Ioo (0:I) 1)∧
      Disjoint ((P a.e∘β₀.path) '' Ioo (0:I) 1) ((P E.e∘β.path) '' Ioo (0:I) 1)):
    ∃u:S (h a.e),(u:ℂ)∈S τ∧∃v:S (h a.e),a.T v∈S υ∧
      ∃γ:Path u v,∀t,((H.af a.e).maps.restrict:S (h a.e)→Y) (γ t)∉⋃j,range (ℓ j):=by
  classical
  let U:Set (S (h a.e)):=(Subtype.val:S (h a.e)→ℂ) ⁻¹' S τ
  let V:Set (S (h a.e)):=(fun z:S (h a.e)=>a.T z) ⁻¹' S υ
  have hUo:IsOpen U:=(isOpen_S _).preimage continuous_subtype_val
  have hVo:IsOpen V:=(isOpen_S _).preimage
    (continuousOn_iff_continuous_domRestrict.mp a.L.d.continuousOn)
  have hSubU:S τ⊆S (h a.e):=fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have hSubV:S υ⊆S (h a.f):=fun z hz=>⟨hz.1,hz.2.trans hυh⟩
  let f:S τ→S (h a.e):=fun z=>⟨z,hSubU z.2⟩
  let g:S υ→S (h a.e):=fun z=>⟨a.T' z,a.L.m' (hSubV z.2)⟩
  have hUeq:U=range f:=by
    ext z;constructor
    · intro hz;exact ⟨⟨z,hz⟩,Subtype.ext rfl⟩
    · rintro ⟨w,rfl⟩;exact w.2
  have hVeq:V=range g:=by
    ext z;constructor
    · intro hz;exact ⟨⟨a.T z,hz⟩,Subtype.ext (a.L.l z z.2)⟩
    · rintro ⟨w,rfl⟩;change a.T (a.T' w)∈S υ;rw [a.L.r _ (hSubV w.2)];exact w.2
  haveI:PreconnectedSpace (S τ):=isPreconnected_iff_preconnectedSpace.mp (convex_S τ).isPreconnected
  haveI:PreconnectedSpace (S υ):=isPreconnected_iff_preconnectedSpace.mp (convex_S υ).isPreconnected
  have hf:Continuous f:=continuous_subtype_val.subtype_mk _
  have hg:Continuous g:=((continuousOn_iff_continuous_domRestrict.mp (a.L.d'.continuousOn.mono hSubV))).subtype_mk _
  have hUc:IsPreconnected U:=hUeq.symm ▸ isPreconnected_range hf
  have hVc:IsPreconnected V:=hVeq.symm ▸ isPreconnected_range hg
  let u:S τ:=⟨(τ/2:ℝ)*Complex.I,by simp [S,hτ,half_pos hτ,half_lt_self hτ]⟩
  let v:S υ:=⟨(υ/2:ℝ)*Complex.I,by simp [S,hυ,half_pos hυ,half_lt_self hυ]⟩
  have hUn:U.Nonempty:=hUeq.symm ▸ ⟨f u,mem_range_self u⟩
  have hVn:V.Nonempty:=hVeq.symm ▸ ⟨g v,mem_range_self v⟩
  let K:=actual_plane_canonical_strip (H.pos a.e)
  let pp:=actualPlaneProjection H a.e
  have hpp:IsCoveringMap pp:=(H.af a.e).actual_cover hY |>.comp_homeomorph K
  let U':=K.symm '' U
  let V':=K.symm '' V
  have hUo':IsOpen U':=K.symm.isOpenMap _ hUo
  have hVo':IsOpen V':=K.symm.isOpenMap _ hVo
  have hUc':IsPreconnected U':=hUc.image _ K.symm.continuous.continuousOn
  have hVc':IsPreconnected V':=hVc.image _ K.symm.continuous.continuousOn
  obtain ⟨e,hProj,_,hEDis,hLF,hUnion⟩:=actual_lifted_line_system pp ℓ hpp hℓ hDis
  have hEachLift(k:LiftIndex pp ℓ):((U'∩positive e k).Nonempty∧(V'∩positive e k).Nonempty)∨
      ((U'∩negative e k).Nonempty∧(V'∩negative e k).Nonempty):=by
    obtain ⟨D,E,hEq,hDf,hDe,α,β,hTrace,hβI,hAvoid⟩:=hEach k.1
    obtain ⟨u,hu,v,hv,γ,hγ⟩:=actual_AL_lifted_gate_collar_join H a hae haf β₀ hτ hυ
      ℓ hℓ e hProj hEDis hLF hUnion k D E hEq hDf hDe α β hTrace hβI hAvoid
    have hu':u∈U':=⟨K u,hu,K.symm_apply_apply _⟩
    have hv':v∈V':=⟨K v,hv,K.symm_apply_apply _⟩
    have hClear:range γ⊆(line e k)ᶜ:=by rintro _ ⟨t,rfl⟩;exact hγ t
    have hCon:IsPreconnected (range γ):=isPreconnected_range γ.continuous
    have hUP:u∈range γ:=⟨0,γ.source⟩
    have hVP:v∈range γ:=⟨1,γ.target⟩
    have hCover:range γ⊆positive e k∪negative e k:=by rw [side_cover];exact hClear
    rcases hCover hUP with hp|hn
    · have hStay:=hCon.subset_left_of_subset_union (positive_open e k) (negative_open e k) (side_disjoint e k) hCover ⟨u,hUP,hp⟩
      exact Or.inl ⟨⟨u,hu',hp⟩,⟨v,hv',hStay hVP⟩⟩
    · have hStay:=hCon.subset_left_of_subset_union (negative_open e k) (positive_open e k) (side_disjoint e k).symm
          (by rw [union_comm];exact hCover) ⟨u,hUP,hn⟩
      exact Or.inr ⟨⟨u,hu',hn⟩,⟨v,hv',hStay hVP⟩⟩
  obtain ⟨u,⟨u',hu,rfl⟩,v,⟨v',hv,rfl⟩,γ,hγ⟩:=actual_path_avoiding_all_lines e hLF hEDis
    hUo' hUc' (hUn.image _) hVo' hVc' (hVn.image _) hEachLift
  let η:=γ.map K.continuous
  have hA:K (K.symm u')=u':=K.apply_symm_apply _
  have hB:K (K.symm v')=v':=K.apply_symm_apply _
  refine ⟨u',hu,v',hv,η.cast hA.symm hB.symm,?_⟩
  intro t he
  have ht:=hγ t
  change γ t∉⋃k,line e k at ht
  rw [hUnion] at ht
  exact ht he

end GeneralMultibrot.ActualALMeasuredSelection
