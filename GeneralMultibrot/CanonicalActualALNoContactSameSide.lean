/-
Private general-degree Multibrot AL6.3, zero-mark no-intermediate-
contact zero-essential case in the original MULTI-HOLE sewn
surface. A genuine physical one-hole neighborhood O of the
selected fine island contains no other old/fine obstacles.
Restrict only the compressed path to O, keeping original exact
coarse real endpoints via actual covering continuation. Construct
both genuine one-hole covers and compare each to original by
its own original path pinned real boundary map. The complete
actual marked physical ray census in O remains the only genuine
geometric input. Same/adjacent local sides transfer back exactly.
-/
module
public import GeneralMultibrot.CanonicalActualALNoContactClass
public import GeneralMultibrot.CanonicalActualFineZeroMarkTransfer
public import GeneralMultibrot.CanonicalActualALPullLocalSides
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2500000

/-- Two exact proper ordinary endpoint labels in one true side can
be surrounded by a compact, strictly enlarged mark-free interval. -/
theorem actual_same_side_padded_no_mark {M:Set ℝ}{a b x y:ℝ}
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)(hA:Disjoint M (Ioo a b)):
    ∃l u ε:ℝ,0<ε∧x∈Ioo l u∧y∈Ioo l u∧Disjoint M (Icc (l-ε) (u+ε)):=by
  let l:=(a+min x y)/2
  let u:=(b+max x y)/2
  let ε:=min (l-a) (b-u)/2
  have hpl:a<l:=by dsimp[l];linarith[lt_min hx.1 hy.1]
  have hl:l<min x y:=by dsimp[l];linarith[lt_min hx.1 hy.1]
  have hqu:u<b:=by dsimp[u];linarith[max_lt hx.2 hy.2]
  have hu:max x y<u:=by dsimp[u];linarith[max_lt hx.2 hy.2]
  have hε:0<ε:=half_pos (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))
  have hεp:ε<l-a:=(half_lt_self (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))).trans_le (min_le_left _ _)
  have hεq:ε<b-u:=(half_lt_self (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))).trans_le (min_le_right _ _)
  have hS:Icc (l-ε) (u+ε)⊆Ioo a b:=fun z hz=>⟨by linarith [hz.1,hεp],by linarith [hz.2,hεq]⟩
  exact ⟨l,u,ε,hε,⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hu⟩,
    ⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hu⟩,hA.mono_right hS⟩

/-- No intervening real mark gives the identical complete
consecutive side, including the true integer deck. -/
theorem actual_no_mark_same_side {M:Set ℝ}{a b c d x y:ℝ}
    (ha:a∈M)(hb:b∈M)(hc:c∈M)(hd:d∈M)
    (hA:Disjoint M (Ioo a b))(hB:Disjoint M (Ioo c d))(hx:x∈Ioo a b)(hy:y∈Ioo c d)
    (hNone:Disjoint M (Ioo (min x y) (max x y))):a=c∧b=d:=by
  have hOne:∀u∈Ioo (min x y) (max x y),u∈M→∀v∈Ioo (min x y) (max x y),v∈M→u=v:=
    fun z hz hzM=>False.elim (disjoint_left.mp hNone hzM hz)
  rcases actual_one_mark_same_or_adjacent ha hb hc hd hA hB hx hy hOne with h|h|h
  · exact h
  · have he:x<y:=hx.2.trans (h ▸ hy.1)
    have hB:b∈Ioo (min x y) (max x y):=by rw[min_eq_left he.le,max_eq_right he.le];exact ⟨hx.2,h ▸ hy.1⟩
    exact False.elim (disjoint_left.mp hNone hb hB)
  · have he:y<x:=hy.2.trans (h ▸ hx.1)
    have hh:d∈Ioo (min x y) (max x y):=by rw[min_eq_right he.le,max_eq_left he.le];exact ⟨hy.2,h ▸ hx.1⟩
    exact False.elim (disjoint_left.mp hNone hd hh)

/-- Actual global no-contact case. The original coarse hole K is
contained in the selected fine A, and a simply connected open
physical O contains A, no other earlier obstacle. The supplied
physical old rays are truly landed and form the complete coarse
phase marks, with distinct fine ordinary phases. Both original
proper representatives share the same physical image, and the
fine class is side-trivial or a hop. Conclusion is precisely
side-trivial/hop of the ORIGINAL coarse complete real labels.
-/
theorem actual_AL_no_contact_same_global_side {m:ℕ}{K A O Y Z:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (γ:Fin m→ℝ→ℂ)(γc:∀i,Continuous (γ i))(γzero:∀i,γ i 0∈K)
    (γone:∀i,γ i 1∈frontier O)(γmap:∀i,MapsTo (γ i) (Ioo 0 1) (O\A))
    (γout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)(γinj:∀i,InjOn (γ i) (Ioo 0 1))
    (q q':Fin m→ℂ)(hq:∀i,‖q i‖=1)(hq':∀i,‖q' i‖=1)
    (hFine:∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q i)))
    (hCoarse:∀i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q' i)))
    (hDistinct:Injective q)(MF MC:Set ℂ)(hFineMark:∀i,q i∈MF)(hCoarseMark:MC⊆range q')
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁:ℝ}
    (hFa:a₀∈RF.axisPhase ⁻¹' MF∧b₀∈RF.axisPhase ⁻¹' MF∧Disjoint (RF.axisPhase ⁻¹' MF) (Ioo a₀ b₀))
    (hFb:a₁∈RF.axisPhase ⁻¹' MF∧b₁∈RF.axisPhase ⁻¹' MF∧Disjoint (RF.axisPhase ⁻¹' MF) (Ioo a₁ b₁))
    (hCa:c₀∈RC.axisPhase ⁻¹' MC∧d₀∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo c₀ d₀))
    (hCb:c₁∈RC.axisPhase ⁻¹' MC∧d₁∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo c₁ d₁))
    (α:ProperIdealPath h 0 0 (Ioo a₀ b₀) (Ioo a₁ b₁))
    (β:ProperIdealPath k 0 0 (Ioo c₀ d₀) (Ioo c₁ d₁))
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t))
    (hSame:a₀=a₁∧b₀=b₁):
    c₀=c₁∧d₀=d₁:=by
  classical
  let v:I:=⟨1/2,by norm_num,by norm_num⟩
  have hv:v∈Ioo (0:I) 1:=by
    change (0:ℝ)<(1/2) ∧ (1/2:ℝ)<1
    constructor <;> norm_num
  obtain ⟨T,Td,Tm,Tp,Tv⟩:=C.af.lift (S h) (isOpen_S h) (convex_S h) P F.af.diff
    (fun z hz=>hZY (F.af.maps hz)) (α.path v) (α.interior v hv) (β.path v) (β.interior v hv) (hPhys v hv).symm
  have hT:∀t∈Ioo (0:I) 1,T (α.path t)=β.path t:=
    C.af.uniq isPreconnected_Ioo (Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
      β.path.continuous.continuousOn (Tm.comp α.interior)
      (fun t ht=>(Tp _ (α.interior t ht)).trans (hPhys t ht)) hv Tv
  obtain ⟨τ,hτ,hLow⟩:=F.af.low O (hO.mem_nhdsSet.mpr hAO)
  let l:=min (α.path 0).re (α.path 1).re-1
  let u:=max (α.path 0).re (α.path 1).re+1
  have hx:(α.path 0).re∈Ioo l u:=⟨by dsimp[l];linarith[min_le_left (α.path 0).re (α.path 1).re],
    by dsimp[u];linarith[le_max_left (α.path 0).re (α.path 1).re]⟩
  have hy:(α.path 1).re∈Ioo l u:=⟨by dsimp[l];linarith[min_le_right (α.path 0).re (α.path 1).re],
    by dsimp[u];linarith[le_max_right (α.path 0).re (α.path 1).re]⟩
  obtain ⟨α',β',ha₀,ha₁,hb₀,hb₁,hRect,hT'⟩:=actual_fine_gap_pinned_low_rectangle Td.continuousOn Tm α β hT hτ hx hy
  let g:ℝ→ℂ:=P∘(actualProperPath α').extend
  have hGm:MapsTo g (Ioo 0 1) (O\A):=by
    intro t ht
    change P ((actualProperPath α').extend t)∈O\A
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    have hi:⟨t,ht.1.le,ht.2.le⟩∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    exact ⟨hLow _ (α'.interior _ hi) (hRect _ hi).2.2,hZA (F.af.maps (α'.interior _ hi))⟩
  have hGpath:∀t∈Ioo (0:ℝ) 1,g t=Q ((actualProperPath β').extend t):=by
    intro t ht
    change P ((actualProperPath α').extend t)=Q ((actualProperPath β').extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    let t':I:=⟨t,ht.1.le,ht.2.le⟩
    have ht':t'∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    change P (α'.path t')=Q (β'.path t')
    exact (Tp _ (α'.interior t' ht')).symm.trans (congrArg Q (hT' t' ht'))
  have hGMap:MapsTo (actualProperPath α').extend (Ioo 0 1) (S h):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact α'.interior _ ⟨ht.1,ht.2⟩
  have hGc:ContinuousOn g (Ioo 0 1):=F.af.diff.continuousOn.comp (actualProperPath α').continuous_extend.continuousOn hGMap
  have hKnA:A.Nonempty:=hKn.mono hKA
  obtain ⟨P₀,h₀,F₀,hFibF,⟨RF₀⟩⟩:=actual_one_hole_universal_end EF hA hKnA hO hOs hOb hAO
  obtain ⟨Q₀,k₀,C₀,hFibC,⟨RC₀⟩⟩:=actual_one_hole_universal_end EC hK hKn hO hOs hOb (hKA.trans hAO)
  have hf₀:= (actual_reflected_general_phase RF (α'.path 0).re).comp (actual_proper_lower_start_limit α')
  have hf₁:= (actual_reflected_general_phase RF (α'.path 1).re).comp (actual_proper_lower_finish_limit α')
  have hc₀:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase (β'.path 0).re)):=by
    refine ((actual_reflected_general_phase RC (β'.path 0).re).comp (actual_proper_lower_start_limit β')).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht;exact congrArg θ (hGpath t ht).symm
  have hc₁:Tendsto (θ∘g) (𝓝[<] (1:ℝ)) (𝓝 (RC.axisPhase (β'.path 1).re)):=by
    refine ((actual_reflected_general_phase RC (β'.path 1).re).comp (actual_proper_lower_finish_limit β')).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht;exact congrArg θ (hGpath t ht).symm
  obtain ⟨α₀,_,_,hαP⟩:=actual_one_hole_path_from_physical (hO.sdiff hA.isClosed) EF (fun _ hz=>hz.2)
    F₀.af RF₀ hFibF hGc hGm (RF.axisPhase_norm _) (RF.axisPhase_norm _) hf₀ hf₁
  obtain ⟨β₀,_,_,hβP⟩:=actual_one_hole_path_from_physical (hO.sdiff hK.isClosed) EC (fun _ hz=>hz.2)
    C₀.af RC₀ hFibC hGc (fun t ht=>⟨(hGm ht).1,fun he=>(hGm ht).2 (hKA he)⟩)
    (RC.axisPhase_norm _) (RC.axisPhase_norm _) hc₀ hc₁
  obtain ⟨DF⟩:=actual_end_transport (Y:=O\A) (J:=id) EF (fun _ hz=>hz.2) hZA F₀ F differentiableOn_id
    (fun _ hz=>hOZ hz) (show (univ:Set ℂ)∈𝓝ˢ A from univ_mem) (fun _ _=>rfl)
  obtain ⟨DC⟩:=actual_end_transport (Y:=O\K) (J:=id) EC (fun _ hz=>hz.2) hYK C₀ C differentiableOn_id
    (fun _ hz=>hOY hz) (show (univ:Set ℂ)∈𝓝ˢ K from univ_mem) (fun _ _=>rfl)
  have haPhys:∀t∈Ioo (0:I) 1,P₀ (α₀.path t)=P (α'.path t):=by
    intro t ht;rw [hαP t ht];change P ((actualProperPath α').extend (t:ℝ))=P (α'.path t)
    rw [Path.extend_apply _ t.2]
    rfl
  have hbPhys:∀t∈Ioo (0:I) 1,Q₀ (β₀.path t)=Q (β'.path t):=by
    intro t ht;rw [hβP t ht,hGpath _ ht];rw [Path.extend_apply _ t.2]
    rfl
  obtain ⟨f,fm,fs,fa₀,fa₁,hFM⟩:=actual_AL_one_hole_rep_mark_map F₀.af F.af RF₀ RF DF α₀ α' haPhys MF
  obtain ⟨j,jm,js,jb₀,jb₁,hCM⟩:=actual_AL_one_hole_rep_mark_map C₀.af C.af RC₀ RC DC β₀ β' hbPhys MC
  obtain ⟨LF⟩:=actual_AL_pull_local_side_pair α₀ (M:=RF₀.axisPhase ⁻¹' MF) (N:=RF.axisPhase ⁻¹' MF) fm fs hFM hFa hFb
    (fa₀.symm ▸ α'.start.1) (fa₁.symm ▸ α'.finish.1)
  obtain ⟨LC⟩:=actual_AL_pull_local_side_pair β₀ (M:=RC₀.axisPhase ⁻¹' MC) (N:=RC.axisPhase ⁻¹' MC) jm js hCM hCa hCb
    (jb₀.symm ▸ β'.start.1) (jb₁.symm ▸ β'.finish.1)
  have hMarks(i:Fin m):=RF₀.axisPhase_onto_sphere (hq i)
  choose a ha using hMarks
  have hFine₀(i:Fin m):Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RF₀.axisPhase (a i))):=by rw [ha];exact hFine i
  have hDistinct₀:Injective (fun i=>RF₀.axisPhase (a i)):=by intro i l he;apply hDistinct;simpa [ha] using he
  have hFineMark₀:∀i,∀n:ℤ,a i+n∈RF₀.axisPhase ⁻¹' MF:=by
    intro i n;change RF₀.axisPhase (a i+n)∈MF;rw [RF₀.axisPhase_period,ha];exact hFineMark i
  have hCoarse₀:∀x∈RC₀.axisPhase ⁻¹' MC,∃i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RC₀.axisPhase x)):=by
    intro x hx
    obtain ⟨i,hi⟩:=hCoarseMark hx
    exact ⟨i,hi ▸ hCoarse i⟩
  have hLocPhys:∀t∈Ioo (0:I) 1,P₀ (LF.rep.path t)=Q₀ (LC.rep.path t):=by
    intro t ht;rw [LF.eqpath,LC.eqpath,hαP t ht,hβP t ht]
  have hSame':LF.a'=LF.c'∧LF.b'=LF.d':=⟨fm.injective (by rw[LF.ha,LF.hc,hSame.1]),
    fm.injective (by rw[LF.hb,LF.hd,hSame.2])⟩
  have hx':(LF.rep.path 1).re∈Ioo LF.a' LF.b':=by exact ⟨by linarith [hSame'.1,LF.rep.finish.1.1],by linarith [hSame'.2,LF.rep.finish.1.2]⟩
  obtain ⟨p,q,ε,hε,hx,hy,hNone⟩:=actual_same_side_padded_no_mark LF.rep.start.1 hx' LF.free0
  have hLoc:=actual_AL_fine_zero_mark_coarse_transfer hK hA hO hKA hAO EC EF C₀.af F₀.af RC₀ RF₀ hFibC hFibF
    γ γc γzero γone γmap γout γinj a hFine₀ hDistinct₀ (RF₀.axisPhase ⁻¹' MF) (RC₀.axisPhase ⁻¹' MC)
    hFineMark₀ hCoarse₀ LF.rep LC.rep hLocPhys hε hx hy hNone
  have hEq:=actual_no_mark_same_side LC.ma LC.mb LC.mc LC.md LC.free0 LC.free1 LC.rep.start.1 LC.rep.finish.1 hLoc
  exact ⟨LC.ha.symm.trans ((congrArg j hEq.1).trans LC.hc),
    LC.hb.symm.trans ((congrArg j hEq.2).trans LC.hd)⟩

end GeneralMultibrot.CanonicalFullContinuum
