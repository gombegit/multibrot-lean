/- Exact completion/pinning for a model marked pair, without quantitative width premise. Reconstructed source pending fresh kernel check. -/
module
public import GeneralMultibrot.ActualALIntrinsicMarkedPair
public import GeneralMultibrot.ActualALGeneralHPCompletion
public import GeneralMultibrot.ActualALIncreasingAccessibleSelection
public import GeneralMultibrot.CanonicalActualFarProperPathTransport

@[expose] public section
open Set Filter Topology Function Complex Bornology unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization GeneralMultibrot.CanonicalActualFarMarkIdentity
open GeneralMultibrot.ActualALIncreasingAccessibleSelection
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

theorem actual_AL_completed_general_HP_marked_rep
    {x:IntrinsicClass P h b}(J:IntrinsicMarkedPair H num r hr hm base x)
    (Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm))
    {l u:ℂ}
    (C:CompletedGeneralHPPath H (J.first.pickedPoint Q) (J.last.pickedPoint Q) l u):
    actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x C.γ.toContinuousMap:=by
  let S₀:=actualIncreasingSidePartition num r hr hm
  have hClass:=J.exactClass
  have hHP:MapsTo C.ω.extend (Ioo (0:ℝ) 1) upperHP:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (C.inHP _ ht).1
  cases x with
  | inl z=>
    obtain ⟨D,hD,a,c,haL,haU,hcL,hcU,v,hv,T,T',L,hA,hB⟩:=hClass
    let ξ:=Q.pick D.arc.e a+(D.lx:ℝ)
    let η:=Q.pick D.arc.f c+(D.rx:ℝ)
    let g:=T'∘sl (h base)∘C.ω.extend
    have hAId:(J.first.pickedPoint Q).e=D.arc.e:=by rw [hA] <;> rfl
    have hBId:(J.last.pickedPoint Q).e=D.arc.f:=by rw [hB] <;> rfl
    have hAT:(J.first.pickedPoint Q).T'=T':=by rw [hA] <;> rfl
    have hBT:(J.last.pickedPoint Q).T'=D.arc.T∘T':=by rw [hB] <;> rfl
    have hX:(J.first.pickedPoint Q).mark=ξ:=by rw [hA] <;> rfl
    have hY:(J.last.pickedPoint Q).mark=η:=by rw [hB] <;> rfl
    have hLow₀:=C.low₀
    rw [hAId,hAT,hX] at hLow₀
    have hLow₁:=C.low₁
    rw [hBId,hBT,hY] at hLow₁
    have hmG:MapsTo g (Ioo (0:ℝ) 1) (S (h D.arc.e)):=
      L.m'.comp ((sl_maps (H.pos base)).comp hHP)
    have hcG:ContinuousOn g (Ioo (0:ℝ) 1):=L.d'.continuousOn.comp
      ((sl_diff _).continuousOn.comp C.ω.continuous_extend.continuousOn hHP)
      ((sl_maps (H.pos base)).comp hHP)
    have hLim₀:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (ξ:ℂ)):=hLow₀.mono_right nhdsWithin_le_nhds
    have hLim₁:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 ((v η:ℂ)+h D.arc.e*Complex.I)):=by
      refine (((hv η).mono_right nhdsWithin_le_nhds).comp hLow₁).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact D.arc.L.l _ (hmG ht)
    obtain ⟨β,hβ0,hβ1,hβ⟩:=actual_complete_strip_path (e:=0) (f:=h D.arc.e)
      hcG hmG hLim₀ hLim₁ (by simp) (by simp)
    have hPhysical:∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=C.γ t:=by
      intro t ht
      rw [hβ t ht,C.literal t ht]
      change P D.arc.e (T' (sl (h base) (C.ω.extend (t:ℝ))))=
        P base (sl (h base) (C.ω t))
      rw [Path.extend_apply _ t.property]
      exact L.symm.c _ (sl_maps (H.pos base) (C.inHP t ht).1)
    have hξ:ξ∈Ioo (paddedLo num r D.arc.e D.left+D.lx) (paddedHi num r D.arc.e D.left+D.lx):=by
      have hh:=Q.mem D.arc.e a
      change Q.pick D.arc.e a∈Ioo (S₀.lo D.arc.e a) (S₀.hi D.arc.e a) at hh
      rw [haL,haU] at hh
      exact ⟨by dsimp [ξ];linarith [hh.1],by dsimp [ξ];linarith [hh.2]⟩
    have hη:η∈Ioo (paddedLo num r D.arc.f D.right+D.rx) (paddedHi num r D.arc.f D.right+D.rx):=by
      have hh:=Q.mem D.arc.f c
      change Q.pick D.arc.f c∈Ioo (S₀.lo D.arc.f c) (S₀.hi D.arc.f c) at hh
      rw [hcL,hcU] at hh
      exact ⟨by dsimp [η];linarith [hh.1],by dsimp [η];linarith [hh.2]⟩
    obtain ⟨v₀,_,_,_,hV,hInv⟩:=actual_far_boundary_both H D.arc
    have he:v=v₀:=actual_far_boundary_mark_eq (H.pos D.arc.f) hv hV
    rw [←he] at hInv
    refine ⟨D,hD,β,?_,hPhysical,η,hη,?_⟩
    · simpa [hβ0] using hξ
    · rw [hβ1]
      exact hInv η
  | inr D=>
    obtain ⟨a,c,haL,haU,hcL,hcU,T,T',L,hA,hB⟩:=hClass
    let ξ:=Q.pick D.endId a
    let η:=Q.pick D.endId c+(D.turn:ℝ)
    let g:=T'∘sl (h base)∘C.ω.extend
    have hAId:(J.first.pickedPoint Q).e=D.endId:=by rw [hA] <;> rfl
    have hBId:(J.last.pickedPoint Q).e=D.endId:=by rw [hB] <;> rfl
    have hAT:(J.first.pickedPoint Q).T'=T':=by rw [hA] <;> rfl
    have hBT:(J.last.pickedPoint Q).T'=T':=by rw [hB] <;> rfl
    have hX:(J.first.pickedPoint Q).mark=ξ:=by
      rw [hA];simp [ξ,hpEndOrdinaryPoint,LiftedHPSide.pickedPoint,LiftedHPSide.pickedCoordinate,LiftedHPSide.rebase]
    have hY:(J.last.pickedPoint Q).mark=η:=by rw [hB] <;> rfl
    have hLow₀:=C.low₀
    rw [hAId,hAT,hX] at hLow₀
    have hLow₁:=C.low₁
    rw [hBId,hBT,hY] at hLow₁
    have hmG:MapsTo g (Ioo (0:ℝ) 1) (S (h D.endId)):=
      L.m'.comp ((sl_maps (H.pos base)).comp hHP)
    have hcG:ContinuousOn g (Ioo (0:ℝ) 1):=L.d'.continuousOn.comp
      ((sl_diff _).continuousOn.comp C.ω.continuous_extend.continuousOn hHP)
      ((sl_maps (H.pos base)).comp hHP)
    obtain ⟨β,hβ0,hβ1,hβ⟩:=actual_complete_strip_path (e:=0) (f:=0) hcG hmG
      (hLow₀.mono_right nhdsWithin_le_nhds) (hLow₁.mono_right nhdsWithin_le_nhds) (by simp) (by simp)
    have hPhysical:∀t∈Ioo (0:I) 1,P D.endId (β.path t)=C.γ t:=by
      intro t ht
      rw [hβ t ht,C.literal t ht]
      change P D.endId (T' (sl (h base) (C.ω.extend (t:ℝ))))=
        P base (sl (h base) (C.ω t))
      rw [Path.extend_apply _ t.property]
      exact L.symm.c _ (sl_maps (H.pos base) (C.inHP t ht).1)
    have hξ:=Q.mem D.endId a
    change Q.pick D.endId a∈Ioo (S₀.lo D.endId a) (S₀.hi D.endId a) at hξ
    rw [haL,haU] at hξ
    have hη:=Q.mem D.endId c
    change Q.pick D.endId c∈Ioo (S₀.lo D.endId c) (S₀.hi D.endId c) at hη
    rw [hcL,hcU] at hη
    refine ⟨0,β,?_,?_,hPhysical⟩
    · simpa [hβ0,ξ] using hξ
    · rw [hβ1]
      simp only [Complex.ofReal_re,zero_add]
      exact ⟨by dsimp [η];linarith [hη.1],by dsimp [η];linarith [hη.2]⟩

end GeneralMultibrot.ActualALMeasuredSelection
