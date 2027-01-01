/- Genuine simultaneously realized wide intrinsic classes on the
SAME analytic sewn surface. Every oriented class retains its
literal selected proper representative and actual finite safe
endpoint picks. Common physical geodesic traces may coincide
only for genuine deck-equivalent unoriented pairs.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALWideOrientedPairs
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

variable {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

/-- Exact intrinsic class witness for one completed physical
geodesic. Both ordinary inverse limits are on this very same
path in the common base, with the original oriented end labels. -/
theorem actual_AL_completed_HP_intrinsic_rep
    {x:IntrinsicClass P h b}(J:IntrinsicWidePair H num r hr hm base x)
    (Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm))
    {l u:ℂ}
    (C:CompletedOrientedHPPath H (J.first.pickedPoint Q) (J.last.pickedPoint Q) l u):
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
    have hLim₁:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 ((v η:ℂ)+(h D.arc.e:ℂ)*Complex.I)):=by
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
      rw [hA];simp [ξ,LiftedHPSide.pickedPoint,LiftedHPSide.pickedCoordinate,LiftedHPSide.rebase,hpEndOrdinaryPoint]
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

include H hr hm base

/-- Complete selected intrinsic class family in the actual bounded
analytic domain. The same actual representative for every member
is supplied, with literal compact endpoints, and interior
injectivity plus pairwise disjoint-or-equal physical traces. -/
theorem actual_simultaneous_intrinsic_wide_representatives
    (hY:IsBounded Y)(hK:∀i,IsCompact (K i))
    (F:Finset (IntrinsicClass P h b))
    (hWide:∀x∈F,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) (paddedLo num r) (paddedHi num r))
    (hEss:∀x∈F,EssentialMarkedPair num r x)
    {Bad:Set ℂ}(hBad:Bad.Finite):
    ∃δ:↥F→C(I,ℂ),
      (∀x:↥F,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x.val (δ x))∧
      (∀x,InjOn (δ x) (Ioo (0:I) 1))∧
      (∀x y,Disjoint (δ x '' Ioo (0:I) 1) (δ y '' Ioo (0:I) 1)∨
        δ x '' Ioo (0:I) 1=δ y '' Ioo (0:I) 1)∧
      (∀x,δ x 0∈⋃i,K i)∧(∀x,δ x 1∈⋃i,K i)∧
      (∀x,∀t∈Ioo (0:I) 1,δ x t∈Y)∧
      ∀x,δ x 0∉Bad∧δ x 1∉Bad:=by
  classical
  let J:=fun x:↥F=>Classical.choice (actual_AL_intrinsic_wide_pair H num r hr hm base x.val
    (hWide x.val x.property) (hEss x.val x.property))
  obtain ⟨Q,hPick⟩:=actual_AL_increasing_accessible_safe_selection H hY num r hr hm (Bad:=fun _=>Bad) (fun _=>hBad)
  have hWideGeo:=actual_all_wide_geodesics H hY Q (fun x:↥F=>(J x).R)
    (fun i s=>let ⟨p,_,hp⟩:=hPick i s;⟨p,hp⟩)
  have hG(x:↥F):
      hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q)=
        hpGeodesic (((J x).R.left).picked Q) (((J x).R.right).picked Q):=by
    rcases (J x).pairOrder with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb]
    · rw [ha,hb,hpGeodesic_symm]
  have hNe(x:↥F):((J x).first.picked Q)≠((J x).last.picked Q):=by
    have ho:((J x).R.left.picked Q)<((J x).R.right.picked Q):=(pickedWideArc Q (J x).R).ord
    rcases (J x).pairOrder with ⟨ha,hb⟩|⟨ha,hb⟩
    · simpa only [ha,hb] using ho.ne
    · simpa only [ha,hb] using ho.ne.symm
  have hC(x:↥F):∃l r:ℂ,l∉Bad∧r∉Bad∧
      Nonempty (CompletedOrientedHPPath H ((J x).first.pickedPoint Q) ((J x).last.pickedPoint Q) l r):=by
    obtain ⟨l,hl,hl'⟩:=(J x).first.picked_radial_landing_safe Q hPick
    obtain ⟨r,hr,hr'⟩:=(J x).last.picked_radial_landing_safe Q hPick
    refine ⟨l,r,hl,hr,actual_AL_completed_oriented_HP_path H _ _ hY hK (hNe x) ?_ hl' hr'⟩
    rw [hG x]
    exact hWideGeo.1 x
  choose l u hl hu hC' using hC
  let C:=fun x=>Classical.choice (hC' x)
  let δ:=fun x=>(C x).γ.toContinuousMap
  refine ⟨δ,fun x=>actual_AL_completed_HP_intrinsic_rep H num r hr hm base (J x) Q (C x),
    fun x=>(C x).injectiveInterior,?_,?_,?_,fun x=>(C x).interior,?_⟩
  · intro x y
    change Disjoint ((C x).γ '' Ioo (0:I) 1) ((C y).γ '' Ioo (0:I) 1) ∨
      (C x).γ '' Ioo (0:I) 1 = (C y).γ '' Ioo (0:I) 1
    rw [(C x).fullPhys,(C y).fullPhys,hG x,hG y]
    exact hWideGeo.2.1 x y
  · intro x
    exact mem_iUnion.mpr ⟨_,by simpa [δ] using (C x).ends.1⟩
  · intro x
    exact mem_iUnion.mpr ⟨_,by simpa [δ] using (C x).ends.2⟩
  · intro x
    simpa [δ] using And.intro (hl x) (hu x)

end GeneralMultibrot.ActualALMeasuredSelection
