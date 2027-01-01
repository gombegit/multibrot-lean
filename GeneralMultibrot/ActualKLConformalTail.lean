/-
The postcritical tail of a genuine degree-d central return is
biholomorphic on its true intermediate physical image. Hence
a nested pair of actual central return pieces, with the same
iterate, has a genuine conformal annular correspondence after
every positive first step (KL §2.6 Lemma 2.14).
-/
module
public import GeneralMultibrot.ActualKLBaseLandingExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualKLConformalTail
set_option maxHeartbeats 6000000

/-- Every intermediate zero at time strictly inside an actual
sole-critical LittleReturn is ruled out by its verified derivative
condition and the actual critical-orbit injectivity. -/
theorem actual_little_return_no_intermediate_critical {d t:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈RepellingInfinite d) (L:LittleReturn d c t):
    ∀z∈L.U,∀i:ℕ,0 < i→i < t→(criticalIter d c)^[i] z≠0:=by
  intro z hz i hi hit he
  by_cases h:z=0
  · subst z
    have eq:criticalOrbit d c i=criticalOrbit d c 0:=by rw [criticalOrbit_zero];exact he
    exact hi.ne' (hc.2.2 eq)
  · have hD:=L.noncritical z hz h
    rw [deriv_iterate_eq_cycleMultiplier] at hD
    exact hD ((cycleMultiplier_eq_zero_iff hd c z t).2 ⟨i,hit,he⟩)

/-- True nested annular buffer transport through the regular
tail of one actual central extension. The physical inner
continuum is the closure of the image of the actual inner
return piece, and the tail maps it exactly onto closure V'. -/
theorem actual_nested_central_return_regular_tail {d l t i:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hi:0 < i) (hit:i≤t)
    (L L':LittleReturn d c t)
    (hV:L.V=centralPiece hd c b R l) (hU:L.U=centralPiece hd c b R (l+t))
    (hImg:(criticalIter d c)^[t] '' L.U=L.V)
    (hImg':(criticalIter d c)^[t] '' L'.U=L'.V)
    (hNest:closure L'.U⊆L.U):
    let W:=(criticalIter d c)^[i] '' L.U
    let K:=closure ((criticalIter d c)^[i] '' L'.U)
    let G:=(criticalIter d c)^[t-i]
    IsOpen W∧IsCompact K∧K⊆W∧
    BijOn G W L.V∧G '' K=closure L'.V∧
    BijOn G (W\K) (L.V\closure L'.V)∧
    (∀z∈W,deriv G z≠0):=by
  let f:=criticalIter d c
  let W:=f^[i] '' L.U
  let U':=f^[i] '' L'.U
  let K:=closure U'
  let G:=f^[t-i]
  have hProps:=actual_central_piece_base_properties (l:=l) hd hc hb hR
  have h0U:(0:ℂ)∈L.U:=by
    rw [hU]
    exact (actual_central_piece_base_properties (l:=l+t) hd hc hb hR).2.2.2.2
  have hRet:f^[t] 0∈L.V:=L.maps h0U
  have hEq:L.U=connectedComponentIn (f^[t] ⁻¹' L.V) 0:=by
    rw [hU,hV]
    exact (actual_inverse_central_piece_at_depth hd hc hb 0 (hV ▸ hRet)).symm
  have hVb:Bornology.IsBounded L.V:=hV.symm ▸ hProps.2.2.1
  have hVf:IsPreconnected L.Vᶜ:=hV.symm ▸ hProps.2.2.2.1
  have hWPhase:W=connectedComponentIn (G ⁻¹' L.V) (criticalOrbit d c i):=by
    change f^[i] '' L.U=connectedComponentIn (G ⁻¹' L.V) (criticalOrbit d c i)
    rw [hEq]
    exact phase_image_component hd c hit L.Vopen hVb hRet
  have hWopen:IsOpen W:=iterate_isOpenMap hd c i _ L.Uopen
  have hTailHit:G (criticalOrbit d c i)∈L.V:=by
    change f^[t-i] (f^[i] 0)∈L.V
    rw [←iterate_add_apply,Nat.sub_add_cancel hit]
    exact hRet
  have hSkip:=actual_little_return_no_intermediate_critical hd hc L
  have hAvoid(z:ℂ)(hz:z∈W)(j:ℕ)(hj:j<t-i):f^[j] z≠0:=by
    obtain ⟨x,hx,rfl⟩:=hz
    rw [←iterate_add_apply]
    exact hSkip x hx (j+i) (by omega) (by omega)
  have hInj:InjOn G W:=by
    rw [hWPhase]
    exact actual_full_noncritical_iterate_inj hd c L.Vopen hVb hVf hTailHit
      (fun z hz j hj=>hAvoid z (hWPhase.symm ▸ hz) j hj)
  have hGImage:G '' W=L.V:=by
    rw [show G '' W=f^[t] '' L.U by
      dsimp [G,W];rw [image_image];congr 1;funext x;rw [←iterate_add_apply,Nat.sub_add_cancel hit]]
    exact hImg
  have hGImage':G '' U'=L'.V:=by
    rw [show G '' U'=f^[t] '' L'.U by
      dsimp [G,U'];rw [image_image];congr 1;funext x;rw [←iterate_add_apply,Nat.sub_add_cancel hit]]
    exact hImg'
  have hCont:=return_continuous d c (t-i)
  have hCompact0:IsCompact (f^[i] '' closure L'.U):=L'.compactClosure.image (return_continuous d c i)
  have hCloseSub:K⊆f^[i] '' closure L'.U:=closure_minimal (image_mono subset_closure) hCompact0.isClosed
  have hK:IsCompact K:=hCompact0.of_isClosed_subset isClosed_closure hCloseSub
  have hKW:K⊆W:=hCloseSub.trans (image_mono hNest)
  have hGK:G '' K=closure L'.V:=by
    refine subset_antisymm ?_ ?_
    · change G '' closure U'⊆closure L'.V
      rw [←hGImage']
      exact image_closure_subset_closure_image hCont
    · apply closure_minimal
      · rw [←hGImage'];exact image_mono subset_closure
      · exact (hK.image hCont).isClosed
  have hMap:MapsTo G W L.V:=fun z hz=>hGImage ▸ mem_image_of_mem _ hz
  have hSurj:SurjOn G W L.V:=fun z hz=>hGImage.symm ▸ hz
  have hAnn:BijOn G (W\K) (L.V\closure L'.V):=by
    refine ⟨?_,hInj.mono sdiff_subset,?_⟩
    · intro x hx
      refine ⟨hMap hx.1,?_⟩
      intro hOut
      obtain ⟨y,hy,hEq⟩:=hGK.symm ▸ hOut
      exact hx.2 ((hInj hx.1 (hKW hy) hEq.symm).symm ▸ hy)
    · intro y hy
      obtain ⟨x,hx,hEq⟩:=hSurj hy.1
      refine ⟨x,⟨hx,?_⟩,hEq⟩
      intro hxK
      exact hy.2 (hEq ▸ (hGK ▸ mem_image_of_mem _ hxK))
  have hDer(z:ℂ)(hz:z∈W):deriv G z≠0:=by
    rw [deriv_iterate_eq_cycleMultiplier]
    intro hzero
    obtain ⟨j,hj,he⟩:=(cycleMultiplier_eq_zero_iff hd c z (t-i)).1 hzero
    exact hAvoid z hz j hj he
  exact ⟨hWopen,hK,hKW,⟨hMap,hInj,hSurj⟩,hGK,hAnn,hDer⟩

end GeneralMultibrot.ActualKLConformalTail
