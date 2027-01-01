/-
Complete normalized physical fat chain of the actual child
petals. This retains all true backward windows, exact full
components at arbitrary later times, the real initial bush
contact, and the actual invariant fat pruning membership.
-/
module
public import GeneralMultibrot.ActualDLModelFatChain
public import GeneralMultibrot.ActualDLBetaOpenWindows
public import GeneralMultibrot.ActualDLMaximalPruning
public import GeneralMultibrot.ActualDLNormalizedModelBetaChain
public import GeneralMultibrot.ActualDLBetaNestedWindows
public import GeneralMultibrot.ActualDLBehindWindowPetals
public import GeneralMultibrot.ActualDLFatRetention
public import GeneralMultibrot.ActualDLModelPhaseCriticalGap
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualDLLittleCycleAttachments
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLNormalizedModelBetaChain GeneralMultibrot.ActualDLBetaNestedWindows GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLBetaOpenWindows
open GeneralMultibrot.ActualDLBehindWindowPetals GeneralMultibrot.ActualDLFatRetention
open GeneralMultibrot.ActualDLModelPhaseCriticalGap GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualDLTrueChainComponents GeneralMultibrot.ActualDLBetaChainMarks
open GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualDLBetaWindowTower
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.RationalRayLanding GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLModelFatChain
set_option maxHeartbeats 2800000

/-- All backwards beta-side full petals of a true normalized
satellite return, with exact ordinary angular window estimates
and the actual fat tree survivor geometry. -/
theorem actual_normalized_fat_chain_strong {d q:ℕ}(hd:2≤d)(hq:2≤q){c a β:ℂ}
    (hc:c∈multibrotSet d)(ha:ExactPeriodicPoint d c a 1)(hRep:1<‖cycleMultiplier d c a 1‖)
    (hβ:criticalIter d c β=β)(hβa:β≠a)(hβ0:(0:ℝ)∈landingAngles d hd c β)
    (L:LittleReturn d c q)(hU:L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {A B:ℝ}(G:Level (n:=q) hd c a A B (criticalIter d c ''littleFill L))
    (hcS:c∈inside hd c a A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k):
    ∃(C D:ℝ)(x:ℂ)(H:ℂ→ℂ),C<0∧0<D∧NextGap (landingAngles d hd c a) C D∧D<C+1∧
      0∈inside hd c a C D∧β∈inside hd c a C D∧
      (criticalIter d c) x=a∧x≠a∧x∈littleFill L∧H a=x∧
      (let R:ℕ→Set ℂ:=fun t=>H^[t] ''littleFill L
       let W:ℕ→Set ℂ:=fun t=>closure (inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t))∩filledJuliaSet d c
       let K:=criticalIter d c ''littleFill L
       let E:=filledJuliaSet d c
       let Bush:=⋃ i:Fin q,(criticalIter d c)^[i.val] ''littleFill L
       (∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial)∧
       (∀t, R t∩R (t+1)={H^[t] x})∧
       (∀s t,s+2≤t→Disjoint (R s) (R t))∧
       (∀t,criticalIter d c '' R (t+1)=R t)∧
       (∀t,0<t→∀i:Fin q,Disjoint (R t) (G.W i))∧
       (∀t,R t⊆Tree G 1 0 E)∧
       β∈Tree G 1 0 E∧
       (∀i:Fin q,((criticalIter d c)^[i.val] ''littleFill L)⊆Tree G 1 0 E)∧
       (∀t m,t≤m→∀z∈R t,R t=connectedComponentIn (((criticalIter d c)^[m])⁻¹'((criticalIter d c)^[m-t] ''littleFill L)) z)∧
       (∀t,C/(d:ℝ)^t∈landingAngles d hd c (H^[t] a)∧D/(d:ℝ)^t∈landingAngles d hd c (H^[t] a))∧
       (∀t,β∈inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t))∧
       (∀t,W (t+1)⊆W t)∧
       (∀s t,t≤s→R s⊆W t)∧
       (∀t,R t∩W (t+1)={H^[t] x})∧
       (∀s t,s+2≤t→Disjoint (R s) (W t))∧
       (∀t,0<t→Bush∩R t⊆{H^[t-1] x})∧
       (∀t,c∉R t)∧
       (∀t,criticalIter d c (H^[t+1] a)=H^[t] a)∧
       (∀t,H^[t] a≠H^[t+1] a)∧
       ∃V:ℕ→RaySector hd c,(∀t,(V t).x=H^[t] a∧(V t).A=C/(d:ℝ)^t∧(V t).B=D/(d:ℝ)^t)∧
         (∀t,(V t).reg⊆(V 0).reg)∧∀t,0<t→(V t).reg⊆(V 1).reg):=by
  let f:=criticalIter d c
  let K0:=littleFill L
  let K:=f ''K0
  let E:=filledJuliaSet d c
  let Bush:=⋃i:Fin q,f^[i.val] ''K0
  have hFix:f a=a:=by simpa only[orbitPoint,iterate_one] using ha.periodic.2
  obtain ⟨C,D,P,Q,x,H,hCrit,hD1,hBig,hCimg,hC0,hD0,hPe,hQe,hZero,hβC,
    hxF,hxne,hxK,hPQ,hQ1,hLen,hP,hQ,hβX,hXsub,hData⟩:=
    actual_normalized_model_beta_chain hd hq hc hFix hRep hβ hβa hβ0 G.avoidOrbit G.gap G.short hAP hAM
      L hU hVc hVb hVf hSkip h0 G.oldPoint hcS G.closed_capture
  let T:=closure (inside hd c a C D)∩E
  let U:=closure (inside hd c x P Q)∩E
  let R:ℕ→Set ℂ:=fun t=>H^[t] ''K0
  let W:ℕ→Set ℂ:=fun t=>closure (inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t))∩E
  obtain ⟨hKT,hUT,haU,hKContact,hHc,hHbij,hHx,hInv,hRgeo,hTouch,hDis,hRstep,hRpos⟩:=hData
  have hFull:=actual_first_phase_fill_full_preimage hd G.pos L hU h0
  have haK:a∈K0:=by
    change a∈littleFill L
    rw[←hFull]
    change f a∈K;rw[hFix];exact G.oldPoint
  obtain ⟨hK0C,hK0conn,hK0f,hK0n⟩:=actual_little_fill_geometry hd G.pos L hU hVb hVf hSkip h0
  have hRet:=actual_return_image_little_fill hd L hU hVc hVb h0
  have hHT:MapsTo H T T:=hHbij.mapsTo.mono_right hUT
  have hRT:∀t,R t⊆T:=fun t=>image_subset_iff.2 ((hHT.iterate t).comp hKT)
  have hRG:∀t,R t⊆E:=fun t z hz=>(hRT t hz).2
  have hRn:∀t,(R t).Nontrivial:=by
    intro t;obtain ⟨u,hu,w,hw,hne⟩:=hK0n
    exact ⟨H^[t] u,mem_image_of_mem _ hu,H^[t] w,mem_image_of_mem _ hw,
      fun he=>hne ((hHbij.injOn.iterate hHT t) (hKT hu) (hKT hw) he)⟩
  have hOther:=actual_model_other_phase_avoids_critical_gap (B:=B) hc hq ha hRep G.gap.1 hAP hAM hCrit hD1 hZero
    L hU hVc hVb hVf hSkip h0 haK
  have hcC:c∉closure (inside hd c a C D):=by
    intro h
    have hcK:c∈f^[1] '' K0:=by simpa only[iterate_one] using G.critical
    exact disjoint_left.1 (hOther 1 one_pos (by omega)) ⟨hcK,fun he=>G.avoidOrbit 0 he⟩ h
  have hcNo:∀t,c∉R t:=fun t h=>hcC (hRT t h).1
  obtain ⟨hRf,hRcomp,hRfull⟩:=actual_connected_inverse_petals_full_components hd c hRgeo hRn hRstep hcNo (by simpa only[iterate_zero,image_id] using hK0f)
  have hMapU:MapsTo f U (closure (inside hd c a C D)):=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hHbij.surjOn hz
    have hF:f z=w:=(congrArg f he).symm.trans (hInv _ hw)
    rw[hF];exact hw.1
  have hUstrip:=actual_positive_beta_slice_avoids_strips hc hq G hFix hRep hcS hAP hAM hCrit hD1 hBig hCimg
    (show U⊆closure (inside hd c a C D) from inter_subset_left.trans (closure_mono hXsub)) hMapU
  have hPos:∀t,0<t→∀i:Fin q,Disjoint (R t) (G.W i):=fun t ht i=>(hUstrip i).mono (hRpos t ht) subset_rfl
  have hR0:R 0=f^[q-1] ''K:=by
    change H^[0] ''K0=f^[q-1] ''(f ''K0)
    rw[iterate_zero,image_id,←image_comp,←iterate_succ,show (q-1).succ=q by omega,hRet]
  have hFat:∀t,R t⊆Tree G 1 0 E:=fun t z hz=>actual_beta_chain_survives_selected_tree G hR0 hRstep hPos 1 0 t ⟨hz,hRG t hz⟩
  have hβE:β∈E:=by
    exact (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle 0) hβ0)
  have hβU:β∈U:=⟨subset_closure hβX,hβE⟩
  have hβFat:β∈Tree G 1 0 E:=by
    refine ⟨hβE,?_⟩
    intro j i _ h
    have hh:f^[j*1] β=β:=Function.iterate_fixed hβ _
    exact disjoint_left.1 (hUstrip i) hβU (hh ▸ h.1)
  have hKphase:∀i:Fin q,f^[i.val] ''K0⊆Tree G 1 0 E:=by
    intro i
    have he:f^[i.val] ''K0=f^[(i.val+q-1)%q] ''K:=by
      by_cases h:i.val=0
      · rw[h,iterate_zero,image_id,show (0+q-1)%q=q-1 by rw[Nat.zero_add,Nat.mod_eq_of_lt (by omega:q-1<q)],←hR0]
        simp[R]
      · have hn:(i.val+q-1)%q=i.val-1:=by
          rw[show i.val+q-1=(i.val-1)+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega:i.val-1<q)]
        rw[hn,show K=f ''K0 from rfl,←image_comp,←iterate_succ,show (i.val-1).succ=i.val by omega]
    rw[he]
    rintro z ⟨w,hw,rfl⟩
    refine ⟨?_,?_⟩
    · change f^[(i.val+q-1)%q] w∈E
      rw[←Set.mem_preimage,iterate_filled_preimage hd c];exact G.global hw
    · intro k j _ hbad
      rw[←iterate_add_apply] at hbad
      exact hbad.2 (actual_phase_strip_membership G j _ hw hbad.1)
  have hMapR:∀t,∀z∈R t,f^[t] z∈R 0:=by
    intro t z hz
    have he:=actual_chain_image_before (d:=d) (c:=c) (R:=R) hRstep t t le_rfl
    rw[Nat.sub_self] at he
    exact he ▸ mem_image_of_mem _ hz
  have hR0K:R 0=K0:=by simp[R]
  have hLarger:=actual_backward_petal_at_larger_time hd G.pos L hK0conn hRet R hR0K hMapR hRfull
  have hcCritFree:c∉inside hd c a C D:=fun h=>hcC (subset_closure h)
  have hP':C/(d:ℝ)∈landingAngles d hd c x:=hPe ▸ hP
  have hQ':D/(d:ℝ)∈landingAngles d hd c x:=hQe ▸ hQ
  have hHU':BijOn H T (closure (inside hd c x (C/d) (D/d))∩E):=by rw[←hPe,←hQe];exact hHbij
  have hUS:inside hd c x (C/d) (D/d)⊆inside hd c a C D:=by rw[←hPe,←hQe];exact hXsub
  have haU':a∉closure (inside hd c x (C/d) (D/d))∩E:=by rw[←hPe,←hQe];exact haU
  have hWindows:=actual_beta_nested_windows hd hc hFix hβ hβa.symm G.avoidOrbit hβ0 hCrit hC0 hD0 hD1 hβC hcCritFree hP' hQ'
    hHx hHU' hInv hUS haU'
  have hMarks:=actual_beta_window_marks_equal_inverse_chain hd hc hFix hβ hβa.symm G.avoidOrbit hβ0 hCrit hC0 hD0 hD1 hβC hcCritFree
    hP' hQ' hHx hHU' hInv
  have hWin1:W 1=U:=by dsimp[W,U];rw[hHx,pow_one,←hPe,←hQe]
  have hBehind:=actual_chain_behind_window hHT hHbij.injOn hKT hHx haK hxK (W:=W) hWindows.1 hWindows.2.1 hWindows.2.2.2
    (hWin1.symm ▸ hKContact)
  have hβW:=fun t=>(hMarks t).2.2
  change (∀s t,s+2≤t→Disjoint (R s) (R t)) at hDis
  change (∀t,R t∩R (t+1)={H^[t] x}) at hTouch
  have hBushContact:∀t,0<t→Bush∩R t⊆{H^[t-1] x}:=by
    intro t ht z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz.1
    by_cases hi0:i.val=0
    · rw[hi0,iterate_zero,image_id] at hi
      by_cases h1:t=1
      · subst t
        have he:z∈R 0∩R (0+1):=⟨hR0K.symm ▸ hi,hz.2⟩
        simpa only[Nat.sub_self,iterate_zero,id_eq] using hTouch 0 ▸ he
      · exact (disjoint_left.1 (hDis 0 t (by omega)) (hR0K.symm ▸ hi) hz.2).elim
    · have hNe:z≠a:=fun he=>haU (he ▸ hRpos t ht hz.2)
      exact False.elim (disjoint_left.1 (hOther i.val (Nat.pos_of_ne_zero hi0) i.isLt) ⟨hi,hNe⟩ (hRT t hz.2).1)
  have hStep(t:ℕ):f (H^[t+1] a)=H^[t] a:=by
    rw[iterate_succ_apply']
    exact hInv _ ((hHT.iterate t) (hKT haK))
  have hNe(t:ℕ):H^[t] a≠H^[t+1] a:=by
    rw[iterate_succ_apply,hHx]
    intro he
    exact hxne ((hHbij.injOn.iterate hHT t) (hKT haK) (hKT hxK) he).symm
  let V:ℕ→RaySector hd c:=fun t=>
    {x:=H^[t] a,A:=C/(d:ℝ)^t,B:=D/(d:ℝ)^t,
      AB:=(div_lt_div_iff_of_pos_right (by positivity:(0:ℝ)<(d:ℝ)^t)).2 hCrit.2.2.1,
      B1:=by
        have hPow:0<(d:ℝ)^t:=by positivity
        have hOne:1≤(d:ℝ)^t:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
        have he:(D-C)/(d:ℝ)^t<1:=(div_lt_one hPow).2 (by linarith)
        rw[sub_div] at he
        linarith,
      Al:=(hMarks t).1,Bl:=(hMarks t).2.1}
  have hOpen:=actual_beta_open_windows hd hc hFix hβ hβa.symm G.avoidOrbit hβ0 hCrit hC0 hD0 hD1 hβC hcCritFree
    hP' hQ' hHx hHU' hInv hUS haU'
  exact ⟨C,D,x,H,hC0,hD0,hCrit,hD1,hZero,hβC,hxF,hxne,hxK,hHx,
    (fun t=>⟨(hRgeo t).1,(hRgeo t).2,hRf t,hRn t⟩),hTouch,hDis,hRstep,hPos,hFat,hβFat,hKphase,hLarger,
    (fun t=>⟨(hMarks t).1,(hMarks t).2.1⟩),hβW,hWindows.2.1,hBehind.1,hBehind.2.1,hBehind.2.2,hBushContact,hcNo,hStep,hNe,V,fun t=>⟨rfl,rfl,rfl⟩,hOpen.1,hOpen.2⟩

end GeneralMultibrot.ActualDLModelFatChain
