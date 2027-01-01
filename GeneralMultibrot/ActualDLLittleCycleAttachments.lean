/-
DL one-petal and finite unions for a genuine complete periodic little
cycle. The value-petal attachment is lifted through true full inverse
components. Shared contacts are actual orbit points of the marked
repelling divider; noncut follows from actual hybrid fixed-ray transfer.
-/
module
public import GeneralMultibrot.ActualDLIteratedAttachment
public import GeneralMultibrot.ActualDLTrueChainComponents
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFinitePetalUnion
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLIteratedAttachment
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLTrueChainComponents
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLLittleCycleAttachments
set_option maxHeartbeats 2200000

/-- Each actual filled phase is a complete inverse component of
the true value phase, not only a connected subset of it. -/
theorem actual_little_phase_as_value_inverse_component {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:i<n)
    {c:ℂ}(L:LittleReturn d c n)(hC:IsPreconnected (littleFill L))
    (hRet:(criticalIter d c)^[n] ''littleFill L=littleFill L)
    {z:ℂ}(hz:z∈(criticalIter d c)^[i] ''littleFill L):
    (criticalIter d c)^[i] ''littleFill L=
      connectedComponentIn (((criticalIter d c)^[n-i+1])⁻¹'(criticalIter d c ''littleFill L)) z:=by
  let f:=criticalIter d c
  let K:=littleFill L
  let F:=f^[n-i]
  have hFz:F z∈K:=by
    obtain ⟨w,hw,rfl⟩:=hz
    change f^[n-i] (f^[i] w)∈K
    rw[←iterate_add_apply,Nat.sub_add_cancel hi.le]
    exact littleFill_return_invariant L hw
  have hFzf:f (F z)∈f ''K:=mem_image_of_mem _ hFz
  have hComp:=little_phase_component hd L hC hi.le hz
  have hZero:=actual_periodic_little_phase_one_step_component hd hn L hC hRet 0 hn
    (F z) (show F z∈f^[0] ''K by simpa using hFz)
  have hZero':K=connectedComponentIn (f⁻¹'(f ''K)) (F z):=by simpa only[iterate_zero,image_id,zero_add,iterate_one] using hZero
  have he:=actual_inverse_component_compose (F:=F) (G:=f) (return_continuous d c (n-i)) hFzf
  change f^[i] ''K=connectedComponentIn ((f^[n-i+1])⁻¹'(f ''K)) z
  rw[iterate_succ',he,←hZero']
  exact hComp

/-- Exact old shared boundary at the true orbit divider; the value
phase separation comes from the actual marked sector geometry. -/
theorem actual_level_value_separation {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K):
    ∀ i : ℕ, (0 < i) → (i < n) → K∩((criticalIter d c)^[i] ''K)⊆{y}:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  intro i hi hiN z hz
  rcases closure_comp hLine.1 _ (G.closed_capture hz.1) with h|h
  · exact (disjoint_left.1 (G.nonvalue i hi hiN) hz.2 h).elim
  · exact hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c y A B from ⟨G.global hz.1,h⟩)

/-- Genuine periodic little cycle phase geometry, with both complete
attachment data and the exact noncut property at every phase contact. -/
theorem actual_little_cycle_attach_and_noncut {d n p:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    (hc:c∈multibrotSet d)(L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀j:ℕ,0<j→j<n→(criticalIter d c)^[j] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (G:Level (n:=n) hd c y A B (criticalIter d c ''littleFill L))
    (hper:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    let C:Fin n→Set ℂ:=fun i=>(criticalIter d c)^[i.val] ''littleFill L
    (∀i,IsCompact (C i)∧IsConnected (C i)∧IsPreconnected (C i)ᶜ∧(C i).Nontrivial∧
      C i⊆filledJuliaSet d c∧AttachedMarked hd c y (C i)∧AttachedAdjacent hd c (C i))∧
    (∀i j,i≠j→∀z∈C i∩C j,IsPreconnected (C i\{z})):=by
  let f:=criticalIter d c
  let K0:=littleFill L
  let K:=f ''K0
  let C:Fin n→Set ℂ:=fun i=>f^[i.val] ''K0
  let hn:=G.pos
  obtain ⟨hK0c,hK0p,hK0f,hK0n⟩:=actual_little_fill_geometry hd hn L hU hVb hVf hSkip h0
  have hRet:=actual_return_image_little_fill hd L hU hVc hVb h0
  have hKp:IsPreconnected K:=hK0p.image _ (return_continuous d c 1).continuousOn
  have hKC:IsConnected K:=⟨⟨c,G.critical⟩,hKp⟩
  have hKc:IsCompact K:=hK0c.image (return_continuous d c 1)
  have hKn:K.Nontrivial:=⟨c,G.critical,y,G.oldPoint,G.avoidOrbit 0⟩
  have hKf:IsPreconnected Kᶜ:=by
    have hEq:K=connectedComponentIn ((f^[n-1])⁻¹'K0) c:=little_phase_component hd L hK0p (i:=1) (by omega:1≤n)
      (by simpa only[iterate_one] using G.critical)
    rw[hEq]
    have hcK:f^[n-1] c∈K0:=
      (show c∈(f^[n-1])⁻¹'K0 from connectedComponentIn_subset _ _ (hEq ▸ (show c∈K from G.critical)))
    exact (actual_inverse_component_compact_full hd c hK0c hK0f hcK).2.2
  have hAtt:=actual_base_marked_attachment hc G
  change (∀i,IsCompact (C i)∧IsConnected (C i)∧IsPreconnected (C i)ᶜ∧(C i).Nontrivial∧
      C i⊆filledJuliaSet d c∧AttachedMarked hd c y (C i)∧AttachedAdjacent hd c (C i))∧_
  refine ⟨?_,?_⟩
  · intro i
    have hx:f^[i.val] 0∈C i:=mem_image_of_mem _ h0
    have hEq:=actual_little_phase_as_value_inverse_component hd hn i.isLt L hK0p hRet hx
    change C i=connectedComponentIn ((f^[n-i.val+1])⁻¹'K) (f^[i.val] 0) at hEq
    have hT:f^[n-i.val+1] (f^[i.val] 0)∈K:=
      (show f^[i.val] 0∈(f^[n-i.val+1])⁻¹'K from connectedComponentIn_subset _ _ (hEq ▸ hx))
    obtain ⟨hCc,hCp,hCf,hCn,hCG,hCA⟩:=actual_iterate_component_marked_attachment hd hn hc G.avoidOrbit hper hMu G.gap.1 hAP
      hKc hKC hKf hKn G.global hAtt (n-i.val+1) _ hT
    rw[←hEq] at hCc hCp hCf hCn hCG hCA
    have hAdj:=actual_refine_marked_adjacent hd hn hc hper hMu G.gap.1 hAP hCA
    exact ⟨hCc,hCp,hCf,hCn,hCG,hCA,fun z hz=>by
      obtain ⟨R,hx,_,hGap,hzR,hDis⟩:=hAdj z hz
      exact ⟨R,hx,hGap,hzR,hDis⟩⟩
  · intro i j hij z hz
    let J:ℕ→ℕ:=fun i=>if i=0 then n-1 else i-1
    have hJL:∀i<n,J i<n:=by intro i hi;dsimp[J];split_ifs <;> omega
    have hJeq:∀i<n,f^[i] ''K0=f^[J i] ''K:=by
      intro i hi
      by_cases h:i=0
      · subst i;simp only[J,if_true,iterate_zero,image_id]
        rw[show K=f ''K0 from rfl,image_image,show (fun x=>f^[n-1] (f x))=f^[n] by funext z;rw[←iterate_succ_apply,show (n-1).succ=n by omega],hRet]
      · simp only[J,if_neg h]
        rw[show K=f ''K0 from rfl,image_image,show (fun x=>f^[i-1] (f x))=f^[i] by funext z;rw[←iterate_succ_apply,show (i-1).succ=i by omega]]
    have hFix:f^[n] y=y:=by
      have hh:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) n G.gap.1
      rw[hAP] at hh
      exact tendsto_nhds_unique hh G.gap.1
    have hTouch(ι κ:ℕ)(hι:ι<n)(hκ:κ<n)(hικ:ι<κ)
        (hz1:z∈f^[ι] ''K∩f^[κ] ''K):z=f^[κ] y:=by
      obtain ⟨⟨u,hu,rfl⟩,⟨v,hv,hvEq⟩⟩:=hz1
      let a:=n-κ+ι
      have ha:0<a:=by dsimp[a];omega
      have haN:a<n:=by dsimp[a];omega
      have hshift:f^[n-κ] (f^[ι] u)=y:=by
        have hY:f^[n-κ] (f^[ι] u)∈K:=by
          rw[←hvEq,←iterate_add_apply,show n-κ+κ=n by omega]
          exact G.invariant hv
        have hYK:f^[n-κ] (f^[ι] u)∈f^[a] ''K:=⟨u,hu,by rw[iterate_add_apply]⟩
        exact mem_singleton_iff.1 (actual_level_value_separation hc G a ha haN ⟨hY,hYK⟩)
      have huY:f^[a] u=y:=by rw[iterate_add_apply,hshift]
      have hInj:InjOn (f^[a]) K:=actual_value_phase_shift_inj hd hn haN L hU hVc hVb hVf hSkip h0
      have hUF:f^[n] u=u:=by
        apply hInj (G.invariant hu) hu
        rw[←iterate_add_apply,Nat.add_comm a n,iterate_add_apply,huY,hFix]
      have hzFix:f^[n] (f^[ι] u)=f^[ι] u:=by rw[←iterate_add_apply,Nat.add_comm n ι,iterate_add_apply,hUF]
      rw[←hshift,←iterate_add_apply,show κ+(n-κ)=n by omega,hzFix]
    have hz':z∈f^[J i.val] ''K∩f^[J j.val] ''K:=by rw[←hJeq _ i.isLt,←hJeq _ j.isLt];exact hz
    have hne:J i.val≠J j.val:=by
      intro he;apply hij;apply Fin.ext;dsimp[J] at he;split_ifs at he <;> omega
    obtain ⟨s,hs⟩:∃s:ℕ,z=f^[s] y:=by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨_,hTouch _ _ (hJL _ i.isLt) (hJL _ j.isLt) h hz'⟩
      · exact ⟨_,hTouch _ _ (hJL _ j.isLt) (hJL _ i.isLt) h ⟨hz'.2,hz'.1⟩⟩
    obtain ⟨β,hβ⟩:=exists_real_angle (show ‖(phaseAngle A)^(d^s)‖=1 by simp[norm_pow,norm_phaseAngle])
    have hβL:β∈landingAngles d hd c z:=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle β)) _ _
      rw[hβ,hs]
      exact image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) s G.gap.1
    have hβP:(phaseAngle β)^(d^n)=phaseAngle β:=by rw[hβ,←pow_mul,Nat.mul_comm (d^s) (d^n),pow_mul,hAP]
    exact (actual_arbitrary_little_phase_noncut hd hn i.isLt hc L hU hVc hVb hVf hSkip h0 hz.1 hβL hβP).2.2.2

/-- Every connected selected union of actual periodic little phases
has the required full outside one-point attaching sector property. -/
theorem actual_little_cycle_selected_union_attached {d n:ℕ}{hd:2≤d}{c y:ℂ}
    (hc:c∈multibrotSet d)(C:Fin n→Set ℂ)
    (hC:∀i,IsCompact (C i)∧IsConnected (C i)∧IsPreconnected (C i)ᶜ∧(C i).Nontrivial∧
      C i⊆filledJuliaSet d c∧AttachedMarked hd c y (C i)∧AttachedAdjacent hd c (C i))
    (hNC:∀i j,i≠j→∀z∈C i∩C j,IsPreconnected (C i\{z}))
    (I:Set (Fin n))(hI:I.Nonempty)(hE:IsPreconnected (⋃i∈I,C i)):
    Attached hd c (⋃i∈I,C i):=by
  letI:Nonempty I:=hI.to_subtype
  have hEq:(⋃i:I,C i.1)=⋃i∈I,C i:=by ext z;simp
  rw[←hEq] at hE ⊢
  exact actual_finite_petal_union_attached hc (fun i:I=>C i.1) (fun i=>(hC i.1).1)
    (fun i=>(hC i.1).2.1.isPreconnected) (fun i=>(hC i.1).2.2.2.2.1)
    (fun i=>(hC i.1).2.2.2.2.2.2) hE
    (fun i j h z hz=>hNC i.1 j.1 (fun he=>h (Subtype.ext he)) z hz)

end GeneralMultibrot.ActualDLLittleCycleAttachments
