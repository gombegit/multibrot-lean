/-
Complete actual finite preimage-sector attachment by induction on
the true polynomial iterate, with genuine eventual divider phase
lattice. The lattice is used only for adjacent-gap refinement;
no symbolic ray assignment or presumed local connectivity.
-/
module
public import GeneralMultibrot.ActualDLPreimageAttachment
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualFiniteLandingPortrait
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLFinitePetalUnion GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualDLIteratedAttachment
set_option maxHeartbeats 1700000

/-- A true eventual divider has all landed phases drawn from the
finite exact eventual lattice d^m(d^N-1). This also applies at
strictly preperiodic inverse marks and at PCF parameters. -/
theorem actual_eventual_mark_lattice {d p N m:ℕ}(hd:2≤d)(hN:0<N){c a x:ℂ}
    (hc:c∈multibrotSet d)(hper:ExactPeriodicPoint d c a p)(hMu:cycleMultiplier d c a p≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    (hx:(criticalIter d c)^[m] x=a):
    (phases d hd c x).Finite∧∃D:ℝ,0<D∧∀s∈landingAngles d hd c x,∃j:ℤ,s=(j:ℝ)/D:=by
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^m*((d:ℝ)^N-1)
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD:0<D:=mul_pos (pow_pos hdR _) (sub_pos.mpr (one_lt_pow₀ hd1 hN.ne'))
  have hAll(u:ℂ)(hu:u∈phases d hd c x):u∈eventualPhaseSet d m N:=by
    have hL:=image_ray_lands hd (globalChart d hd) hc hu.1 m hu.2
    change Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c (u^(d^m))) (𝓝[>] 0) (𝓝 (f^[m] x)) at hL
    rw[hx] at hL
    exact ⟨hu.1,periodic_anchor_forces_every_landing_phase hd hc hper hMu hN
      (norm_phaseAngle A) (by simp[norm_pow,hu.1]) hA hL hAP⟩
  refine ⟨(eventualPhaseSet_finite hd hN).subset hAll,D,hD,?_⟩
  intro s hs
  have h:= (hAll (phaseAngle s) ⟨norm_phaseAngle _,hs⟩).2
  rw[←pow_mul,←pow_add,←phaseAngle_pow,←phaseAngle_pow] at h
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 h
  have he: D*s=(j:ℝ):=by
    dsimp[D]
    push_cast at hj
    rw[pow_add] at hj
    linear_combination hj
  exact ⟨j,(eq_div_iff hD.ne').2 (by rw[mul_comm,he])⟩

/-- The actual eventual marked sector can be made adjacent with its
same physical vertex and eventual return retained. -/
theorem actual_refine_marked_adjacent {d p N:ℕ}(hd:2≤d)(hN:0<N){c a:ℂ}
    (hc:c∈multibrotSet d)(hper:ExactPeriodicPoint d c a p)(hMu:cycleMultiplier d c a p≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    {E:Set ℂ}(hAtt:AttachedMarked hd c a E):
    AttachedMarkedAdjacent hd c a E:=by
  intro z hz
  obtain ⟨R,hx,⟨m,hm⟩,hzR,hDis,hCl⟩:=hAtt z hz
  obtain ⟨hFin,D,hD,hLat⟩:=actual_eventual_mark_lattice hd hN hc hper hMu hA hAP hm
  have hzStar:z∉star d hd c R.x:=by
    intro h
    have hF:=star_filled_inter hd hc (show (phases d hd c R.x).Nonempty from ⟨phaseAngle R.A,norm_phaseAngle _,R.Al⟩)
    have he:z=R.x:=mem_singleton_iff.1 (hF ▸ (show z∈filledJuliaSet d c∩star d hd c R.x from ⟨hz.1,h⟩))
    exact hz.2 (he.symm ▸ hx)
  obtain ⟨P,Q,hPQ,hQ1,hzS⟩:=actual_point_inside_finite_lattice_star_sector hd hc hFin hD hLat R.Al R.Bl
    (phaseAngle_ne_of_strict_turn R.AB R.B1) hzStar
  let S:RaySector hd c:=⟨R.x,P,Q,hPQ.2.2.1,hQ1,hPQ.1,hPQ.2.1⟩
  have hNo:=complete_star_avoids_adjacent_sector hd hc hPQ hQ1
  have hSub:S.reg⊆R.reg:=by
    have he:R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z:=connectedComponentIn_eq hzR
    rw[he]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzS (fun w hw hcut=>
      disjoint_left.1 hNo (union_subset (ray_sub_star hd R.Al) (ray_sub_star hd R.Bl) hcut) hw)
  exact ⟨S,hx,⟨m,hm⟩,hPQ,hzS,hDis.mono subset_rfl hSub⟩

/-- All true inverse components of the marked compact obstacle
preserve the exact actual attaching-sector geometry. -/
theorem actual_iterate_component_marked_attachment {d p N:ℕ}(hd:2≤d)(hN:0<N){c a:ℂ}
    (hc:c∈multibrotSet d)(hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    (hper:ExactPeriodicPoint d c a p)(hMu:cycleMultiplier d c a p≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsConnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKG:K⊆filledJuliaSet d c)(hAtt:AttachedMarked hd c a K):
    ∀t:ℕ,∀x:ℂ,(criticalIter d c)^[t] x∈K→
      let E:=connectedComponentIn (((criticalIter d c)^[t])⁻¹'K) x
      IsCompact E∧IsConnected E∧IsPreconnected Eᶜ∧E.Nontrivial∧E⊆filledJuliaSet d c∧
        AttachedMarked hd c a E:=by
  let f:=criticalIter d c
  intro t
  induction t with
  | zero=>
    intro x hx
    have hxK:x∈K:=hx
    simp only[iterate_zero,preimage_id,hKc.isPreconnected.connectedComponentIn hxK]
    exact ⟨hK,hKc,hKf,hKn,hKG,hAtt⟩
  | succ t ih=>
    intro x hx
    have hFx:f^[t] (f x)∈K:=by rwa[iterate_succ_apply] at hx
    let C:=connectedComponentIn ((f^[t])⁻¹'K) (f x)
    let E:=connectedComponentIn (f⁻¹'C) x
    have hEq:connectedComponentIn ((f^[t+1])⁻¹'K) x=E:=by
      rw[iterate_succ]
      exact actual_inverse_component_compose (by simpa only[iterate_one] using return_continuous d c 1) hFx
    obtain ⟨hCc,hCp,hCf,hCn,hCG,hAttach⟩:=ih (f x) hFx
    have hX:f x∈C:=mem_connectedComponentIn hFx
    obtain ⟨hEc,hEp,hEf⟩:=actual_inverse_component_compact_full (t:=1) hd c hCc hCf (by simpa only[iterate_one] using hX)
    have hShape:=actual_one_step_fine_island_shape hd c hCc hCp hCf hCn hX
    have hMap:MapsTo f E C:=fun z hz=>(show z∈f⁻¹'C from connectedComponentIn_subset _ _ hz)
    have hSurj:SurjOn f E C:=by
      by_cases he:c∈C
      · have hFull:E=f⁻¹'C:=hShape.1 he
        intro w hw
        obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (w-c) (by omega:0<d)
        have heq:f z=w:=by change z^d+c=w;rw[hz,sub_add_cancel]
        exact ⟨z,hFull.symm ▸ (show f z∈C from heq.symm ▸ hw),heq⟩
      · exact (hShape.2 he).surjOn
    have hEn:E.Nontrivial:=by
      obtain ⟨u,hu,v,hv,hne⟩:=hCn
      obtain ⟨z,hz,hez⟩:=hSurj hu
      obtain ⟨w,hw,hew⟩:=hSurj hv
      exact ⟨z,hz,w,hw,fun h=>hne (hez.symm.trans ((congrArg f h).trans hew))⟩
    have hEG:E⊆filledJuliaSet d c:=by
      intro z hz
      have he:f z∈filledJuliaSet d c:=hCG (hMap hz)
      change z∈f⁻¹'filledJuliaSet d c at he
      rwa[preimage_filledJuliaSet hd] at he
    have hEAtt:=actual_one_step_component_marked_attachment hc hReg hCc hCp hCf hCn hCG
      (actual_refine_marked_adjacent hd hN hc hper hMu hA hAP hAttach) hX
    change IsCompact (connectedComponentIn ((f^[t+1])⁻¹'K) x)∧_
    rw[hEq]
    exact ⟨by simpa only[iterate_one] using hEc,by simpa only[iterate_one] using hEp,
      by simpa only[iterate_one] using hEf,hEn,hEG,hEAtt⟩

end GeneralMultibrot.ActualDLIteratedAttachment
