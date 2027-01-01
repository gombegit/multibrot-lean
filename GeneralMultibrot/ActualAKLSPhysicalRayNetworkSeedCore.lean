/- Actual compact marked ray/phase network, split into phase cores,
contact collars, and true positive-height exterior arcs joined at
one equipotential. The global filling is the verified finite local
network QC extension; all literal ray marks and physical phase
germs persist. -/
module
public import GeneralMultibrot.ActualAKLSPhaseNetworkData
public import GeneralMultibrot.ActualAKLSContactBoundaryBundle
public import GeneralMultibrot.ActualAKLSPuncturedRaySeed
public import GeneralMultibrot.ActualNarrowGateDigit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualAKLSPuzzleSeamContacts GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualNarrowGateDigit
namespace GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

/-- Precisely the analytic compact-network filling interface. The
physical packing below is verified independently, and the final
export supplies this premise using the actual analytic filler. -/
def FiniteCompactNetworkSeedLaw (ι:Type*) [Fintype ι]:Prop:=
  ∀(K U:Option ι→Set ℂ)(F:Option ι→ℂ→ℂ)
    (β:ι→NoWanderingDomains.BeltramiCoeff)
    (hK:∀i,IsCompact (K i))(hU:∀i,IsOpen (U i))(hKU:∀i,K i⊆U i)
    (hCont:∀i,ContinuousOn (F i) (U i))(hInj:∀i,InjOn (F i) (U i))
    (hQC:∀i,NoWanderingDomains.IsQCAnalytic (F (some i)) (β i))
    (hVal:∀i j,∀z∈K i,∀w∈K j,F i z=F j w↔z=w)
    (hGerm:∀i j,∀z∈K i∩K j,F i=ᶠ[𝓝 z]F j)
    {R k:ℝ}(hk0:0≤k)(hk:k<1)(hB:∀i,(β i).normInf≤k)
    (hBound:∀i:ι,U (some i)⊆closedBall (0:ℂ) R)
    {T W:Set ℂ}(hT:IsOpen T)(hW:IsOpen W)(hWT:W⊆T)(hUT:U none⊆T)
    (hA:DifferentiableOn ℂ (F none) T)(hAI:InjOn (F none) T)
    (hWdis:∀i:ι,Disjoint (U (some i)) W)
    (hImgdis:∀i:ι,Disjoint (F (some i) '' U (some i)) (F none '' W))
    (hCon:IsConnected (⋃i,K i))(hMiss:IsCompact Wᶜ)
    (hHull:Wᶜ⊆filledHull (⋃i,K i))
    (hFar:∀R:ℝ,∃S,∀z:ℂ,S<‖z‖→R<‖F none z‖),
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧
      (∀i,∀z∈K i,G=ᶠ[𝓝 z] F i)∧EqOn G (F none) (filledHull (⋃i,K i))ᶜ


lemma canon_ray {d:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d){u:ℂ}
    (hu:‖u‖=1){t:ℝ}(ht:0<t):
    canon d hd a b (actualRay d hd a u t)=actualRay d hd b u t:=by
  unfold canon actualRay
  rw [ray_phi hd (globalChart d hd) ha hu ht]
  rfl

lemma canon_green {d:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {z:ℂ}(hz:z∉filledJuliaSet d a):
    greenPotential d b (canon d hd a b z)=greenPotential d a z:=by
  have hPos:=greenPotential_pos_of_not_mem_filled hd hz
  obtain ⟨⟨t,θ⟩,ht,hG,he⟩:=physicalStrip_onto hd ha hPos
  have hR:physicalStrip hd a (t,θ)=actualRay d hd a (phaseAngle θ) t:=physicalStrip_eq_angle_ray _ _ _ _
  rw [←he,hR,canon_ray hd ha (norm_phaseAngle _) ht]
  change greenPotential d b (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ) t)=
    greenPotential d a (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t)
  rw [ray_green hd (globalChart d hd) hb (norm_phaseAngle _) ht,
    ray_green hd (globalChart d hd) ha (norm_phaseAngle _) ht]

theorem actual_phase_network_seed_core {ι γ:Type*}[Fintype ι][Fintype γ]
    (hSeed:FiniteCompactNetworkSeedLaw (ι⊕ι))
    {d:ℕ}{hd:2≤d}{a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (P:PhaseNetwork (ι:=ι) (γ:=γ) d hd a b):
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧
      EqOn G P.Q (⋃i,P.K i)∧
      (∀i,∀z∈P.K i\{P.x (P.group i)},G=ᶠ[𝓝 z]P.H i)∧
      (∀i,∀t>0,G (actualRay d hd a (phaseAngle (P.θ i)) t)=actualRay d hd b (phaseAngle (P.θ i)) t)∧
      ExteriorMark d hd a b 2 G:=by
  classical
  let x(i:ι):ℂ:=P.x (P.group i)
  let y(i:ι):ℂ:=P.y (P.group i)
  let Z:=⋃i,P.K i
  let B:=canon d hd a b
  let T:=(filledJuliaSet d a)ᶜ
  have hZfill:Z⊆filledJuliaSet d a:=iUnion_subset P.hFilled
  have hTo:IsOpen T:=(isClosed_filledJuliaSet hd a).isOpen_compl
  have hB:=actual_exterior_conjugacy d hd ha hb
  have hBI:InjOn B T:=hB.1
  have hBD:DifferentiableOn ℂ B T:=hB.2.1
  have hBg:∀z∈T,greenPotential d b (B z)=greenPotential d a z:=fun z hz=>canon_green hd ha hb hz
  have hBout:MapsTo B T (filledJuliaSet d b)ᶜ:=by
    intro z hz h
    have h0:=greenPotential_zero_of_mem_filled hd h
    rw [hBg z hz] at h0
    exact (greenPotential_pos_of_not_mem_filled hd hz).ne' h0
  let R(i:ι):ℝ→ℂ:=completedRay hd a (P.θ i) (x i)
  have hRc(i:ι):Continuous (R i):=completedRay_continuous hd ha
    (by simp only [physicalStrip_eq_angle_ray];exact P.hLand i)
  have hRt(i:ι)(t:ℝ)(ht:0<t):R i t=actualRay d hd a (phaseAngle (P.θ i)) t:=by
    unfold R completedRay extendLanding
    rw [if_pos ht]
    exact physicalStrip_eq_angle_ray _ _ _ _
  have hR0(i:ι):R i 0=x i:=by simp [R,completedRay,extendLanding]
  have hRg(i:ι)(t:ℝ)(ht:0≤t):greenPotential d a (R i t)=t:=completedRay_green hd ha
    (by simp only [physicalStrip_eq_angle_ray];exact P.hLand i) t ht
  have hRoff(i:ι)(t:ℝ)(ht:0<t):R i t∈T:=fun h=>ht.ne' ((hRg i t ht.le).symm.trans (greenPotential_zero_of_mem_filled hd h))
  choose δ hδ hPatch using P.hPatch
  choose s hs hRay using P.hRay
  let ε(i:ι):ℝ:=δ i/2
  let t₀(i:ι):ℝ:=min (s i) 1/2
  have hε(i:ι):0<ε i:=half_pos (hδ i)
  have hεlt(i:ι):ε i<δ i:=by dsimp [ε];linarith [hδ i]
  have ht₀(i:ι):0<t₀ i:=half_pos (lt_min (hs i) one_pos)
  have ht₀s(i:ι):t₀ i<s i:=by dsimp [t₀];linarith [min_le_left (s i) 1,hs i]
  have ht₀1(i:ι):t₀ i<1:=by dsimp [t₀];linarith [min_le_right (s i) 1]
  let Core(i:ι):Set ℂ:=P.K i\ball (x i) (ε i/2)
  let Near(i:ι):Set ℂ:=P.K i∩closedBall (x i) (ε i)∪R i '' Icc 0 (t₀ i)
  let L₂:Set ℂ:={z:ℂ|greenPotential d a z=2}
  let Ext:Set ℂ:=L₂∪⋃i,R i '' Icc (t₀ i/2) 2
  let K:Option (ι⊕ι)→Set ℂ
    | none=>Ext
    | some (Sum.inl i)=>Core i
    | some (Sum.inr i)=>Near i
  let F:Option (ι⊕ι)→ℂ→ℂ
    | none=>B
    | some (Sum.inl i)=>P.H i
    | some (Sum.inr i)=>P.C (P.group i)
  let βF:ι⊕ι→NoWanderingDomains.BeltramiCoeff
    | Sum.inl i=>P.βH i
    | Sum.inr i=>P.βC (P.group i)
  have hGcont:Continuous (greenPotential d a):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hGcont':Continuous (greenPotential d b):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hL₂Eq:(fun u:ℝ=>physicalStrip hd a (2,u)) '' Icc 0 1=L₂:=actual_green_circle_range hd ha (by norm_num)
  have hL₂c:IsCompact L₂:=hL₂Eq ▸ isCompact_Icc.image (continuous_iff_continuousAt.2 fun u=>(actual_green_circle_analytic hd ha (H:=2) (by norm_num) u).continuousAt)
  have hL₂conn:IsConnected L₂:=hL₂Eq ▸ (isConnected_Icc (by norm_num: (0:ℝ)≤1)).image _
    (by
      have hA:=actual_green_circle_analytic hd ha (H:=2) (by norm_num)
      exact (continuous_iff_continuousAt.2 fun u=>(hA u).continuousAt).continuousOn)
  have hK:∀i,IsCompact (K i)
    | none=>hL₂c.union (isCompact_iUnion fun i=>isCompact_Icc.image (hRc i))
    | some (Sum.inl i)=>(P.hK i).inter_right isOpen_ball.isClosed_compl
    | some (Sum.inr i)=>((P.hK i).inter_right isClosed_closedBall).union (isCompact_Icc.image (hRc i))
  have hFQC:∀i:ι⊕ι,NoWanderingDomains.IsQCAnalytic (F (some i)) (βF i)
    | Sum.inl i=>P.hH i
    | Sum.inr i=>P.hC _
  have hCoreZ(i:ι):Core i⊆Z:=fun z hz=>mem_iUnion.2 ⟨i,hz.1⟩
  have hNearValue(i:ι){z:ℂ}(hz:z∈Near i):
      (z∈Z∧P.C (P.group i) z=P.Q z)∨(z∈T∧P.C (P.group i) z=B z):=by
    rcases hz with hz|⟨t,ht,rfl⟩
    · refine Or.inl ⟨mem_iUnion.2 ⟨i,hz.1⟩,?_⟩
      by_cases he:z=x i
      · rw [he,P.hCx,P.hQx]
      · have hNear:z∈ball (x i) (δ i):=closedBall_subset_ball (hεlt i) hz.2
        exact ((hPatch i z ⟨⟨hz.1,he⟩,hNear⟩).self_of_nhds).trans (P.hHQ i hz.1)
    · by_cases ht0:t=0
      · rw [ht0,hR0]
        exact Or.inl ⟨mem_iUnion.2 ⟨i,P.hx i⟩,(P.hCx _).trans (P.hQx i).symm⟩
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htS:t<s i:=ht.2.trans_lt (ht₀s i)
        refine Or.inr ⟨hRoff i t htP,?_⟩
        rw [hRt i t htP,(hRay i t ⟨htP,htS⟩).1]
        exact (canon_ray hd ha (norm_phaseAngle _) htP).symm
  have hExtT:Ext⊆T:=by
    intro z hz hZ
    rcases hz with h|h
    · exact (by norm_num: (2:ℝ)≠0) (h.symm.trans (greenPotential_zero_of_mem_filled hd hZ))
    · obtain ⟨i,hi⟩:=mem_iUnion.1 h
      obtain ⟨t,ht,he⟩:=hi
      exact hRoff i t ((half_pos (ht₀ i)).trans_le ht.1) (he ▸ hZ)
  have hValPiece(i:Option (ι⊕ι))(z:ℂ)(hz:z∈K i):
      (z∈Z∧F i z=P.Q z)∨(z∈T∧F i z=B z):=by
    cases i with
    | none=>exact Or.inr ⟨hExtT hz,rfl⟩
    | some j=>
      cases j with
      | inl i=>exact Or.inl ⟨hCoreZ i hz,P.hHQ i hz.1⟩
      | inr i=>exact hNearValue i hz
  have hVals(i j:Option (ι⊕ι))(z:ℂ)(hz:z∈K i)(w:ℂ)(hw:w∈K j):F i z=F j w↔z=w:=by
    rcases hValPiece i z hz with ⟨hzZ,hzF⟩|⟨hzT,hzF⟩ <;>
      rcases hValPiece j w hw with ⟨hwZ,hwF⟩|⟨hwT,hwF⟩
    · rw [hzF,hwF];exact P.hQinj.eq_iff hzZ hwZ
    · rw [hzF,hwF]
      constructor
      · intro he;exact False.elim (hBout hwT (he ▸ P.hQfill hzZ))
      · intro he;exact False.elim (hwT (he ▸ hZfill hzZ))
    · rw [hzF,hwF]
      constructor
      · intro he;exact False.elim (hBout hzT (he.symm ▸ P.hQfill hwZ))
      · intro he;exact False.elim (hzT (he.symm ▸ hZfill hwZ))
    · rw [hzF,hwF];exact hBI.eq_iff hzT hwT
  have hCoreOff(i:ι):x i∉Core i:=fun he=>he.2 (mem_ball_self (half_pos (hε i)))
  have hCoreNear(i j:ι){z:ℂ}(hz: z∈Core i∩Near j):i=j∧z∈P.K i∩closedBall (x i) (ε i):=by
    rcases hz.2 with h|⟨t,ht,he⟩
    · have hij:i=j:=by
        by_contra hn
        have he:z=x i:=mem_singleton_iff.1 (P.hMeet i j hn ⟨hz.1.1,h.1⟩)
        exact hCoreOff i (by rw [←he];exact hz.1)
      exact ⟨hij,by subst j;exact h⟩
    · by_cases ht0:t=0
      · rw [ht0,hR0] at he
        have hKj:z∈P.K j:=he ▸ P.hx j
        by_cases hij:i=j
        · subst j
          exact False.elim (hCoreOff i (he.symm ▸ hz.1))
        · have he':z=x i:=mem_singleton_iff.1 (P.hMeet i j hij ⟨hz.1.1,hKj⟩)
          exact False.elim (hCoreOff i (by rw [←he'];exact hz.1))
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact False.elim (hRoff j t htP (he.symm ▸ P.hFilled i hz.1.1))
  have hNearNear(i j:ι){z:ℂ}(hz:z∈Near i∩Near j):P.group i=P.group j:=by
    by_contra hn
    have hij:i≠j:=fun h=>hn (congrArg P.group h)
    have hxy:x i≠x j:=fun he=>hn (P.hxInj he)
    rcases hz.1 with hi|⟨t,ht,he⟩ <;> rcases hz.2 with hj|⟨u,hu,he'⟩
    · have h1:=P.hMeet i j hij ⟨hi.1,hj.1⟩
      have h2:=P.hMeet j i hij.symm ⟨hj.1,hi.1⟩
      exact hxy (h1.symm.trans h2)
    · by_cases hu0:u=0
      · rw [hu0,hR0] at he'
        have h1:=P.hMeet i j hij ⟨hi.1,he' ▸ P.hx j⟩
        exact hxy (h1.symm.trans he'.symm)
      · exact hRoff j u (lt_of_le_of_ne hu.1 (Ne.symm hu0)) (he'.symm ▸ P.hFilled i hi.1)
    · by_cases ht0:t=0
      · rw [ht0,hR0] at he
        have h2:=P.hMeet j i hij.symm ⟨hj.1,he ▸ P.hx i⟩
        exact hxy (he.trans h2)
      · exact hRoff i t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (he.symm ▸ P.hFilled j hj.1)
    · have hTU:t=u:=by rw [←hRg i t ht.1,←hRg j u hu.1,he,he']
      subst u
      by_cases ht0:t=0
      · rw [ht0,hR0] at he he'
        exact hxy (he.trans he'.symm)
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have heR:=he.trans he'.symm
        rw [hRt i t htP,hRt j t htP] at heR
        have hPhase:phaseAngle (P.θ i)=phaseAngle (P.θ j):=by
          have h:=congrArg (globalPhi d hd a) heR
          rw [show globalPhi d hd a (actualRay d hd a (phaseAngle (P.θ i)) t)=(Real.exp t:ℂ)*phaseAngle (P.θ i) from ray_phi hd (globalChart d hd) ha (norm_phaseAngle _) htP,
            show globalPhi d hd a (actualRay d hd a (phaseAngle (P.θ j)) t)=(Real.exp t:ℂ)*phaseAngle (P.θ j) from ray_phi hd (globalChart d hd) ha (norm_phaseAngle _) htP] at h
          exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') h
        have hLi:=P.hLand i
        have hLj:=P.hLand j
        change Tendsto (rayPt _ a (phaseAngle (P.θ i))) _ _ at hLi
        change Tendsto (rayPt _ a (phaseAngle (P.θ j))) _ _ at hLj
        rw [hPhase] at hLi
        exact hxy (tendsto_nhds_unique hLi hLj)
  have hPatchCore(i:ι){z:ℂ}(hz:z∈Core i∩Near i):P.H i=ᶠ[𝓝 z]P.C (P.group i):=by
    have h:= (hCoreNear i i hz).2
    have hne:z≠x i:=fun he=>hCoreOff i (he ▸ hz.1)
    exact (hPatch i z ⟨⟨h.1,hne⟩,closedBall_subset_ball (hεlt i) h.2⟩).symm
  have hNearExt(i:ι){z:ℂ}(hz:z∈Near i∩Ext):P.C (P.group i)=ᶠ[𝓝 z]B:=by
    rcases hz.1 with h|⟨t,ht,rfl⟩
    · exact False.elim (hExtT hz.2 (P.hFilled i h.1))
    · by_cases ht0:t=0
      · rw [ht0,hR0] at hz
        exact False.elim (hExtT hz.2 (P.hFilled i (P.hx i)))
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        rw [hRt i t htP]
        exact (hRay i t ⟨htP,ht.2.trans_lt (ht₀s i)⟩).2
  have hGerms(i j:Option (ι⊕ι))(z:ℂ)(hz:z∈K i∩K j):F i=ᶠ[𝓝 z]F j:=by
    cases i with
    | none=>
      cases j with
      | none=>rfl
      | some j=>cases j with
        | inl j=>exact False.elim (hExtT hz.1 (P.hFilled j hz.2.1))
        | inr j=>exact (hNearExt j ⟨hz.2,hz.1⟩).symm
    | some i=>cases i with
      | inl i=>cases j with
        | none=>exact False.elim (hExtT hz.2 (P.hFilled i hz.1.1))
        | some j=>cases j with
          | inl j=>
            by_cases he:i=j
            · subst j;rfl
            · have he':z=x i:=mem_singleton_iff.1 (P.hMeet i j he ⟨hz.1.1,hz.2.1⟩)
              exact False.elim (hCoreOff i (by rw [←he'];exact hz.1))
          | inr j=>
            have he:=(hCoreNear i j hz).1
            subst j
            exact hPatchCore i hz
      | inr i=>cases j with
        | none=>exact hNearExt i hz
        | some j=>cases j with
          | inl j=>
            have he:=(hCoreNear j i ⟨hz.2,hz.1⟩).1
            subst j
            exact (hPatchCore i ⟨hz.2,hz.1⟩).symm
          | inr j=>
            have he:=hNearNear i j hz
            change P.C (P.group i)=ᶠ[𝓝 z]P.C (P.group j)
            rw [he]

  let Cnet:=⋃i,K i
  let V(i:Option ι):Set ℂ:=match i with
    | none=>L₂
    | some i=>L₂∪(P.K i∪R i '' Icc 0 2)
  have hCeq:Cnet=⋃i,V i:=by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      cases i with
      | none=>
        rcases hi with h|h
        · exact mem_iUnion.2 ⟨none,h⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.1 h
          obtain ⟨t,ht,rfl⟩:=hi
          exact mem_iUnion.2 ⟨some i,Or.inr (Or.inr ⟨t,⟨(half_pos (ht₀ i)).le.trans ht.1,ht.2⟩,rfl⟩)⟩
      | some j=>cases j with
        | inl i=>exact mem_iUnion.2 ⟨some i,Or.inr (Or.inl hi.1)⟩
        | inr i=>
          rcases hi with hi|⟨t,ht,rfl⟩
          · exact mem_iUnion.2 ⟨some i,Or.inr (Or.inl hi.1)⟩
          · exact mem_iUnion.2 ⟨some i,Or.inr (Or.inr ⟨t,⟨ht.1,ht.2.trans ((ht₀1 i).le.trans (by norm_num))⟩,rfl⟩)⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      cases i with
      | none=>exact mem_iUnion.2 ⟨none,Or.inl hi⟩
      | some i=>
        rcases hi with h|h
        · exact mem_iUnion.2 ⟨none,Or.inl h⟩
        · rcases h with h|⟨t,ht,rfl⟩
          · by_cases he:z∈ball (x i) (ε i/2)
            · exact mem_iUnion.2 ⟨some (Sum.inr i),Or.inl ⟨h,closedBall_subset_closedBall
                (by linarith [hε i]) (ball_subset_closedBall he)⟩⟩
            · exact mem_iUnion.2 ⟨some (Sum.inl i),⟨h,he⟩⟩
          · by_cases ht0:t≤t₀ i
            · exact mem_iUnion.2 ⟨some (Sum.inr i),Or.inr ⟨t,⟨ht.1,ht0⟩,rfl⟩⟩
            · exact mem_iUnion.2 ⟨none,Or.inr (mem_iUnion.2 ⟨i,⟨t,⟨by linarith [ht₀ i],ht.2⟩,rfl⟩⟩)⟩
  have hVconn(i:Option ι):IsConnected (V i):=by
    cases i with
    | none=>exact hL₂conn
    | some i=>
      have hRconn:IsConnected (R i '' Icc 0 2):=(isConnected_Icc (by norm_num: (0:ℝ)≤2)).image _ (hRc i).continuousOn
      have hMeet:(P.K i∩R i '' Icc 0 2).Nonempty:=⟨x i,P.hx i,⟨0,by norm_num,hR0 i⟩⟩
      have hJoin:IsConnected (P.K i∪R i '' Icc 0 2):=(P.hConn i).union hMeet hRconn
      have hMeet' : (L₂∩(P.K i∪R i '' Icc 0 2)).Nonempty:=
        ⟨R i 2,hRg i 2 (by norm_num),Or.inr ⟨2,by norm_num,rfl⟩⟩
      exact hL₂conn.union hMeet' hJoin
  obtain ⟨v,hv⟩:=hL₂conn.nonempty
  have hAllMeet:(⋂i,V i).Nonempty:=⟨v,mem_iInter.2 (fun i=>by cases i with | none=>exact hv | some i=>exact Or.inl hv)⟩
  have hCconn:IsConnected Cnet:=by
    rw [hCeq]
    exact ⟨⟨v,mem_iUnion.2 ⟨none,hv⟩⟩,isPreconnected_iUnion hAllMeet (fun i=>(hVconn i).isPreconnected)⟩
  have hCgreen:Cnet⊆{z:ℂ|greenPotential d a z≤2}:=by
    rw [hCeq]
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    cases i with
    | none=>exact ((show greenPotential d a z=2 from hi)).le
    | some i=>
      rcases hi with h|h
      · exact ((show greenPotential d a z=2 from h)).le
      · rcases h with h|⟨t,ht,rfl⟩
        · change greenPotential d a z≤2
          rw [greenPotential_zero_of_mem_filled hd (P.hFilled i h)];norm_num
        · change greenPotential d a (R i t)≤2
          rw [hRg i t ht.1];exact ht.2
  let W:Set ℂ:={z:ℂ|2<greenPotential d a z}
  have hWo:IsOpen W:=isOpen_lt continuous_const hGcont
  have hWT:W⊆T:=by
    intro z hz he
    change 2<greenPotential d a z at hz
    rw [greenPotential_zero_of_mem_filled hd he] at hz
    norm_num at hz
  have hMiss:IsCompact Wᶜ:=Metric.isCompact_of_isClosed_isBounded hWo.isClosed_compl
    ((green_sublevel_bounded hd a 3).subset (by
      intro z hz
      change ¬(2<greenPotential d a z) at hz
      change greenPotential d a z<3
      exact (le_of_not_gt hz).trans_lt (by norm_num)))
  have hHull:Wᶜ⊆filledHull Cnet:=by
    intro z hz
    by_cases he:z∈Cnet
    · exact subset_filledHull he
    · apply mem_filledHull_iff.2
      apply (green_sublevel_bounded hd a 3).subset
      intro w hw
      have hzw:greenPotential d a w≤2:=by
        by_contra h
        have hZz:greenPotential d a z≤2:=le_of_not_gt (show ¬(2<greenPotential d a z) from hz)
        obtain ⟨v,hv,hvG⟩:=isPreconnected_connectedComponentIn.intermediate_value
          (mem_connectedComponentIn he) hw hGcont.continuousOn (show (2:ℝ)∈Icc (greenPotential d a z) (greenPotential d a w) from ⟨hZz,le_of_lt (lt_of_not_ge h)⟩)
        have hvC:v∈Cnet:=mem_iUnion.2 ⟨none,Or.inl hvG⟩
        exact connectedComponentIn_subset _ _ hv hvC
      exact hzw.trans_lt (by norm_num)
  have hWconn:IsPreconnected W:=actual_green_high_preconnected hd ha (by norm_num)
  have hWb:¬IsBounded W:=by
    have hEv:∀ᶠ z in cobounded ℂ,2<greenPotential d a z:=(green_at_infinity d hd a).eventually (eventually_gt_atTop 2)
    obtain ⟨r,_,hr⟩:=(Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.1 hEv
    intro h
    obtain ⟨S,hS⟩:=h.subset_closedBall (0:ℂ)
    let z:ℂ:=((max r S+1):ℝ)
    have hN:‖z‖>max r S:=by dsimp [z];rw [norm_real];exact lt_of_lt_of_le (lt_add_one _) (le_abs_self _)
    have hZ:z∈W:=hr (fun he=> (lt_of_le_of_lt (le_max_left _ _) hN).not_ge (mem_closedBall_zero_iff.1 he))
    exact (lt_of_le_of_lt (le_max_right _ _) hN).not_ge (mem_closedBall_zero_iff.1 (hS hZ))
  have hWout:W⊆(filledHull Cnet)ᶜ:=by
    intro z hz h
    have hsub:W⊆Cnetᶜ:=fun w hw he=>(show 2<greenPotential d a w from hw).not_ge (hCgreen he)
    exact hWb ((mem_filledHull_iff.1 h).subset (hWconn.subset_connectedComponentIn hz hsub))
  let U:Option (ι⊕ι)→Set ℂ
    | none=>T
    | some j=>{z|greenPotential d a z<2∧greenPotential d b (F (some j) z)<2}
  have hU(i:Option (ι⊕ι)):IsOpen (U i):=by
    cases i with
    | none=>exact hTo
    | some i=>exact (isOpen_lt hGcont continuous_const).inter (isOpen_lt (hGcont'.comp (hFQC i).1.1.continuous) continuous_const)
  have hKsmall(i:ι⊕ι)(z:ℂ)(hz:z∈K (some i)):greenPotential d a z<2∧greenPotential d b (F (some i) z)<2:=by
    have hG0:greenPotential d a z<2:=by
      cases i with
      | inl i=>rw [greenPotential_zero_of_mem_filled hd (P.hFilled i hz.1)];norm_num
      | inr i=>
        rcases hz with h|⟨t,ht,rfl⟩
        · rw [greenPotential_zero_of_mem_filled hd (P.hFilled i h.1)];norm_num
        · rw [hRg i t ht.1];exact ht.2.trans_lt ((ht₀1 i).trans (by norm_num))
    refine ⟨hG0,?_⟩
    rcases hValPiece (some i) z hz with ⟨hZ,hF⟩|⟨hZ,hF⟩
    · rw [hF,greenPotential_zero_of_mem_filled hd (P.hQfill hZ)];norm_num
    · rw [hF,hBg _ hZ];exact hG0
  have hKU(i:Option (ι⊕ι)):K i⊆U i:=by cases i with | none=>exact hExtT | some i=>exact hKsmall i
  have hFC(i:Option (ι⊕ι)):ContinuousOn (F i) (U i):=by
    cases i with | none=>exact hBD.continuousOn | some i=>exact (hFQC i).1.1.continuous.continuousOn
  have hFI(i:Option (ι⊕ι)):InjOn (F i) (U i):=by
    cases i with | none=>exact hBI | some i=>exact (hFQC i).1.1.injective.injOn
  obtain ⟨R₀,hR₀⟩:=(green_sublevel_bounded hd a 2).subset_closedBall (0:ℂ)
  have hBd(i:ι⊕ι):U (some i)⊆closedBall (0:ℂ) R₀:=fun z hz=>hR₀ hz.1
  let M:Option (ι⊕ι)→ℝ:=fun i=>match i with | none=>0 | some j=>(βF j).normInf
  obtain ⟨i,_,hMax⟩:=Finset.exists_max_image Finset.univ M (by simp : (Finset.univ:Finset (Option (ι⊕ι))).Nonempty)
  have hk0:0≤M i:=hMax none (Finset.mem_univ _)
  have hk1:M i<1:=by cases i with | none=>norm_num | some i=>exact (βF i).normInf_lt_one
  have hkBound(i':ι⊕ι):(βF i').normInf≤M i:=hMax (some i') (Finset.mem_univ _)
  have hDisW(i:ι⊕ι):Disjoint (U (some i)) W:=disjoint_left.2 (fun z hz hw=> (not_lt_of_gt hw) hz.1)
  have hDisB(i:ι⊕ι):Disjoint (F (some i) '' U (some i)) (B '' W):=by
    apply disjoint_left.2
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have h:=hz.2
    rw [←he,hBg _ (hWT hw)] at h
    exact (not_lt_of_gt (show 2<greenPotential d a w from hw)) h
  have hFar:∀R:ℝ,∃S,∀z:ℂ,S<‖z‖→R<‖B z‖:=by
    have he:∀ᶠ z in cobounded ℂ,‖B z-z‖<1:=(hB.2.2.1.norm.eventually (Iio_mem_nhds (by norm_num)))
    obtain ⟨S,_,hS⟩:=(Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.1 he
    intro R
    refine ⟨max S (R+1),?_⟩
    intro z hz
    have h:=hS (fun h=>((le_max_left _ _).trans_lt hz).not_ge (mem_closedBall_zero_iff.1 h))
    have hh:=norm_sub_le (B z-z) (B z)
    rw [show B z-z-B z=-z by ring,norm_neg] at hh
    linarith [((le_max_right _ _).trans_lt hz)]
  obtain ⟨G,bG,hG,hGK,hExt⟩:=hSeed K U F βF hK hU hKU hFC hFI hFQC hVals hGerms
    hk0 hk1 hkBound hBd hTo hWo hWT subset_rfl hBD hBI hDisW hDisB hCconn hMiss hHull hFar
  have hGphase(i:ι)(z:ℂ)(hz:z∈P.K i):G z=P.Q z:=by
    by_cases he:z∈ball (x i) (ε i/2)
    · have hNear:z∈Near i:=Or.inl ⟨hz,closedBall_subset_closedBall (by linarith [hε i]) (ball_subset_closedBall he)⟩
      have hEq:=(hGK (some (Sum.inr i)) z hNear).self_of_nhds
      rcases hNearValue i hNear with h|h
      · exact hEq.trans h.2
      · exact False.elim (h.1 (P.hFilled i hz))
    · exact ((hGK (some (Sum.inl i)) z ⟨hz,he⟩).self_of_nhds).trans (P.hHQ i hz)
  refine ⟨G,bG,hG,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact hGphase i z hi
  · intro i z hz
    by_cases he:z∈ball (x i) (ε i/2)
    · have hNear:z∈Near i:=Or.inl ⟨hz.1,closedBall_subset_closedBall (by linarith [hε i]) (ball_subset_closedBall he)⟩
      exact (hGK (some (Sum.inr i)) z hNear).trans
        (hPatch i z ⟨hz,ball_subset_ball (by linarith [hεlt i,hε i]) he⟩)
    · exact hGK (some (Sum.inl i)) z ⟨hz.1,he⟩
  · intro i t ht
    by_cases ht0:t≤t₀ i
    · have he:R i t∈Near i:=Or.inr ⟨t,⟨ht.le,ht0⟩,rfl⟩
      have hEq:=(hGK (some (Sum.inr i)) _ he).self_of_nhds
      rw [hRt i t ht] at hEq
      exact hEq.trans (hRay i t ⟨ht,ht0.trans_lt (ht₀s i)⟩).1
    · by_cases h2:t≤2
      · have he:R i t∈Ext:=Or.inr (mem_iUnion.2 ⟨i,⟨t,⟨by linarith [ht₀ i],h2⟩,rfl⟩⟩)
        have hEq:=(hGK none _ he).self_of_nhds
        rw [hRt i t ht] at hEq
        exact hEq.trans (canon_ray hd ha (norm_phaseAngle _) ht)
      · have he:R i t∈W:=by
          change 2<greenPotential d a (R i t)
          rw [hRg i t ht.le]
          exact lt_of_not_ge h2
        have hEq:=hExt (hWout he)
        rw [hRt i t ht] at hEq
        exact hEq.trans (canon_ray hd ha (norm_phaseAngle _) ht)
  · intro z hz
    have he:=hExt (hWout hz)
    rw [he]
    have hzW:2<greenPotential d a z:=hz
    refine ⟨(show 0<greenPotential d b (B z) by rw [hBg z (hWT hz)];linarith),?_⟩
    change globalPhi d hd b (globalChi d hd b (globalPhi d hd a z))=globalPhi d hd a z
    have hDom:(a,z)∈dynamicalDomain d:=by
      change greenPotential d a 0<greenPotential d a z
      rw [greenPotential_zero_of_mem hd ha];linarith
    have hNorm:‖globalPhi d hd a z‖=Real.exp (greenPotential d a z):=
      (globalChart d hd).phi_norm (a,z) hDom
    have hRound:(b,globalPhi d hd a z)∈dynamicalRound d:=by
      change Real.exp (greenPotential d b 0)<‖globalPhi d hd a z‖
      rw [greenPotential_zero_of_mem hd hb,Real.exp_zero,hNorm]
      exact Real.one_lt_exp_iff.2 (by linarith)
    exact (globalChart d hd).phi_chi _ hRound

end GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
