/-
Private general-degree Multibrot. At each true inner old star, an
actual iterate of order t<p (a multiple of its physical period)
moves every ray and adjacent sector forward by exactly one cyclic
position. The cyclic successor is proved through genuine actual
order lift and periodic-angle lattice; not assumed from tuning.
This gives the physical angular alternation for AL S5.
-/
module
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.CyclicAdjacentTransitivity
public import GeneralMultibrot.ActualRegularGapImage

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.CyclicAdjacentTransitivity GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRegularGapImage GeneralMultibrot.ActualAdjacentStarCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAInnerRotation
set_option maxHeartbeats 2200000

/-- Exact complete orbit of a periodic anchor with the known actual
q-phase cardinal. Its finite orbit has q distinct phases by minimal
absolute period, hence gives every genuine landing phase. -/
theorem actual_phase_orbit_reaches {d r q:ℕ} (hd:2≤d) (hq:0<q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:PeriodicPointOfPeriod d c x r)
    {A B:ℝ} (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hAP:(phaseAngle A)^(d^(r*q))=phaseAngle A)
    (hAM:∀ k : ℕ, 0 < k → (phaseAngle A)^(d^k)=phaseAngle A → r*q ≤ k)
    (hCard:Nat.card (actualLandedPhases d hd c x)=q) :
    ∃k<q,(phaseAngle A)^(d^(r*k))=phaseAngle B := by
  let Θ:=actualLandedPhases d hd c x
  let D:=d^r
  let g:ℂ→ℂ:=fun z=>z^D
  let u:=phaseAngle A
  have hPre:IsPeriodicPt g q u:=by
    change (fun z:ℂ=>z^D)^[q] u=u
    rw [iterate_phase_power,show D^q=d^(r*q) from (pow_mul d r q).symm];exact hAP
  have hMin:Function.minimalPeriod g u=q:=by
    have hpos:=hPre.minimalPeriod_pos hq
    refine le_antisymm (Nat.le_of_dvd hq hPre.minimalPeriod_dvd) ?_
    have he:=Function.iterate_minimalPeriod (f:=g) (x:=u)
    simp only [g,iterate_phase_power] at he
    have hh:=hAM (r*Function.minimalPeriod g u) (Nat.mul_pos hp.1 hpos) (by rw [pow_mul];exact he)
    exact (Nat.mul_le_mul_left_iff hp.1).1 hh
  have hAll:∀j:ℕ,g^[j] u∈Θ:=by
    intro j
    have he:=phase_lands_iterate hd hc hA (r*j)
    have hIt:orbitPoint d c x (r*j)=x:=(show IsPeriodicPt (criticalIter d c) r x from hp.2).mul_const j
    rw [hIt] at he
    have hE:phaseAngle ((d:ℝ)^(r*j)*A)=g^[j] u:=by
      rw [show (d:ℝ)^(r*j)=((d^(r*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      simp only [g,iterate_phase_power];rw [←pow_mul]
    refine ⟨by rw [←hE];exact norm_phaseAngle _,?_⟩
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (g^[j] u)) _ _
    rw [←hE];exact he
  let P:Fin q→Θ:=fun j=>⟨g^[j.val] u,hAll j.val⟩
  have hInj:Injective P:=by
    intro i j hij
    have he:g^[i.val] u=g^[j.val] u:=congrArg Subtype.val hij
    have hh:Set.InjOn (fun k:ℕ=>g^[k] u) (Iio (Function.minimalPeriod g u)):=Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at hh
    exact Fin.ext (hh i.isLt j.isLt he)
  letI:Finite Θ:=Nat.finite_of_card_ne_zero (by rw [hCard];exact hq.ne')
  have hBij:= (Nat.bijective_iff_injective_and_card P).2 ⟨hInj,by simp [hCard,Θ]⟩
  obtain ⟨k,hk⟩:=hBij.2 (⟨phaseAngle B,norm_phaseAngle B,hB⟩:Θ)
  refine ⟨k.val,k.isLt,?_⟩
  have he:g^[k.val] u=phaseAngle B:=congrArg Subtype.val hk
  simpa only [g,u,D,iterate_phase_power,pow_mul] using he

/-- Periodic angular lattice has a positive gap lower bound. -/
theorem actual_periodic_angle_gap_lower {d p:ℕ} (hd:2≤d) (hp:0<p)
    {Θ:Set ℝ} (hP:∀A∈Θ,(phaseAngle A)^(d^p)=phaseAngle A) :
    ∃δ>0,∀A B,NextGap Θ A B→δ≤B-A := by
  let den:ℝ:=(d:ℝ)^p-1
  have hden:0<den:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega):1<(d:ℝ)) hp.ne')
  have hLat:∀A∈Θ,∃j:ℤ,den*A=j:=by
    intro A hA
    have he:phaseAngle ((d:ℝ)^p*A)=phaseAngle A:=by rw [show (d:ℝ)^p=(↑(d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hP A hA]
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
    exact ⟨j,by dsimp [den];linear_combination hj⟩
  refine ⟨1/den,one_div_pos.mpr hden,?_⟩
  intro A B hAB
  obtain ⟨k,hk⟩:=hLat A hAB.1
  obtain ⟨l,hl⟩:=hLat B hAB.2.1
  have hkl : (k:ℝ)<l:=by rw [←hk,←hl];exact mul_lt_mul_of_pos_left hAB.2.2.1 hden
  have hkl':k<l:=by exact_mod_cast hkl
  have he:(1:ℝ)≤(l:ℝ)-k:=by exact_mod_cast (show (1:ℤ)≤l-k by omega)
  apply (div_le_iff₀ hden).2
  nlinarith [hk,hl]

/-- If a positive iterate fixing a mark sends one landing ray to its
cyclic successor, its actual orientation-preserving lift sends EVERY
landing ray to its own cyclic successor. Absolute ray period p
guarantees surjectivity of the lifted phase map. -/
theorem actual_global_successor_from_one {d p t:ℕ} (hd:2≤d)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:0<p) (ht:t≤p)
    (hFix:orbitPoint d c x t=x) (hRet:orbitPoint d c x p=x)
    (hμ:cycleMultiplier d c x t≠0)
    (hP:∀A∈landingAngles d hd c x,(phaseAngle A)^(d^p)=phaseAngle A)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c x) A B)
    (hStep:(phaseAngle A)^(d^t)=phaseAngle B):
    ∀C D,NextGap (landingAngles d hd c x) C D→(phaseAngle C)^(d^t)=phaseAngle D := by
  let Θ:=landingAngles d hd c x
  obtain ⟨H,hH,hMono,hAdd⟩:=exists_actual_order_lift hd hc hFix hμ
  have hMap:MapsTo H Θ Θ:=fun a ha=>(hH a ha).1
  have hShift:∀a∈Θ,∀k:ℤ,a+k∈Θ:=fun a ha k=>landingAngles_add_int ha k
  have hHP:∀a∈Θ,phaseAngle (H a)=(phaseAngle a)^(d^t):=by
    intro a ha
    obtain ⟨k,hk⟩:=(hH a ha).2
    rw [hk,phaseAngle_add_int,show (d:ℝ)^t=(↑(d^t:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hBack:orbitPoint d c x (p-t)=x:=by
    have he:=hRet
    change (criticalIter d c)^[p] x=x at he
    have hF:(criticalIter d c)^[t] x=x:=hFix
    rw [←Nat.sub_add_cancel ht,iterate_add_apply,hF] at he
    exact he
  have hSurj:∀a∈Θ,∃b∈Θ,H b=a:=by
    intro a ha
    let b:ℝ:=(d:ℝ)^(p-t)*a
    have hb:b∈Θ:=by
      have he:=phase_lands_iterate hd hc ha (p-t)
      rwa [hBack] at he
    have he:phaseAngle (H b)=phaseAngle a:=by
      rw [hHP b hb,show phaseAngle b=(phaseAngle a)^(d^(p-t)) by dsimp [b];rw [show (d:ℝ)^(p-t)=(↑(d^(p-t):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow],
        ←pow_mul,←pow_add,Nat.sub_add_cancel ht,hP a ha]
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
    refine ⟨b+(-k:ℤ),hShift b hb (-k),?_⟩
    rw [hAdd b hb,hk];push_cast;ring
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 ((hHP A hG.1).trans hStep)
  let F:ℝ→ℝ:=fun a=>H a+(-k:ℤ)
  have hFA:F A=B:=by dsimp [F];rw [hk];push_cast;ring
  have hFP:∀a∈Θ,phaseAngle (F a)=(phaseAngle a)^(d^t):=fun a ha=>by
    dsimp [F];rw [phaseAngle_add_int,hHP a ha]
  have hFS:∀a b,NextGap Θ a b→NextGap Θ (F a) (F b):=by
    intro a b h
    exact nextGap_shift hShift (nextGap_map hMap hMono hShift hAdd hSurj h) (-k)
  have hFG:NextGap Θ A (F A):=by rw [hFA];exact hG
  obtain ⟨δ,hδ,hMin⟩:=actual_periodic_angle_gap_lower hd hp hP
  have hIter:∀j:ℕ,NextGap Θ (F^[j] A) (F (F^[j] A)):=by
    intro j
    induction j with
    | zero=>exact hFG
    | succ j ih=>rw [iterate_succ_apply'];exact hFS _ _ ih
  intro C D hCD
  obtain ⟨l,hl,_⟩:=normalize_angle_interval A C
  have hC:C+(l:ℝ)∈Θ:=hShift C hCD.1 l
  obtain ⟨j,hj⟩:=forward_adjacent_reaches hδ hFS hMin hFG (C+(l:ℝ)) hC hl
  have hG':NextGap Θ (C+(l:ℝ)) (F (C+(l:ℝ))):=hj ▸ hIter j
  have hGG:NextGap Θ (C+(l:ℝ)) (D+(l:ℝ)):=nextGap_shift hShift hCD l
  have he:F (C+(l:ℝ))=D+(l:ℝ):=by
    rcases lt_trichotomy (F (C+(l:ℝ))) (D+(l:ℝ)) with h|h|h
    · exact (hGG.2.2.2.2 _ hG'.2.1 ⟨hG'.2.2.1,h⟩).elim
    · exact h
    · exact (hG'.2.2.2.2 _ hGG.2.1 ⟨hGG.2.2.1,h⟩).elim
  have hEq:=hFP (C+(l:ℝ)) hC
  rw [he,phaseAngle_add_int,phaseAngle_add_int] at hEq
  exact hEq.symm

/-- Actual inner-star turn by exactly one positively cyclic position.
The iterate is a multiple of the genuine physical period, strictly
between 0 and total old period p. No independent rotation assumption. -/
theorem actual_state_inner_one_position {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} {X:Set ℂ} (L:LittleReturn d c p)
    (S:CellSystem hd c H L X) (i:Fin p) :
    let x:ℂ:=(criticalIter d c)^[i.val] S.y
    ∃t:ℕ,0<t∧t<p∧S.oldPeriod∣t∧(criticalIter d c)^[t] x=x∧
      (∀C D,NextGap (landingAngles d hd c x) C D→(phaseAngle C)^(d^t)=phaseAngle D)∧
      (∀C D E,NextGap (landingAngles d hd c x) C D→D<C+1→
        NextGap (landingAngles d hd c x) D E→E<D+1→
        ∃ε>0,MapsTo ((criticalIter d c)^[t]) (inside hd c x C D∩ball x ε) (inside hd c x D E)) := by
  dsimp only
  let f:=criticalIter d c
  let x:=f^[i.val] S.y
  let r:=S.oldPeriod
  have hr:S.oldPeriod>0:=S.per.1
  have hp:0<p:=hr.trans S.smaller
  have hDiv:r∣p:=by
    rw [show r=minimalPeriod f S.y from S.per.2.symm]
    exact (show IsPeriodicPt f p S.y from S.returnFix).minimalPeriod_dvd
  obtain ⟨q,heq⟩:=hDiv
  have hq:2≤q:=by
    by_contra! h
    have hp':p≤r:=by
      rw [heq]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show q≤1 by omega)
    exact not_le_of_gt S.smaller hp'
  have hxP:ExactPeriodicPoint d c x r:=exact_periodic_shift S.per i.val
  have hyμ:1<‖cycleMultiplier d c S.y r‖:=hc.2.1 _ _ S.per.periodic
  have hxμ:1<‖cycleMultiplier d c x r‖:=hc.2.1 _ _ hxP.periodic
  have hμ:cycleMultiplier d c x r≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hxμ).ne')
  have hxR:f^[p] x=x:=by dsimp [x];rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,S.returnFix]
  have hP:∀A∈landingAngles d hd c x,(phaseAngle A)^(d^p)=phaseAngle A∧
      ∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k:=fun A hA=>
    actual_orbit_angle_exact_period hd hc.1 S.per (norm_ne_zero_iff.1 ((zero_lt_one.trans hyμ).ne')) hp
      S.gap.1 S.phaseFixed S.phaseMinimal i.val hA
  have hyCard:=actual_satellite_orbit_phase_count hd hq hc.1 S.per hyμ S.gap.1 S.gap.2.1
    (phaseAngle_ne_of_strict_turn S.gap.2.2.1 S.gapWidth) (by rw [←heq];exact S.phaseFixed)
    (by rw [←heq];exact S.phaseMinimal) i.val
  have hA0: (d:ℝ)^i.val*S.A∈landingAngles d hd c x:=phase_lands_iterate hd hc.1 S.gap.1 i.val
  have hB0: (d:ℝ)^i.val*S.B∈landingAngles d hd c x:=phase_lands_iterate hd hc.1 S.gap.2.1 i.val
  have hNe:phaseAngle ((d:ℝ)^i.val*S.A)≠phaseAngle ((d:ℝ)^i.val*S.B):=by
    intro he
    have e:phaseAngle S.A^(d^i.val)=phaseAngle S.B^(d^i.val):=by simpa only [show (d:ℝ)^i.val=(↑(d^i.val:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow] using he
    exact phaseAngle_ne_of_strict_turn S.gap.2.2.1 S.gapWidth
      (landing_power_injective hd (globalChart d hd) hc.1 (periodic_orbit_nonzero_multiplier hd S.per.periodic
        (norm_ne_zero_iff.1 ((zero_lt_one.trans hyμ).ne')) i.val) (norm_phaseAngle _) (norm_phaseAngle _) S.gap.1 S.gap.2.1 e)
  let u:ℝ:=(d:ℝ)^i.val*S.A
  let b0:ℝ:=(d:ℝ)^i.val*S.B
  let den:ℝ:=(d:ℝ)^p-1
  have hden:0<den:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega):1<(d:ℝ)) hp.ne')
  have hLat:∀A∈landingAngles d hd c x,∃j:ℤ,A=(j:ℝ)/den:=by
    intro A hA
    have hE:phaseAngle ((d:ℝ)^p*A)=phaseAngle A:=by
      rw [show (d:ℝ)^p=(↑(d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,(hP A hA).1]
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hE
    exact ⟨j,(eq_div_iff hden.ne').2 (by dsimp [den];linear_combination hj)⟩
  obtain ⟨v,hGap⟩:=nextGap_exists_lattice hden (fun A hA k=>landingAngles_add_int hA k) hLat hA0
  have hGap':NextGap (landingAngles d hd c x) u v:=hGap
  have hv1:v<u+1:=by
    apply lt_of_le_of_ne hGap'.2.2.2.1
    intro he
    obtain ⟨k,hk,hk1⟩:=normalize_angle_interval u b0
    have hkL:b0+(k:ℝ)∈landingAngles d hd c x:=landingAngles_add_int hB0 k
    have huK:u<b0+(k:ℝ):=lt_of_le_of_ne hk (fun he=>hNe ((congrArg phaseAngle he).trans (phaseAngle_add_int b0 k)))
    exact hGap'.2.2.2.2 _ hkL ⟨huK,by rwa [he]⟩
  change NextGap (landingAngles d hd c x) u v at hGap
  obtain ⟨k,hk,hkPhase⟩:=actual_phase_orbit_reaches hd (by omega:0<q) hc.1 hxP.periodic hGap.1 hGap.2.1
    (by rw [←heq];exact (hP _ hGap.1).1) (by rw [←heq];exact (hP _ hGap.1).2) hyCard
  let t:=r*k
  have ht:t<p:=by rw [heq];exact Nat.mul_lt_mul_of_pos_left hk hr
  have ht0:0<t:=by
    apply Nat.pos_of_ne_zero
    intro h
    change t=0 at h
    change (phaseAngle u)^(d^t)=phaseAngle v at hkPhase
    rw [h,pow_zero,pow_one] at hkPhase
    exact phaseAngle_ne_of_strict_turn hGap.2.2.1 hv1 hkPhase
  have hxFix:f^[t] x=x:=by rw [iterate_mul];exact Function.iterate_fixed hxP.periodic.2 k
  have hReg:cycleMultiplier d c x t≠0:=periodic_orbit_nonzero_multiplier hd hxP.periodic hμ t
  have hSucc:=actual_global_successor_from_one hd hc.1 hp ht.le hxFix hxR hReg (fun A hA=>(hP A hA).1) hGap hkPhase
  refine ⟨t,ht0,ht,dvd_mul_right r k,hxFix,hSucc,?_⟩
  intro C D E hCD hD1 hDE hE1
  obtain ⟨R,hGR,hR1,_,ε,hε,hMap⟩:=actual_regular_image_adjacent_gap hd hc.1 hCD hD1 hxFix
    (by rw [deriv_iterate_eq_cycleMultiplier];exact hReg)
  have he:phaseAngle ((d:ℝ)^t*C)=phaseAngle D:=by
    rw [show (d:ℝ)^t=(↑(d^t:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow];exact hSucc C D hCD
  have hEq:=actual_adjacent_sector_eq_of_left_phase_eq hd hGR hDE he
  have hEq':inside hd c x ((d:ℝ)^t*C) R=inside hd c x D E:=hEq
  change MapsTo (f^[t]) (inside hd c x C D∩ball x ε) (inside hd c x ((d:ℝ)^t*C) R) at hMap
  rw [hEq'] at hMap
  exact ⟨ε,hε,hMap⟩

end GeneralMultibrot.ActualPhaseAInnerRotation
