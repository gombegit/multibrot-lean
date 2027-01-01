/- Genuine non-neighbouring inner S5 sides. Both cyclic intervals
between two literal original old host gaps contain another true
mark; rotate the two host phases by ONE actual positively cyclic
return, obtaining four distinct real sectors. Source-only. -/
module
public import GeneralMultibrot.ActualALInnerRotatedHostSector

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPhaseAInnerRotation GeneralMultibrot.ActualPhaseAStarAlternation
open GeneralMultibrot.ActualALInnerRotatedHostSector GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALNonneighbourRotatedSides
set_option maxHeartbeats 3300000

/-- Every actual periodic landing angle has a true next landing angle,
by the genuine finite periodic lattice (NOT an extra finite mark
census). -/
theorem actual_AL_periodic_next_gap {d p:ℕ}(hd:2≤d)(hp:0<p){c x:ℂ}
    (hP:∀a∈landingAngles d hd c x,(phaseAngle a)^(d^p)=phaseAngle a)
    {a:ℝ}(ha:a∈landingAngles d hd c x):
    ∃b:ℝ,NextGap (landingAngles d hd c x) a b:=by
  let den:ℝ:=(d:ℝ)^p-1
  have hden:0<den:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega):1<(d:ℝ)) hp.ne')
  have hLat:∀a∈landingAngles d hd c x,∃j:ℤ,a=(j:ℝ)/den:=by
    intro a hA
    have hE:phaseAngle ((d:ℝ)^p*a)=phaseAngle a:=by
      rw [show (d:ℝ)^p=(↑(d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hP a hA]
    obtain ⟨j,hj⟩:=GeneralMultibrot.ActualCoLandingPeriod.phaseAngle_eq_iff.1 hE
    exact ⟨j,(eq_div_iff hden.ne').2 (by dsimp [den];linear_combination hj)⟩
  exact nextGap_exists_lattice hden (fun _ hA k=>landingAngles_add_int hA k) hLat ha

/-- Actual physical non-neighbour geometry for the two ORIGINAL H1
hosts. It constructs the rotated phases, their unique true incident
cut sectors, and the four genuine ordered gaps. Both rotated host
indices are derived from the SAME iterate t, not independently
selected just to alternate. -/
theorem actual_AL_nonneighbour_rotated_sides {d p q:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    {L:LittleReturn d c p}(L':LittleReturn d c (p*q))(O:ReturnGeom L)
    (S:CellSystem hd c H L X)
    (C:∀k:Fin p,CutCell hd c X (cell d hd c X H (S.sample k)) (actualFlower L' k) H)
    (x:↥X)(i k₀ k₂:Fin p)(hInner:x.1=(criticalIter d c)^[i.val] S.y)
    (j₀:Fin (C k₀).m)(j₂:Fin (C k₂).m)
    (hx₀:((C k₀).b j₀:ℂ)=x.1)(hx₂:((C k₂).b j₂:ℂ)=x.1)
    {a b r s:ℝ}
    (hG₀:NextGap (landingAngles d hd c x.1) a b)
    (hG₂:NextGap (landingAngles d hd c x.1) r s)
    (hSep₀:b<r)(hSep₂:s<a+1)
    (hK₀:cell d hd c X H (S.sample k₀)⊆inside hd c x.1 a b)
    (hK₂:cell d hd c X H (S.sample k₂)⊆inside hd c x.1 r s):
    ∃t:ℕ,0<t∧t<p∧S.oldPeriod∣t∧(criticalIter d c)^[t] x.1=x.1∧
    ∃o:Fin 4→{a:Σk:Fin p,Fin (C k).m // ((C a.1).b a.2:ℂ)=x.1},
      Injective (fun h=>(o h).1.1)∧(o 0).1.1=k₀∧(o 2).1.1=k₂∧
      (o 1).1.1.val=(k₀.val+t)%p∧(o 3).1.1.val=(k₂.val+t)%p∧
    ∃u v:Fin 4→ℝ,
      u 0=a∧v 0=b∧u 2=r∧v 2=s∧u 1=b∧u 3=s∧
      (∀h,NextGap (landingAngles d hd c x.1) (u h) (v h)∧v h<u h+1)∧
      u 0<u 1∧u 1<u 2∧u 2<u 3∧u 3<u 0+1∧
      (∀h,(C (o h).1.1).sector (o h).1.2⊆inside hd c x.1 (u h) (v h))∧
      (∀h,cell d hd c X H (S.sample (o h).1.1)⊆inside hd c x.1 (u h) (v h)):=by
  classical
  have hP:∀α∈landingAngles d hd c x.1,(phaseAngle α)^(d^p)=phaseAngle α:=(S.oldFullReturn x.1 x.2).2
  obtain ⟨e,hG₁⟩:=actual_AL_periodic_next_gap hd i.pos hP hG₀.2.1
  obtain ⟨f,hG₃⟩:=actual_AL_periodic_next_gap hd i.pos hP hG₂.2.1
  have he:e≤r:=by
    by_contra! hn
    exact hG₁.2.2.2.2 r hG₂.1 ⟨hSep₀,hn⟩
  have ha1:a+1∈landingAngles d hd c x.1:=by
    simpa only [Int.cast_one] using landingAngles_add_int hG₀.1 (1:ℤ)
  have hf:f≤a+1:=by
    by_contra! hn
    exact hG₃.2.2.2.2 (a+1) ha1 ⟨hSep₂,hn⟩
  have hb:b<a+1:=by linarith [hG₂.2.2.1]
  have hs:s<r+1:=by linarith [hG₀.2.2.1]
  have he1:e<b+1:=by linarith [hG₀.2.2.1,hG₂.2.2.1]
  have hf1:f<s+1:=by linarith [hG₀.2.2.1,hG₂.2.2.1]
  obtain ⟨t,ht,htp,hDiv,hFix,_,hMove⟩:=actual_state_inner_one_position hd hc L S i
  rw [←hInner] at hFix hMove
  obtain ⟨ε₀,hε₀,hTurn₀⟩:=hMove a b e hG₀ hb hG₁ he1
  obtain ⟨ε₂,hε₂,hTurn₂⟩:=hMove r s f hG₂ hs hG₃ hf1
  let k₁:Fin p:=⟨(k₀.val+t)%p,Nat.mod_lt _ k₀.pos⟩
  let k₃:Fin p:=⟨(k₂.val+t)%p,Nat.mod_lt _ k₂.pos⟩
  have hFr₀:x.1∈frontier (cell d hd c X H (S.sample k₀)):=hx₀ ▸ ((C k₀).b j₀).2.2
  have hFr₂:x.1∈frontier (cell d hd c X H (S.sample k₂)):=hx₂ ▸ ((C k₂).b j₂).2.2
  obtain ⟨hFr₁,hK₁⟩:=actual_AL_inner_rotated_host_sector hd hc hH O S i k₀ x hInner hFr₀ hG₀ hb hG₁ he1 hK₀ t hFix hε₀ hTurn₀
  obtain ⟨hFr₃,hK₃⟩:=actual_AL_inner_rotated_host_sector hd hc hH O S i k₂ x hInner hFr₂ hG₂ hs hG₃ hf1 hK₂ t hFix hε₂ hTurn₂
  let j₁:Fin (C k₁).m:=(C k₁).b.symm ⟨x.1,x.2,hFr₁⟩
  let j₃:Fin (C k₃).m:=(C k₃).b.symm ⟨x.1,x.2,hFr₃⟩
  have hx₁:((C k₁).b j₁:ℂ)=x.1:=congrArg Subtype.val ((C k₁).b.apply_symm_apply ⟨x.1,x.2,hFr₁⟩)
  have hx₃:((C k₃).b j₃:ℂ)=x.1:=congrArg Subtype.val ((C k₃).b.apply_symm_apply ⟨x.1,x.2,hFr₃⟩)
  let o:Fin 4→{a:Σk:Fin p,Fin (C k).m // ((C a.1).b a.2:ℂ)=x.1}:=
    ![⟨⟨k₀,j₀⟩,hx₀⟩,⟨⟨k₁,j₁⟩,hx₁⟩,⟨⟨k₂,j₂⟩,hx₂⟩,⟨⟨k₃,j₃⟩,hx₃⟩]
  let u:Fin 4→ℝ:=![a,b,r,s]
  let v:Fin 4→ℝ:=![b,e,s,f]
  have hu₀:a<b:=hG₀.2.2.1
  have hu₂:r<s:=hG₂.2.2.1
  have hG(h:Fin 4):NextGap (landingAngles d hd c x.1) (u h) (v h)∧v h<u h+1:=by
    fin_cases h
    · exact ⟨hG₀,hb⟩
    · exact ⟨hG₁,he1⟩
    · exact ⟨hG₂,hs⟩
    · exact ⟨hG₃,hf1⟩
  have hΩ(h:Fin 4):cell d hd c X H (S.sample (o h).1.1)⊆inside hd c x.1 (u h) (v h):=by
    fin_cases h
    · exact hK₀
    · exact hK₁
    · exact hK₂
    · exact hK₃
  have hLt:∀h k:Fin 4,h<k→u h<u k∧u k<u h+1:=by
    intro h k hhk
    fin_cases h <;> fin_cases k
    all_goals norm_num [Fin.lt_def] at hhk
    · change a < b ∧ b < a + 1
      exact ⟨hu₀, hb⟩
    · change a < r ∧ r < a + 1
      exact ⟨by linarith, by linarith⟩
    · change a < s ∧ s < a + 1
      exact ⟨by linarith, hSep₂⟩
    · change b < r ∧ r < b + 1
      exact ⟨hSep₀, by linarith⟩
    · change b < s ∧ s < b + 1
      exact ⟨by linarith, by linarith⟩
    · change r < s ∧ s < r + 1
      exact ⟨hu₂, hs⟩
  have hDis:∀h k:Fin 4,h≠k→phaseAngle (u h)≠phaseAngle (u k):=by
    intro h k hne
    rcases lt_or_gt_of_ne hne with hhk|hkh
    · exact phaseAngle_ne_of_strict_turn (hLt h k hhk).1 (hLt h k hhk).2
    · exact (phaseAngle_ne_of_strict_turn (hLt k h hkh).1 (hLt k h hkh).2).symm
  have ho:Injective (fun h=>(o h).1.1):=by
    intro h k heq
    by_contra hne
    have hS:=S.sampleFree (o h).1.1
    have hz₀:=hΩ h (mem_connectedComponentIn hS)
    have hz₁:=hΩ k (mem_connectedComponentIn (S.sampleFree (o k).1.1))
    change (o h).1.1 = (o k).1.1 at heq
    rw [←heq] at hz₁
    exact disjoint_left.1 (actual_AL_adjacent_sectors_disjoint hd hc.1 (hG h).1 (hG h).2 (hG k).1 (hG k).2 (hDis h k hne)) hz₀ hz₁
  refine ⟨t,ht,htp,hDiv,hFix,o,ho,rfl,rfl,rfl,rfl,u,v,rfl,rfl,rfl,rfl,rfl,rfl,hG,hu₀,hSep₀,hu₂,hSep₂,?_,hΩ⟩
  intro h z hz
  obtain ⟨w,hw,rfl⟩:=hz
  exact hΩ h (((C (o h).1.1).ann.maps hw.1).1)

end GeneralMultibrot.ActualALNonneighbourRotatedSides
