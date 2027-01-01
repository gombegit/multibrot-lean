/-
Cyclic adjacency from the true four-ray pair separation principle.
Opposite physical rays cannot be joined by an intrinsic unit-circle
arc avoiding the two transformed boundary phases. A bijective phase
map therefore transfers every actual neighboring pair to neighboring
intrinsic phases, without assuming an orientation sign.
-/
module
public import GeneralMultibrot.ActualSatellitePhaseMapInjective

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualPhaseAdjacencyCore
set_option maxHeartbeats 1900000

/-- Two distinct normalized phases in one open unit turn are distinct. -/
theorem phase_eq_of_normalized_turn {a s t:ℝ} (hs:a≤s) (hs1:s<a+1)
    (ht:a≤t) (ht1:t<a+1) (he:phaseAngle s=phaseAngle t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (phaseAngle_ne_of_strict_turn h (by linarith) he)
  · exact h
  · exact False.elim (phaseAngle_ne_of_strict_turn h (by linarith) he.symm)

/-- True circle image of an interval strictly inside a unit turn is
preconnected, lies on the unit circle, and avoids both phases outside
that interval in the same turn. -/
theorem phase_arc_avoids {a s t z:ℝ} (has:a<s) (hst:s≤t) (ht1:t<a+1)
    (hz:a≤z) (hz1:z<a+1) (hOutside:z<s∨t<z) :
    let S:=phaseAngle '' Icc s t
    IsPreconnected S ∧ (∀v∈S,‖v‖=1) ∧ phaseAngle s∈S ∧ phaseAngle t∈S ∧ phaseAngle z∉S := by
  let S:=phaseAngle '' Icc s t
  have hcont:Continuous phaseAngle := by unfold phaseAngle;fun_prop
  refine ⟨isPreconnected_Icc.image _ hcont.continuousOn,?_,⟨s,⟨le_rfl,hst⟩,rfl⟩,⟨t,⟨hst,le_rfl⟩,rfl⟩,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact norm_phaseAngle w
  · rintro ⟨w,hw,he⟩
    have he' := phase_eq_of_normalized_turn (has.le.trans hw.1) (hw.2.trans_lt ht1) hz hz1 he
    rcases hOutside with h|h <;> linarith [hw.1,hw.2]

/-- An actual separation-preserving full phase bijection maps every
consecutive physical pair to an intrinsically consecutive pair. The
connected-circle test is exactly the actual four-ray low-collar lemma;
there is no assumed model cyclic order statement. -/
theorem adjacency_of_no_opposite_connected_arc {Θ Ξ:Set ℝ} {φ:ℝ→ℂ}
    (hShift:∀s∈Θ,∀k:ℤ,s+k∈Θ)
    (hPeriodic:∀s∈Θ,∀k:ℤ,φ (s+k)=φ s)
    (hInj:∀s∈Θ,∀t∈Θ,φ s=φ t→phaseAngle s=phaseAngle t)
    (hOnto:∀s∈Ξ,∃t∈Θ,φ t=phaseAngle s)
    (hOpp:∀A∈Θ,∀B∈Θ,∀C∈Θ,∀D∈Θ,A<C→C<B→B<D→D<A+1→
      ∀S:Set ℂ,IsPreconnected S→(∀v∈S,‖v‖=1)→φ C∈S→φ D∈S→φ A∉S→φ B∉S→False)
    {A B a b:ℝ} (hG:NextGap Θ A B) (hB1:B<A+1)
    (ha:φ A=phaseAngle a) (hb:φ B=phaseAngle b) (hab:a<b) (hb1:b<a+1) :
    (∀z∈Ξ,z∉Ioo a b) ∨ (∀z∈Ξ,z∉Ioo b (a+1)) := by
  classical
  by_cases hL:∀z∈Ξ,z∉Ioo a b
  · exact Or.inl hL
  · right
    push_neg at hL
    obtain ⟨c,hc,hcI⟩:=hL
    intro d hd hdI
    obtain ⟨C,hC,hCe⟩:=hOnto c hc
    obtain ⟨D,hD,hDe⟩:=hOnto d hd
    obtain ⟨k,hk0,hk1⟩:=normalize_angle_interval A C
    obtain ⟨l,hl0,hl1⟩:=normalize_angle_interval A D
    let C':=C+(k:ℝ)
    let D':=D+(l:ℝ)
    have hC':C'∈Θ := hShift C hC k
    have hD':D'∈Θ := hShift D hD l
    have hCe':φ C'=phaseAngle c := (hPeriodic C hC k).trans hCe
    have hDe':φ D'=phaseAngle d := (hPeriodic D hD l).trans hDe
    have hFar (T:ℝ) (hT:T∈Θ) (hTA:A≤T) (hT1:T<A+1)
        (hTneA:φ T≠φ A) (hTneB:φ T≠φ B) : B<T := by
      have hTA':A<T := by
        apply lt_of_le_of_ne hTA
        intro he
        exact hTneA (congrArg φ he.symm)
      by_contra! he
      rcases he.eq_or_lt with he|he
      · exact hTneB (congrArg φ he)
      · exact hG.2.2.2.2 T hT ⟨hTA',he⟩
    have hCa:B<C' := hFar C' hC' hk0 hk1 (by rw [hCe',ha];exact (phaseAngle_ne_of_strict_turn hcI.1 (hcI.2.trans hb1)).symm) (by rw [hCe',hb];exact phaseAngle_ne_of_strict_turn hcI.2 (by linarith [hcI.1,hb1]))
    have hDa:B<D' := hFar D' hD' hl0 hl1 (by rw [hDe',ha];exact (phaseAngle_ne_of_strict_turn (hab.trans hdI.1) hdI.2).symm) (by rw [hDe',hb];exact (phaseAngle_ne_of_strict_turn hdI.1 (by linarith [hab,hdI.2])).symm)
    rcases lt_trichotomy C' D' with h|h|h
    · -- A < B < C' < D', so A,C' are separated by B,D'. In the
      -- model the closed arc [b,d] contains both transformed B,D'
      -- and avoids transformed A,C'.
      have hpA:=phase_arc_avoids hab hdI.1.le hdI.2 le_rfl (by linarith) (Or.inl hab)
      have hpC:=phase_arc_avoids hab hdI.1.le hdI.2 hcI.1.le (hcI.2.trans hb1) (Or.inl hcI.2)
      let S:=phaseAngle '' Icc b d
      exact hOpp A hG.1 C' hC' B hG.2.1 D' hD' hG.2.2.1 hCa h hl1 S
        hpA.1 hpA.2.1 (by rw [hb];exact hpA.2.2.1) (by rw [hDe'];exact hpA.2.2.2.1)
        (by rw [ha];exact hpA.2.2.2.2) (by rw [hCe'];exact hpC.2.2.2.2)
    · have hh:phaseAngle c=phaseAngle d := hCe'.symm.trans ((congrArg φ h).trans hDe')
      exact phaseAngle_ne_of_strict_turn (hcI.2.trans hdI.1) (by linarith [hcI.1,hdI.2]) hh
    · -- A < B < D' < C', use opposite pair A,D'. The model arc
      -- [c,b] connects both transformed other phases, avoiding A,D'.
      have hpA:=phase_arc_avoids hcI.1 hcI.2.le hb1 le_rfl (by linarith) (Or.inl hcI.1)
      have hpD:=phase_arc_avoids hcI.1 hcI.2.le hb1 (hab.trans hdI.1).le hdI.2 (Or.inr hdI.1)
      let S:=phaseAngle '' Icc c b
      exact hOpp A hG.1 D' hD' B hG.2.1 C' hC' hG.2.2.1 hDa h hk1 S
        hpA.1 hpA.2.1 (by rw [hb];exact hpA.2.2.2.1) (by rw [hCe'];exact hpA.2.2.1)
        (by rw [ha];exact hpA.2.2.2.2) (by rw [hDe'];exact hpD.2.2.2.2)

end GeneralMultibrot.ActualPhaseAdjacencyCore
