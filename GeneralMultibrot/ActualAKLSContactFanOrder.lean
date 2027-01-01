/- Actual cyclic order of the physically sorted complete contact
fan. The next real landing angle is selected from the full true
turn, then the already checked two-sided physical sector samples
force its successor contour index. For two parameters with the
same whole landing-angle set and reference mark, their ordered
physical contact fans have literally the same labels and length. -/
module
public import GeneralMultibrot.ActualAKLSContactGapAssignment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualAKLSContactGapAssignment
namespace GeneralMultibrot.ActualAKLSContactFanOrder
set_option maxHeartbeats 3500000

theorem actual_complete_contact_fan_successors
    {d n q:ℕ}{hd:2≤d}{a x:ℂ}{C:ContactCoordinate d hd a x n}
    (D:ContactFan C q)(hn:0<n)(ha:a∈multibrotSet d)(hx:x∈filledJuliaSet d a)
    (hq:1<q){θ₀:ℝ}(hBase:(D.R 0).angle=θ₀)(hLast:(D.R q).angle=θ₀+1)
    (hTurn:∀i<q,(D.R i).angle∈landingAngles d hd a x∩Ico θ₀ (θ₀+1))
    (hCover:∀t∈landingAngles d hd a x∩Ico θ₀ (θ₀+1),∃i<q,(D.R i).angle=t)
    (hInj:∀i j,i<q→j<q→phaseAngle (D.R i).angle=phaseAngle (D.R j).angle→i=j):
    ∀i<q,NextGap (landingAngles d hd a x) (D.R i).angle (D.R (i+1)).angle∧
      (D.R (i+1)).angle<(D.R i).angle+1:=by
  classical
  intro i hi
  let Θ:=landingAngles d hd a x
  let A:ℝ:=(D.R i).angle
  have hA:A∈Θ∩Ico θ₀ (θ₀+1):=hTurn i hi
  let S:Set ℝ:={t|t∈Θ∧A<t∧t≤θ₀+1}
  have hSn:θ₀+1∈S:=⟨hLast ▸ (D.R q).land,hA.2.2,le_rfl⟩
  have hIdx(t:ℝ)(ht:t∈S):∃j≤q,(D.R j).angle=t:=by
    by_cases htL:t=θ₀+1
    · exact ⟨q,le_rfl,hLast.trans htL.symm⟩
    · obtain ⟨j,hj,hLab⟩:=hCover t ⟨ht.1,hA.2.1.trans ht.2.1.le,lt_of_le_of_ne ht.2.2 htL⟩
      exact ⟨j,hj.le,hLab⟩
  have hSfin:S.Finite:=(Set.finite_range (fun j:Fin (q+1)=>(D.R j.val).angle)).subset (fun t ht=>by
    obtain ⟨j,hj,hEq⟩:=hIdx t ht
    exact ⟨⟨j,by omega⟩,hEq⟩)
  obtain ⟨B,hB,hMin⟩:=hSfin.isCompact.exists_isMinOn ⟨θ₀+1,hSn⟩ continuous_id.continuousOn
  have hStrict:B<A+1:=by
    rcases eq_or_lt_of_le hA.2.1 with he|hlt
    · have hR1:=hTurn 1 hq
      have hR1n:(D.R 1).angle≠θ₀:=by
        intro h
        have he:phaseAngle (D.R 1).angle=phaseAngle (D.R 0).angle:=congrArg phaseAngle (h.trans hBase.symm)
        exact (by omega: (1:ℕ)≠0) (hInj 1 0 hq D.qpos he)
      have hR1gt:θ₀<(D.R 1).angle:=lt_of_le_of_ne hR1.2.1 hR1n.symm
      have hR1S:(D.R 1).angle∈S:=⟨hR1.1,he ▸ hR1gt,hR1.2.2.le⟩
      have heB:B≤(D.R 1).angle:=hMin hR1S
      linarith [hR1.2.2,he]
    · exact hB.2.2.trans_lt (by linarith)
  have hG:NextGap Θ A B:=by
    refine ⟨hA.1,hB.1,hB.2.1,hStrict.le,?_⟩
    intro z hz hzAB
    have hZ:z∈S:=⟨hz,hzAB.1,hzAB.2.le.trans hB.2.2⟩
    have he:B≤z:=hMin hZ
    exact (not_lt_of_ge he) hzAB.2
  obtain ⟨j,hj,hBj⟩:=hIdx B hB
  have hj0:0<j:=by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,hBase] at hBj
    have hlt:A<B:=hB.2.1
    linarith [hA.2.1,hBj, hlt]
  have hsucc:=D.actual_adjacent_ray_contour_indices hn ha hx hG hStrict hi hj0 hj rfl hBj
  rw [←hsucc,hBj]
  exact ⟨hG,hStrict⟩

/-- The full-turn fan of a true dividing contact has at least
two genuine contours before its final translated endpoint. -/
theorem actual_complete_contact_fan_dividing_count
    {d n q:ℕ}{hd:2≤d}{a x:ℂ}{C:ContactCoordinate d hd a x n}
    (D:ContactFan C q){θ₀:ℝ}(hBase:(D.R 0).angle=θ₀)
    (hCover:∀t∈landingAngles d hd a x∩Ico θ₀ (θ₀+1),∃i<q,(D.R i).angle=t)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    1<q:=by
  obtain ⟨θ,hθ,hNe⟩:=hTwo
  let k:ℤ:=⌊θ-θ₀⌋
  let t:ℝ:=θ-(k:ℝ)
  have hT:t=θ+(-k:ℤ):=by dsimp [t];push_cast;ring
  have htLand:t∈landingAngles d hd a x:=hT.symm ▸ landingAngles_add_int hθ (-k)
  have htPhase:phaseAngle t=phaseAngle θ:=by rw [hT,phaseAngle_add_int]
  have htTurn:t∈Ico θ₀ (θ₀+1):=by
    refine ⟨?_,?_⟩
    · dsimp [t,k];linarith [Int.floor_le (θ-θ₀)]
    · dsimp [t,k];linarith [Int.lt_floor_add_one (θ-θ₀)]
  obtain ⟨i,hi,hLab⟩:=hCover t ⟨htLand,htTurn⟩
  have hi0:i≠0:=by
    intro he
    rw [he,hBase] at hLab
    exact hNe (htPhase.symm.trans (congrArg phaseAngle hLab.symm))
  omega

lemma nextGap_upper_unique {Θ:Set ℝ}{A B C:ℝ}
    (hB:NextGap Θ A B)(hC:NextGap Θ A C):B=C:=by
  rcases lt_trichotomy B C with h|h|h
  · exact False.elim (hC.2.2.2.2 B hB.2.1 ⟨hB.2.2.1,h⟩)
  · exact h
  · exact False.elim (hB.2.2.2.2 C hC.2.1 ⟨hC.2.2.1,h⟩)

/-- Two actual fully ordered contact fans of the same rational
landing class agree in length and in every literal real label.
Only the common full actual landing-angle set and marked reference
are required, no assumed matching of contour order. -/
theorem actual_common_contact_fan_labels
    {d n qA qB:ℕ}{hd:2≤d}{a b x y:ℂ}
    {CA:ContactCoordinate d hd a x n}{CB:ContactCoordinate d hd b y n}
    (A:ContactFan CA qA)(B:ContactFan CB qB)
    (hClass:landingAngles d hd a x=landingAngles d hd b y)
    {θ₀:ℝ}
    (hA0:(A.R 0).angle=θ₀)(hB0:(B.R 0).angle=θ₀)
    (hAL:(A.R qA).angle=θ₀+1)(hBL:(B.R qB).angle=θ₀+1)
    (hAT:∀i<qA,(A.R i).angle∈Ico θ₀ (θ₀+1))
    (hBT:∀i<qB,(B.R i).angle∈Ico θ₀ (θ₀+1))
    (hNextA:∀i<qA,NextGap (landingAngles d hd a x) (A.R i).angle (A.R (i+1)).angle)
    (hNextB:∀i<qB,NextGap (landingAngles d hd b y) (B.R i).angle (B.R (i+1)).angle):
    qA=qB∧∀i≤qA,(A.R i).angle=(B.R i).angle:=by
  have hSame(i:ℕ)(ha:i≤qA)(hb:i≤qB):(A.R i).angle=(B.R i).angle:=by
    induction i with
    | zero=>exact hA0.trans hB0.symm
    | succ i ih=>
      have he:=ih (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
      have hG:=hNextB i (by omega)
      rw [←hClass,←he] at hG
      exact nextGap_upper_unique (hNextA i (by omega)) hG
  have hQ:qA=qB:=by
    rcases lt_trichotomy qA qB with h|h|h
    · have he:=hSame qA le_rfl h.le
      rw [hAL] at he
      have hlt: (B.R qA).angle<θ₀+1:=(hBT qA h).2
      linarith
    · exact h
    · have he:=hSame qB h.le le_rfl
      rw [hBL] at he
      have hlt:(A.R qB).angle<θ₀+1:=(hAT qB h).2
      linarith
  exact ⟨hQ,fun i hi=>hSame i hi (hQ ▸ hi)⟩

end GeneralMultibrot.ActualAKLSContactFanOrder
