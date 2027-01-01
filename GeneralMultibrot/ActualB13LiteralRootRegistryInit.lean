/-  The initial reference at every actual high start is a
single registered root-anchor ray with a changed high height.
The true root divider is outside all positive marks, so every
initial path is full, even at its endpoint. One finite F compares
all of them by exact high-strip base change. -/
module
public import GeneralMultibrot.ActualB13LiteralEauxRegistryAtAllHorizons
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

def actualLiteralRootInit {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}
    (T:Tower hd c bound B)(δ A:ℝ)(k:ℕ):ℝ→ℂ:=
  highPhysicalArm hd c (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) ((d:ℝ)^k*δ) 0 ((d:ℝ)^(k%T.p 0)*A)

theorem actual_literal_root_init_full
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(hc:c∈RepellingInfinite d)
    {δ A:ℝ}(hδ:0<δ)(hA:A∈landingAngles d hd c (T.cell 1).y)(k:ℕ):
    FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) (actualLiteralRootInit T δ A k):=by
  have hH:0<(d:ℝ)^k*δ:=mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) hδ
  obtain ⟨hP,_⟩:=actual_next_state_anchor hd (T.qBound 0).1
    (T.yPeriod 0) (T.L 0) (T.L 1) (T.cell 0) (T.cell 1)
  let i:=k%T.p 0
  have hPer:(criticalIter d c)^[T.p 0] ((criticalIter d c)^[0] (T.cell 1).y)=
      (criticalIter d c)^[0] (T.cell 1).y:=hP.periodic.2
  have hAway:(criticalIter d c)^[i] (T.cell 1).y∉positivePostcritical d c:=
    actual_preperiodic_forward_avoids_postcritical hc (T.p_pos 0) hPer i
  have h:=actual_high_physical_arm_path hd hc.1 (A₀:=0) hH
    (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i) hd hc.1 hA)
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  intro t ht
  by_cases he:t=1
  · rw[he,show actualLiteralRootInit T δ A k 1=(criticalIter d c)^[i] (T.cell 1).y from h.2.2.2]
    exact hAway
  · exact h.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 he⟩

theorem actual_literal_root_init_one_registered_F
    {d M:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {δ A:ℝ}(hδ:0<δ)(hA:A∈landingAngles d hd a (Ta.cell 1).y)(hB:A∈landingAngles d hd b (Tb.cell 1).y)
    (F:ℂ≃ₜℂ)(hMark:∀k<M,F (actualSideMark d a k)=actualSideMark d b k)
    (hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hp:Ta.p 0=Tb.p 0)
    (hRoot:∀i<Ta.p 0,Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[i] (Ta.cell 1).y) δ 0 ((d:ℝ)^i*A))
      (highPhysicalArm hd b ((criticalIter d b)^[i] (Tb.cell 1).y) δ 0 ((d:ℝ)^i*A))):
    ∀k:ℕ,Lnd (finitePostcritical d b M)ᶜ
      (F∘actualLiteralRootInit Ta δ A k) (actualLiteralRootInit Tb δ A k):=by
  intro k
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hH:δ≤(d:ℝ)^k*δ:=by simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) hδ.le
  let i:=k%Ta.p 0
  have hi:i<Ta.p 0:=Nat.mod_lt _ (Ta.p_pos 0)
  have h:=actual_paired_high_arm_base_change hd ha.1 hb.1 (A₀':=0) hδ le_rfl hH
    (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i) hd ha.1 hA) (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i) hd hb.1 hB) F
    (ActualB14PieceQc.actual_F_maps_finite_prefix_compl (N:=M) F hMark) hExt (hRoot i hi)
  simpa only[actualLiteralRootInit,phaseDivider,←hp,i] using h

end GeneralMultibrot.ActualNormalizedFilledEnd
