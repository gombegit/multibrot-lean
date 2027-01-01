/-
Private general-degree Multibrot. Coherent selection of genuine
accessible ordinary side markers whose physical landings avoid every
designated finite set of actual cusp/tip points. The exact selected
physical landing is unchanged under every integer turn.
-/
module
public import GeneralMultibrot.CanonicalAccessiblePointAvoidance
public import GeneralMultibrot.CanonicalAccessibleSideSelection

@[expose] public section
open Set Filter Topology Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

/-- Genuine radial side selection off prescribed finite physical points,
including cut points, and coherent through all deck turns. -/
theorem actual_accessible_safe_selection {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (hY : IsBounded Y)
    (m : ι→ℕ) (r : ι→ℕ→ℝ) (hr : ∀ e i,i<m e→ r e i<r e (i+1))
    (hm : ∀ e,r e (m e)=r e 0+1)
    {Bad : ι→Set ℂ} (hBad : ∀ e,(Bad e).Finite) :
    ∃ Q : OrdinarySidePick (actualRadialSidePartition m r hr hm),∀ e s,∃ l∉Bad e,
      Tendsto (fun y : ℝ=>P e ((Q.pick e s:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  have hex : ∀ e (s : Fin (m e)),∃ x∈Ioo (-r e (s+1)) (-r e s),∃ l∉Bad e,
      Tendsto (fun y : ℝ=>P e ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
    intro e s
    have hlo := phase_mono (hr e) 0 s (Nat.zero_le _) s.isLt.le
    have hhi := phase_mono (hr e) (s+1) (m e) (Nat.succ_le_of_lt s.isLt) le_rfl
    rw [hm e] at hhi
    exact actual_accessible_avoid_physical_points (H.af e) hY (neg_lt_neg (hr e s s.isLt))
      (by linarith) (hBad e)
  choose x hx l hl hLand using hex
  let Q : OrdinarySidePick (actualRadialSidePartition m r hr hm) :=
    ⟨x,hx,fun e s t n p he=>by
      obtain ⟨he₁,he₂⟩ := actual_radial_overlap_unique (hr e) (hm e) s t n p he
      subst t;rw [he₂]⟩
  exact ⟨Q,fun e s=>⟨l e s,hl e s,hLand e s⟩⟩

namespace LiftedHPSide
variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h} {Q : MarkedSidePartition ι} {base : ι}
  (A : LiftedHPSide H Q base) (K : OrdinarySidePick Q)

theorem picked_radial_landing_safe {Bad : ι→Set ℂ}
    (hLanding : ∀ e s,∃ l∉Bad e,Tendsto (fun y : ℝ=>P e ((K.pick e s:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l)) :
    ∃ l∉Bad A.e,Tendsto (fun y : ℝ=>P (A.pickedPoint K).e (((A.pickedPoint K).mark:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨l,hlb,hl⟩ := hLanding A.e A.side
  refine ⟨l,hlb,hl.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (H.pos A.e)] with y hy
  change P A.e ((K.pick A.e A.side:ℂ)+y*I)
    =P A.e ((A.pickedCoordinate K:ℂ)+y*I)
  have he : (K.pick A.e A.side:ℂ)+y*I∈S (h A.e) := by simpa [S] using hy
  have hperiod := (H.af A.e).per he A.turn
  dsimp [pickedCoordinate]
  push_cast at hperiod ⊢
  rw [show (K.pick A.e A.side:ℂ)+A.turn+y*I=((K.pick A.e A.side:ℂ)+y*I)+A.turn by ring]
  exact hperiod.symm

end LiftedHPSide
end GeneralMultibrot.CanonicalIdeal
