/-
Private GeneralMultibrot research development.
The actual center labels on the physical disk and the near-root log
chart differ only by a single cyclic index shift.
-/
module
public import GeneralMultibrot.UnboundedActualCycNearRatio
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCenterLabelShift
open UnboundedActualCycLabels UnboundedCenterOmission
set_option maxHeartbeats 1400000

theorem actual_anchored_center_labels_shift {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {O : ℂ→ℂ}
    (hO : AnalyticOnNhd ℂ O (ball 0 1))
    (hOm : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ζ) (O ζ) n)
    {r : ℂ} (hr : r∈ball (0:ℂ) 1) (hrA : ‖cycleMultiplier d (A.ψ r) (O r) n‖<1) :
    ∃ a : ℤ,∀ i : ℤ,orbitPoint d A.center 0 (idx n i)=mark d n A.ψ O (i+a) 0 := by
  let L := fun ζ=>‖cycleMultiplier d (A.ψ ζ) (O ζ) n‖
  have hL : ContinuousOn L (ball 0 1) := (continuous_cycleMultiplier_joint d n).continuousOn.comp
    (A.ψ_analytic.continuousOn.prodMk hO.continuousOn) (mapsTo_univ _ _) |>.norm
  have hLne : ∀ ζ∈ball (0:ℂ) 1,L ζ≠1 := fun ζ hζ=>
    no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (A.ψ_maps hζ)) (hOm ζ hζ).periodic
  have hLA : ∀ ζ∈ball (0:ℂ) 1,L ζ<1 := by
    intro ζ hζ
    by_contra! hζN
    have hpre := (isPreconnected_ball.image L hL).ordConnected
    obtain ⟨w,hw,hwL⟩ := hpre.out (mem_image_of_mem L hr) (mem_image_of_mem L hζ) ⟨hrA.le,hζN⟩
    exact hLne w hw hwL
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hOw := hOm 0 h0
  have hMO := hLA 0 h0
  rw [A.ψ_zero] at hOw
  change ‖cycleMultiplier d (A.ψ 0) (O 0) n‖<1 at hMO
  rw [A.ψ_zero] at hMO
  have hM0 : ‖cycleMultiplier d A.center 0 n‖<1 := by rw [A.center_exact.multiplier_zero hd,norm_zero];norm_num
  obtain ⟨j,hj⟩ := attracting_cycles_same_orbit hd hOw.periodic A.center_exact.periodic hMO hM0
  refine ⟨j,fun i=>?_⟩
  have hO' : ExactPeriodicPoint d (A.ψ 0) (O 0) n := hOm 0 h0
  have he := mark_add_nat hO' (0:ℤ) j
  have hn := A.center_exact.1
  have hmark0 : mark d n A.ψ O (j:ℤ) 0=0 := by
    rw [show (j:ℤ)=(0:ℤ)+(j:ℤ) by simp,he]
    unfold mark idx
    simp only [Int.zero_emod,Int.toNat_zero,orbitPoint_zero,A.ψ_zero]
    exact hj
  have hmod : mark d n A.ψ O (i+j) 0=mark d n A.ψ O ((j:ℤ)+(idx n i:ℕ)) 0 := by
    unfold mark
    congr 1
    rw [add_comm i (j:ℤ)]
    have hi : Int.ModEq (n:ℤ) i (idx n i:ℤ) := by
      change i%n=((idx n i:ℕ):ℤ)%n
      rw [idx_cast hn,Int.emod_emod]
    have hh := hi.add_left (j:ℤ)
    change ((j:ℤ)+i)%n=((j:ℤ)+(idx n i:ℕ))%n at hh
    exact congrArg Int.toNat hh
  rw [hmod,mark_add_nat hO' (j:ℤ) (idx n i),hmark0,A.ψ_zero]

end GeneralMultibrot.UnboundedActualCenterLabelShift
