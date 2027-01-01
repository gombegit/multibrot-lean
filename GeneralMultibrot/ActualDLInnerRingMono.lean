/-
Inner-obstacle monotonicity in the SAME actual ambient disk.
The degree-one physical inclusion of the nested rings yields
B.h≤A.h, hence the physical smaller obstacle has no larger width.
-/
module
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.CanonicalActualAnnularChart

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.BoundedCoverWidth (verticalStrip strip_degree_bound)
open GeneralMultibrot.ActualAnnularHeightCoordinate
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000

theorem actual_nested_inner_ring_height {U K T:Set ℂ}(hKT:K⊆T)(hKn:K.Nonempty)
    (A:RingCoordinates U K)(B:RingCoordinates U T):B.h≤A.h:=by
  obtain ⟨J,Jd,Jm,_,_,Jp,_⟩:=actual_nested_ring_inclusion_lift hKT hKn A B
  let g:ℂ→ℂ:=fun z=>-I*J (I*z)
  have gd:DifferentiableOn ℂ g (verticalStrip B.h):=
    (Jd.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have gm:MapsTo g (verticalStrip B.h) (verticalStrip A.h):=
    fun z hz=>rotate_to_vertical (Jm (rotate_to_horizontal hz))
  have gp:∀z∈verticalStrip B.h,g (z+I)=g z+((1:ℝ):ℂ)*I:=by
    intro z hz
    have hSub:I*z-1∈S B.h:=by
      have h := rotate_to_horizontal hz
      simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem h (-1:ℤ)
    have heq:=Jp (I*z-1) hSub
    have heq':J (I*z-1)=J (I*z)-1:=by
      rw [sub_add_cancel] at heq
      linear_combination -heq
    have hArg:I*(z+I)=I*z-1:=by linear_combination I_sq
    dsimp [g]
    rw [hArg,heq']
    push_cast
    ring
  simpa only [one_mul] using strip_degree_bound B.chart.af.h_pos (show 0<(1:ℝ) by norm_num) gd gm gp

theorem actual_nested_inner_ring_width {U K T:Set ℂ}(hKT:K⊆T)(hKn:K.Nonempty)
    (A:RingCoordinates U K)(B:RingCoordinates U T):A.h⁻¹≤B.h⁻¹:=
  (inv_le_inv₀ A.chart.af.h_pos B.chart.af.h_pos).2 (actual_nested_inner_ring_height hKT hKn A B)

end GeneralMultibrot.ActualDLRealAttachment
