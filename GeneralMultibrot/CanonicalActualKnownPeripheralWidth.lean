/-
Private general-degree Multibrot AL5.1.3. Same-flower,
flower-trivial but non-hop side classes also preserve their
chosen intrinsic width inequality under the actual degree-one
ordinary end transport. Exact integer deck offsets survive,
so these classes too enter the one fixed global finite list.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedWidthIdentity
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity
public import GeneralMultibrot.ActualFilledAccessMarkTransport

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualMarkedWidthIdentity
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.CanonicalActualKnownPeripheralWidth
set_option maxHeartbeats 1400000

theorem actual_known_source_peripheral_width {P Q J:ℂ→ℂ}{h k:ℝ}
    (hh:0<h)(hk:0<k)(T:EndTransport P Q J h k)
    {l u c d W:ℝ}{n:ℤ}(hlu:l<u)(hcd:c<d)(hsep:u<c+n∨d+n<l)
    {F G:ℂ→ℂ}
    (R:FullMarkedHPRectangle W (lowerMark h '' Ioo l u) (lowerMark h '' Ioo (c+n) (d+n)) F G):
    ∃V F' G',FullMarkedHPRectangle V (lowerMark k '' Ioo (T.k l) (T.k u))
      (lowerMark k '' Ioo (T.k c+n) (T.k d+n)) F' G'∧W≤V:=by
  obtain ⟨W₀,V,F₀,G₀,F',G',S,R',hWV⟩:=actual_peripheral_side_monotone hh hk T hlu
    (show c+(n:ℝ)<d+n by linarith) hsep
  have hW:W=W₀:=actual_same_marked_HP_width R S
  rw [←hW] at hWV
  rw [actual_marked_transport_image T (lowerMark k),actual_marked_transport_image T (lowerMark k),
    real_boundary_int_shift T c n,real_boundary_int_shift T d n] at R'
  exact ⟨V,F',G',R',hWV⟩

end GeneralMultibrot.CanonicalActualKnownPeripheralWidth
