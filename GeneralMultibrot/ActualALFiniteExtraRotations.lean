/-
Private general-degree Multibrot AL6.3. Enumerate exactly the
d−1 genuine nonidentity root rotations, via the actual degree-d
polynomial point fiber, not a declared branching number. This
is the physical finite fan index needed by canonical assembly.
-/
module
public import GeneralMultibrot.ActualALInverseBushExhaustion
public import GeneralMultibrot.ActualSelectedDiskCapture

@[expose] public section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALInverseBushExhaustion
open GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALFiniteExtraRotations
set_option maxHeartbeats 950000

theorem actual_extra_rotation_card {d:ℕ}(hd:2≤d):
    (extraRotations d).Finite∧(extraRotations d).ncard=d-1:=by
  let R:Set ℂ:={ζ|ζ^d=1}
  have hEq:R={z:ℂ|(criticalIter d 0)^[1] z=1}:=by ext z;simp [R,criticalIter]
  have hFin:R.Finite:=hEq.symm ▸ actual_iterate_fiber_finite hd 0 1 1
  have hCard:R.ncard=d:=by
    change Nat.card {ζ:ℂ//ζ^d=1}=d
    have h:=criticalIter_fiber_natCard d (by omega) 0 1 one_ne_zero
    simpa [criticalIter] using h
  have h1:(1:ℂ)∈R:=one_pow _
  have hExt:extraRotations d=R\{1}:=by ext z;rfl
  rw [hExt]
  exact ⟨hFin.sdiff,by rw [Set.ncard_sdiff_singleton_of_mem h1,hCard]⟩

theorem actual_extra_rotations_enum {d:ℕ}(hd:2≤d):
    Nonempty (Fin (d-1) ≃ ↥(extraRotations d)):=by
  obtain ⟨hFin,hCard⟩:=actual_extra_rotation_card hd
  letI:Fintype ↥(extraRotations d):=hFin.fintype
  have he:Fintype.card ↥(extraRotations d)=d-1:=by
    rw [←Nat.card_eq_fintype_card]
    exact hCard
  exact ⟨(Fintype.equivFinOfCardEq he).symm⟩

end GeneralMultibrot.ActualALFiniteExtraRotations
