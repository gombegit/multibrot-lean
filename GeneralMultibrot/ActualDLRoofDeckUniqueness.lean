/-
Private general-degree Multibrot H4′ terminal deck uniqueness.
In the actual canonical strip, a nonzero peripheral base deck
translation cannot preserve the selected distinct roof collar.
The actual Jv interval is bounded and its translates disjoint;
no abstract free-group stabilizer hypothesis is needed.
-/
module
public import GeneralMultibrot.CanonicalPeriodicFlowerClassLift

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualDLRoofDeckUniqueness
set_option maxHeartbeats 1600000
variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
  (H:Sys Y N P h)(A:Arc P h)
include H

/-- Same actual roof collar means a simultaneous genuine low
point in the two far transitions. A chosen base translate j
cannot preserve that roof collar unless j=0. -/
theorem actual_same_roof_collar_base_translate_zero {j:ℤ}{z:ℂ}
    (hz:z∈S (h A.e))(h₀:A.T z∈S (h A.f/2))
    (h₁:A.T (z+(j:ℂ))∈S (h A.f/2)):j=0:=by
  have hz₀:z.re∈Jv (h A.e) (h A.f) A.T:=⟨z,hz,h₀,rfl⟩
  have hz₁:z.re+(j:ℝ)∈Jv (h A.e) (h A.f) A.T:=
    ⟨z+(j:ℂ),CanonicalIdeal.add_mem hz j,h₁,by simp⟩
  exact H.trans_disj A.L A.N hz₀ hz₁

/-- Equivalent physical conjugation statement in the selected
roof strip: a base translation that preserves an actual low
roof point has zero deck displacement. -/
theorem actual_base_deck_preserving_roof_zero {j:ℤ}{w:ℂ}
    (hw:w∈S (h A.f/2))(hLow:A.T (A.T' w+(j:ℂ))∈S (h A.f/2)):j=0:=by
  have hwF:=half_sub (H.pos A.f) hw
  apply actual_same_roof_collar_base_translate_zero H A (A.L.m' hwF) ?_ hLow
  rw [A.L.r _ hwF]
  exact hw

/-- Two candidate real base-deck labels of the same selected
actual roof interval are equal. This is the pointwise marked
boundary version of the physical collar statement above. -/
theorem actual_same_roof_real_mark_unique {x:ℝ}{j k:ℤ}
    (hj:x+(j:ℝ)∈A.J)(hk:x+(k:ℝ)∈A.J):j=k:=by
  have he:x+(j:ℝ)+((k-j:ℤ):ℝ)=x+(k:ℝ):=by push_cast;ring
  have hk':x+(j:ℝ)+((k-j:ℤ):ℝ)∈A.J:=by rwa [he]
  have h0:k-j=0:=H.trans_disj A.L A.N hj hk'
  omega

/-- H4′ exact selected periodic-middle lower readout. The reference
true periodic class has lower-coordinate interval [l,r]; a candidate
class whose ordinary base mark differs by an integer translate and
whose physical roof collar is the SAME must have exactly the
reference lower readout. The coordinate κ can be the actual
normalized degree-d^s return mark; no claim that an arbitrary
conformal prime-end coordinate equals global angle multiplication. -/
theorem actual_periodic_middle_mark_exact {j:ℤ}{w:ℂ}
    (hw:w∈S (h A.f/2))(hLow:A.T (A.T' w+(j:ℂ))∈S (h A.f/2))
    {κ:ℝ→ℝ}{u v l r x:ℝ}
    (hu:u=v+(j:ℝ))(hRef:κ v∈Icc l r)(hx:x∈Icc l r)(hlen:r-l≤1):
    u=v∧κ u∈Icc l r∧|κ u-x|≤1:=by
  have h0:j=0:=actual_base_deck_preserving_roof_zero H A hw hLow
  rw [h0,Int.cast_zero,add_zero] at hu
  subst u
  exact ⟨rfl,hRef,abs_le.mpr ⟨by linarith [hRef.1,hx.2],by linarith [hRef.2,hx.1]⟩⟩

end GeneralMultibrot.ActualDLRoofDeckUniqueness
