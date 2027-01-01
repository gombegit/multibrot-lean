/- The real earlier failed-prefix loss can be bounded by the
actual relative return degree TIMES the previous global
peripheral width. The smaller old marked bush lives inside
the genuine selected source outer cap; the exact degree-height
law, not a unit comparison, yields the required bound. -/
module
public import GeneralMultibrot.ActualFilledReturnExactHeight
public import GeneralMultibrot.ActualDLInnerRingMono
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLSourcePrefixReservoir
set_option maxHeartbeats 1400000

theorem actual_source_prefix_reservoir {d t e:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K L B₀:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hLc:IsPreconnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hCV:Disjoint Y' (criticalValueSet d c t))
    (hB₀:B₀⊆K)(hB₀n:B₀.Nonempty)(C:RingCoordinates A.D (A.H ''B₀))
    {M:ℝ}(hM:B.h⁻¹≤M):
    C.h⁻¹≤(e:ℝ)*M:=by
  obtain ⟨D,hD⟩:=actual_filled_cap_ring_coordinates A hKc hKf hKn
  have hSub:A.H ''B₀⊆A.C:=(image_mono hB₀).trans A.HC.le
  have hMono:C.h⁻¹≤D.h⁻¹:=actual_nested_inner_ring_width hSub (hB₀n.image _) C D
  rw[hD] at hMono
  have hEq:=actual_filled_return_exact_height hd c A B hKc hKf hKn hLc hLf hLn R hCV
  have he:(e:ℝ)≠0:=fun hz=>by rw[hz,zero_mul] at hEq;exact B.U.af.h_pos.ne' hEq.symm
  have hInv:A.h⁻¹=(e:ℝ)*B.h⁻¹:=by rw[←hEq];field_simp[he,A.U.af.h_pos.ne']
  rw[hInv] at hMono
  exact hMono.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg e))

end GeneralMultibrot.ActualDLSourcePrefixReservoir
