/-
Native same-old-ring ordinary return, with actual complete
relative normalized unicritical inverse fibre d^s. All selected
small and global ring transports are retained in NativeReturnData.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLH4SameSourceReturnGerm
public import GeneralMultibrot.ActualDLReducedFiberExact
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLReducedFiberExact GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem actual_H4_native_relative_return_data {d p s:ℕ}(hd:2≤d){c a:ℂ}
    {Y K E B P:Set ℂ}(A:FilledEnd Y K)
    (hEc:IsCompact E)(hEp:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hBc:IsCompact B)(hBp:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hEK:E⊆K)(hBK:B⊆K)(hEP:E⊆P)(hBP:B⊆P)
    {x:ℂ}(hx:(criticalIter d c)^[p*s] x∈B)
    (hE:E=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'B) x)
    (H:ℂ≃ₜℂ)(hInv:MapsTo ((criticalIter d c)^[p]) P P)
    (hConj:∀z∈P,H ((criticalIter d c)^[p] z)=criticalIter d a (H z))
    (hImg:H ''E=((criticalIter d a)^[s])⁻¹'(H ''B))
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B)):
    Nonempty (NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D C):=by
  have hF:B.Infinite:=hBp.isPreconnected.infinite_of_nontrivial hBn
  have hFin₀:(criticalValueSet d c (p*s)).Finite:=(Set.finite_Icc 1 (p*s)).image _
  have hFin₁:(criticalValueSet d a s).Finite:=(Set.finite_Icc 1 s).image _
  have hFin':(H ⁻¹'criticalValueSet d a s).Finite:=by
    exact hFin₁.preimage H.injective.injOn
  obtain ⟨w,hw,hReg⟩:=hF.exists_notMem_finite (hFin₀.union hFin')
  have hwReg:w∉criticalValueSet d c (p*s):=fun h=>hReg (Or.inl h)
  have hwReg':H w∉criticalValueSet d a s:=fun h=>hReg (Or.inr h)
  have hDegree:{z:ℂ|z∈E∧(criticalIter d c)^[p*s] z=w}.ncard=d^s:=
    actual_reduced_full_inverse_fiber_eq hd hEP H.injective.injOn hInv hConj hImg (hBP hw) (mem_image_of_mem _ hw) hwReg'
  exact actual_H4_same_source_local_return_data hd A hEc hEp hEf hEn hBc hBp hBf hBn hEK hBK hx hE
    hw hwReg (Nat.pow_pos (by omega)) hDegree D C

end GeneralMultibrot.ActualDLRealAttachment
