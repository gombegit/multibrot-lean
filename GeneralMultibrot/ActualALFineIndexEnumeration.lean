/- The exact finite index cardinal of actual time-one fine holes
is 1+d(p−1), obtained from the genuine full root-of-unity fiber
and one selected critical predecessor, not a symbolic estimate. -/
module
public import GeneralMultibrot.ActualALOneStepPhysicalHoles
public import GeneralMultibrot.ActualSelectedDiskCapture
public import Mathlib.Data.Fintype.Option

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALFineIndexEnumeration
set_option maxHeartbeats 1300000

theorem actual_fine_index_enum {d p:ℕ}(hd:2≤d)(i₀:Fin p):
    Nonempty (Fin (1+d*(p-1)) ≃ FineIndex d (Fin p) i₀):=by
  let R:Set ℂ:={ζ|ζ^d=1}
  have he:R={z:ℂ|(criticalIter d 0)^[1] z=1}:=by ext z;simp[R,criticalIter]
  have hFin:R.Finite:=he.symm ▸ actual_iterate_fiber_finite hd 0 1 1
  haveI:Finite R:=hFin
  have hR:Nat.card R=d:=by
    change Nat.card {ζ:ℂ//ζ^d=1}=d
    have h:=criticalIter_fiber_natCard d (by omega) 0 1 one_ne_zero
    simpa[criticalIter] using h
  let e:{i:Fin p//i≠i₀}≃↥((univ:Set (Fin p))\{i₀}):=
    ⟨fun i=>⟨i.val,mem_univ _,fun he=>i.2 he⟩,fun i=>⟨i.val,fun he=>i.2.2 he⟩,
      fun _=>Subtype.ext rfl,fun _=>Subtype.ext rfl⟩
  have hI:Nat.card {i:Fin p//i≠i₀}=p-1:=by
    rw[Nat.card_congr e,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem (mem_univ _),Set.ncard_univ,Nat.card_fin]
  letI:Fintype {ζ:ℂ//ζ^d=1}:=hFin.fintype
  letI:Fintype (FineIndex d (Fin p) i₀):=by unfold FineIndex RegIndex;infer_instance
  change Nat.card {ζ:ℂ//ζ^d=1}=d at hR
  have hfc:Fintype.card (FineIndex d (Fin p) i₀)=1+d*(p-1):=by
    change Fintype.card (Option ({i:Fin p//i≠i₀} × {ζ:ℂ//ζ^d=1}))=1+d*(p-1)
    rw[Fintype.card_option,Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hI,hR]
    rw[Nat.mul_comm (p-1) d,Nat.add_comm]
  exact ⟨(Fintype.equivFinOfCardEq hfc).symm⟩

end GeneralMultibrot.ActualALFineIndexEnumeration
