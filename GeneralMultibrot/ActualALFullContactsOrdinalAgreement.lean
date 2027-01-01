/- Direct readout from actual FullContacts: on any fixed rational
window stratum, a continuous physical ordinal atlas with exact
boundary census gives literally the original N and t. -/
module
public import GeneralMultibrot.ActualALSortedOrdinalIdentity
public import GeneralMultibrot.ActualALWindowCutChoice
@[expose] public section
noncomputable section
open Set Function Complex
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALWindowCutChoice
open GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALSortedOrdinalIdentity
namespace GeneralMultibrot.ActualALFullContactsOrdinalAgreement
set_option maxHeartbeats 700000
theorem actual_full_contacts_ordinal_agreement
    {Λ:Type}[MeasurableSpace Λ]{n:ℕ}
    (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
    (D:FullContacts A Prim (Λ:=Λ)){m:ℕ}(H:Fin m→ℝ)
    (ℓ:Λ)(hOrd:StrictMono H)
    (hExact:∀y:ℝ,(y∈Icc (D.l ℓ) (D.r ℓ)∧D.g ℓ y∈boundarySet A)↔∃i:Fin m,H i=y):
    D.N ℓ=m∧∀i:Fin m,D.t i.val ℓ=H i:=by
  let g:Fin (D.N ℓ)→ℝ:=fun i=>D.t i.val ℓ
  have hg:StrictMono g:=fun i j hij=>D.sorted ℓ _ _ hij j.isLt
  have hR:range H=range g:=by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨t,ht⟩:=(hExact (H i)).2 ⟨i,rfl⟩
      obtain ⟨j,hj,he⟩:=D.all ℓ _ t ht
      exact ⟨⟨j,hj⟩,he⟩
    · rintro ⟨j,rfl⟩
      exact (hExact (g j)).1 (D.exact ℓ j.val j.isLt)
  obtain ⟨he,hEq⟩:=actual_sorted_ordinal_identity H g hOrd hg hR
  exact ⟨he.symm,fun i=>(hEq i).symm⟩
end GeneralMultibrot.ActualALFullContactsOrdinalAgreement
