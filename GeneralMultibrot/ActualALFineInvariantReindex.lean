/- The literal one-step physical realization is independent of
the names assigned to its complete fine-component labels. This
changes only genuine fine strip coordinates by a verified index
bijection: the coarse invariant class and every physical path
and contact gap remain the same, including finite nontrivial
pieces. Source recovery pending kernel check. -/
module
public import GeneralMultibrot.ActualALLagH1ModelRegistry
public import GeneralMultibrot.ActualALInnerSewnInvariant

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalInvariantTransport
noncomputable section
open GeneralMultibrot.CanonicalFullContinuum (actualContactGaps)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1700000

theorem actual_AL_fine_side_trivial_reindex {κ κ':Type*}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (e:κ'≃κ){b:ℕ}(l u:κ→Fin b→ℝ)(γ:C(I,ℂ)):
    actualSideTrivialRep (P:=Q) (h:=k) l u γ↔
      actualSideTrivialRep (P:=fun i=>Q (e i)) (h:=fun i=>k (e i)) (fun i=>l (e i)) (fun i=>u (e i)) γ:=by
  constructor
  · rintro ⟨i,rest⟩
    obtain ⟨i',rfl⟩ := e.surjective i
    exact ⟨i',rest⟩
  · rintro ⟨i,rest⟩
    exact ⟨e i,rest⟩

theorem actual_AL_fine_hop_reindex {κ κ':Type*}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (e:κ'≃κ){b:ℕ}(l u:κ→Fin b→ℝ)(γ:C(I,ℂ)):
    actualTrivialOrHopRep (P:=Q) (h:=k) l u γ↔
      actualTrivialOrHopRep (P:=fun i=>Q (e i)) (h:=fun i=>k (e i)) (fun i=>l (e i)) (fun i=>u (e i)) γ:=by
  constructor
  · rintro ⟨i,rest⟩
    obtain ⟨i',rfl⟩ := e.surjective i
    exact ⟨i',rest⟩
  · rintro ⟨i,rest⟩
    exact ⟨e i,rest⟩

theorem actual_AL_fine_physical_invariant_reindex {ι κ κ':Type*}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (e:κ'≃κ){b b':ℕ}(l u:ι→Fin b→ℝ)(l' u':κ→Fin b'→ℝ)
    {U:Set ℂ}{F:ℂ→ℂ}(hF:ContinuousOn F U)(C Z Cusp:Set ℂ)
    (x:IntrinsicClass P h b)(X:Set (IntrinsicClass P h b)):
    PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Z Cusp x X↔
      PhysicalALRealizes (P:=P) (h:=h) (Q:=fun i=>Q (e i)) (k:=fun i=>k (e i))
        l u (fun i=>l' (e i)) (fun i=>u' (e i)) hF C Z Cusp x X:=by
  have hFin(γ:C(I,ℂ)):
      {st:I×I|st∈actualContactGaps (γ⁻¹'Z)∧¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap γ st)}=
        {st:I×I|st∈actualContactGaps (γ⁻¹'Z)∧
          ¬actualSideTrivialRep (P:=fun i=>Q (e i)) (h:=fun i=>k (e i)) (fun i=>l' (e i)) (fun i=>u' (e i)) (literalGap γ st)}:=by
    ext st
    simp only [mem_setOf_eq,actual_AL_fine_side_trivial_reindex e l' u']
  constructor
  · rintro ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFinit,hEach⟩
    refine ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFin γ ▸ hFinit,?_⟩
    intro st hst
    exact (hEach st hst).imp ((actual_AL_fine_hop_reindex e l' u' _).mp) id
  · rintro ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFinit,hEach⟩
    refine ⟨γ,hγ,h0,h1,hOut,hNo,hRep,(hFin γ).symm ▸ hFinit,?_⟩
    intro st hst
    exact (hEach st hst).imp ((actual_AL_fine_hop_reindex e l' u' _).mpr) id

end GeneralMultibrot.ActualALMeasuredSelection
