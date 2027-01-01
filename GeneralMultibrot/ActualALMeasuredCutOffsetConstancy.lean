/- The first actual outer contact and last preceding primary contact
are determined by the literal ordered word of closed physical labels.
Their indices are fixed on one whole-word block; no inference from
mere endpoint containment. -/
module
public import GeneralMultibrot.ActualALMeasuredTrimOffsets
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALWindowCutChoice
namespace GeneralMultibrot.ActualALMeasuredCutOffsetConstancy
set_option maxHeartbeats 900000
theorem actual_measured_cut_offset_constancy
    {Λ:Type}[MeasurableSpace Λ]{n:ℕ}
    (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
    (D:FullContacts A Prim (Λ:=Λ))
    (a b:Λ→ℕ)(hFirst:∀ℓ,firstPred A Prim D (b ℓ) ℓ)
    (hLast:∀ℓ,lastPred A Prim D b (a ℓ) ℓ)
    {m:ℕ}(e:Fin m→Option (Fin n))(x y:Λ)
    (hNx:D.N x=m)(hNy:D.N y=m)
    (hEx:∀j:Fin m,D.g x (D.t j.val x)∈A.isle (e j))
    (hEy:∀j:Fin m,D.g y (D.t j.val y)∈A.isle (e j)):
    a x=a y∧b x=b y:=by
  have hOut(ℓ:Λ)(hN:D.N ℓ=m)(hE:∀j:Fin m,D.g ℓ (D.t j.val ℓ)∈A.isle (e j))
      (k:ℕ)(hk:k<m):outTest A Prim D k ℓ↔e ⟨k,hk⟩=none:=by
    constructor
    · intro h
      exact A.disj _ _ _ (hE ⟨k,hk⟩) h
    · intro h
      unfold outTest
      rw [←h]
      exact hE ⟨k,hk⟩
  have hPrim(ℓ:Λ)(hN:D.N ℓ=m)(hE:∀j:Fin m,D.g ℓ (D.t j.val ℓ)∈A.isle (e j))
      (k:ℕ)(hk:k<m):primTest A Prim D k ℓ↔∃i∈Prim,e ⟨k,hk⟩=some i:=by
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,A.disj _ _ _ (hE ⟨k,hk⟩) h⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,he ▸ hE ⟨k,hk⟩⟩
  have hbM:b x<m:=hNx ▸ (hFirst x).1
  have hBy:firstPred A Prim D (b x) y:=by
    refine ⟨hNy.symm ▸ hbM,(hOut y hNy hEy _ hbM).2 ((hOut x hNx hEx _ hbM).1 (hFirst x).2.1),?_⟩
    intro j hj hBad
    have hjM:j<m:=hj.trans hbM
    exact (hFirst x).2.2 j hj ((hOut x hNx hEx _ hjM).2 ((hOut y hNy hEy _ hjM).1 hBad))
  have hB:b x=b y:=actual_first_unique A Prim D y hBy (hFirst y)
  have haM:a x<m:=(hLast x).1.trans hbM
  have hAy:lastPred A Prim D b (a x) y:=by
    refine ⟨hB ▸ (hLast x).1,(hPrim y hNy hEy _ haM).2 ((hPrim x hNx hEx _ haM).1 (hLast x).2.1),?_⟩
    intro j hja hjb hBad
    have hjBx:j<b x:=hB.symm ▸ hjb
    have hjM:j<m:=hjBx.trans hbM
    exact (hLast x).2.2 j hja hjBx ((hPrim x hNx hEx _ hjM).2 ((hPrim y hNy hEy _ hjM).1 hBad))
  exact ⟨actual_last_unique A Prim D b y hAy (hLast y),hB⟩
end GeneralMultibrot.ActualALMeasuredCutOffsetConstancy
