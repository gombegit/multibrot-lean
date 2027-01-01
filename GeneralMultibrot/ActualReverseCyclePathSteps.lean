/- The marked strip paths follow the SAME prescribed reverse
transitions: exact disk-path identity and the injectivity of the
actual marked universal strip fix each coordinate, not just its
projection or its homotopy class. -/
module
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
public import GeneralMultibrot.ActualDeckFollowPinnedMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_reverse_cycle_path_steps {q:ℕ}(hq:2≤q)
    {p:ℂ→ℂ}{P:Fin q→ℂ→ℂ}{h:Fin q→ℝ}
    (L:∀i,ActualLiftedEnd p (P i) (h i))
    {I D:ℂ→ℂ}(hIm:MapsTo I (ball 0 1) (ball 0 1))(hDm:MapsTo D (ball 0 1) (ball 0 1))
    {u v:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)
    (hum:MapsTo u (Ioo 0 δ) (ball 0 1))
    (hDv:∀t∈Ioo 0 δ,v t=D (u t))
    (Φ:ℕ→ℂ→ℂ)
    (hΦm:∀i<q,MapsTo (Φ i) (S (h (reverseChildIndex hq i))) (S (h (reverseChildIndex hq (i+1)))))
    (hEqA:∀i<q,∀z∈S (h (reverseChildIndex hq i)),
      (L (reverseChildIndex hq (i+1))).T' (Φ i z)=
        (if i=0 then I∘D else I) ((L (reverseChildIndex hq i)).T' z))
    (γ:ℕ→ℝ→ℂ)
    (hγm:∀i≤q,MapsTo (γ i) (Ioo 0 δ) (S (h (reverseChildIndex hq i))))
    (hγ0:∀t∈Ioo 0 δ,(L (reverseChildIndex hq 0)).T' (γ 0 t)=u t)
    (hγI:∀i≤q,i≠0→∀t∈Ioo 0 δ,(L (reverseChildIndex hq i)).T' (γ i t)=(I^[i]) (v t)):
    ∀i<q,∀t∈Ioo 0 δ,γ (i+1) t=Φ i (γ i t):=by
  intro i hi t ht
  let A:=fun j:ℕ=>(L (reverseChildIndex hq j)).T'
  let path:=fun j:ℕ=>if j=0 then u t else (I^[j]) (v t)
  have hPath(j:ℕ)(hj:j≤q):A j (γ j t)=path j:=by
    by_cases h:j=0
    · subst j;simpa[A,path] using hγ0 _ ht
    · simpa[A,path,h] using hγI _ hj h _ ht
  have hStep:= (actual_first_deck_then_literal_inverse_path (X:=ball (0:ℂ) 1) hIm hDm (hum ht) (hDv _ ht)).2 i
  have H:A (i+1) (γ (i+1) t)=A (i+1) (Φ i (γ i t)):=by
    calc
      A (i+1) (γ (i+1) t)=path (i+1):=hPath _ hi
      _=(if i=0 then I∘D else I) (path i):=hStep
      _=(if i=0 then I∘D else I) (A i (γ i t)):=by rw[hPath _ hi.le]
      _=A (i+1) (Φ i (γ i t)):=(hEqA _ hi _ (hγm i hi.le ht)).symm
  have hL:γ (i+1) t∈S (h (reverseChildIndex hq (i+1))):=hγm _ hi ht
  have hR:Φ i (γ i t)∈S (h (reverseChildIndex hq (i+1))):=hΦm _ hi (hγm i hi.le ht)
  have hEq:=congrArg (L (reverseChildIndex hq (i+1))).T H
  change (L (reverseChildIndex hq (i+1))).T ((L (reverseChildIndex hq (i+1))).T' (γ (i+1) t))=
    (L (reverseChildIndex hq (i+1))).T ((L (reverseChildIndex hq (i+1))).T' (Φ i (γ i t))) at hEq
  rwa[(L (reverseChildIndex hq (i+1))).right _ hL,(L (reverseChildIndex hq (i+1))).right _ hR] at hEq

end GeneralMultibrot.ActualNormalizedFilledEnd
