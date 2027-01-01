/- Finite angular order calculation for all actual raw channel ranks.
   The topological no-crossing input is deliberately explicit. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

/-- On a strict one-turn interval, an actual circle phase has at
most one chosen real representative. -/
theorem actual_rank_real_phase_unique {A B u v:ℝ}(hBA:B < A+1)
    (hu:u∈Icc A B)(hv:v∈Icc A B)(h:phaseAngle u=phaseAngle v):u=v:=by
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 h
  have hL:(-1:ℝ) < j:=by linarith[hu.1,hu.2,hv.1,hv.2]
  have hR:(j:ℝ) < 1:=by linarith[hu.1,hu.2,hv.1,hv.2]
  have hL':(-1:ℤ) < j:=by exact_mod_cast hL
  have hR':j < 1:=by exact_mod_cast hR
  have h0:j=0:=by omega
  simpa[h0] using hj

/-- Distinct integer labels of the lifted raw sector give strict
separation even when there are d>2 bands. -/
theorem actual_ordered_raw_band_separation {m:ℕ}{D A B:ℝ}(hD:0 < D)
    (hAB:A < B)(hB1:B < A+1){U V:Fin m→ℝ}{k:Fin m→ℤ}
    (hs:StrictMono U)
    (hU:∀i,D*U i=A+k i)(hV:∀i,D*V i=B+k i):
    ∀i j:Fin m,i < j→U i < V i∧V i < U j:=by
  intro i j hij
  have hK:(k i:ℝ) < k j:=by
    have h:=mul_lt_mul_of_pos_left (hs hij) hD
    rw[hU,hU] at h
    linarith
  have hKi:k i < k j:=by exact_mod_cast hK
  have hKn:(k i:ℝ)+1≤k j:=by exact_mod_cast (show k i+1≤k j by omega)
  constructor
  · apply lt_of_mul_lt_mul_left _ hD.le
    rw[hU,hV]
    linarith
  · apply lt_of_mul_lt_mul_left _ hD.le
    rw[hV,hU]
    linarith

/-- If two boundary positions of the same rank vertex separate two
actual raw bands, the raw component would cross a removed ray.
This lemma isolates *only* the angular/order part of that argument.
The geometric cut input is the two ordered no-crossing clauses;
neither cyclic matching nor any two-sector shortcut is assumed. -/
theorem actual_rank_cyclic_order {m:ℕ}(hm:0 < m){A B:ℝ}(hB1:B < A+1)
    {U V:Fin m→ℝ}{X:Type*}{v w:Fin m→X}
    (hBounds:∀i,A≤U i∧U i < V i∧V i≤B)
    (hSorted:StrictMono U)
    (hSep:∀i j,i < j→V i < U j)
    (hRange:range w⊆range v)
    (hNo:∀i j:Fin m,v i=w j→
      ∀x y:ℝ, x∈(range (fun k:Fin m=>(U k+V k)/2))→
        (y∈(range (fun k:Fin m=>(U k+V k)/2)) ∨
         y∈(range (fun k:Fin m=>(U k+V k)/2+1)))→
      ¬((U i < x∧x < V j∧V j < y∧y < U i+1)∨
        (V j < x∧x < U i∧U i < y∧y < V j+1))):
    ∀j:Fin m,w j=v ⟨(j.val+1)%m,Nat.mod_lt _ hm⟩:=by
  let θ:=fun k:Fin m=>(U k+V k)/2
  have hθ:∀k,U k < θ k∧θ k < V k:=fun k=>by constructor  <;> dsimp[θ]  <;> linarith[(hBounds k).2.1]
  intro j
  obtain ⟨i,hi⟩:=hRange (mem_range_self j)
  have hi':v i=w j:=hi
  have hCyc:(j.val+1)%m=i.val:=by
    by_cases hij:i≤j
    · have hx:U i < θ i∧θ i < V j:=⟨(hθ i).1,(hθ i).2.trans_le (by
        rcases eq_or_lt_of_le hij with rfl|h
        · exact le_rfl
        · exact ((hSep i j h).trans (hBounds j).2.1).le)⟩
      have hjLast:j.val=m-1:=by
        by_contra hne
        have hjn:j.val+1 < m:=by have:=j.isLt;omega
        let k:Fin m:=⟨j.val+1,hjn⟩
        have hjk:j < k:=by change j.val < j.val+1;omega
        have hy:V j < θ k∧θ k < U i+1:=⟨(hSep j k hjk).trans (hθ k).1,
          by linarith[(hθ k).2,(hBounds k).2.2,(hBounds i).1]⟩
        exact hNo i j hi' _ _ (mem_range_self i) (Or.inl (mem_range_self k))
          (Or.inl ⟨hx.1,hx.2,hy.1,hy.2⟩)
      have hiZero:i.val=0:=by
        by_contra hne
        let k:Fin m:=⟨i.val-1,by have:=i.isLt;omega⟩
        have hki:k  <  i :=by change i.val-1 < i.val;omega
        have hy:V j < θ k+1∧θ k+1 < U i+1:=⟨
          by linarith[(hBounds j).2.2,(hBounds k).1,(hθ k).1],
          by linarith[(hθ k).2,hSep k i hki]⟩
        exact hNo i j hi' _ _ (mem_range_self i) (Or.inr (mem_range_self k))
          (Or.inl ⟨hx.1,hx.2,hy.1,hy.2⟩)
      rw[show j.val+1=m by omega,Nat.mod_self,hiZero]
    · have hji:j < i:=lt_of_not_ge hij
      have hji':j.val < i.val:=hji
      have he:j.val+1=i.val:=by
        by_contra hne
        let k:Fin m:=⟨j.val+1,by have:=i.isLt;omega⟩
        have hjk:j < k:=by change j.val < j.val+1;omega
        have hki:k  <  i :=by change j.val+1 < i.val;omega
        have hx:V j < θ k∧θ k < U i:=⟨(hSep j k hjk).trans (hθ k).1,
          (hθ k).2.trans (hSep k i hki)⟩
        have hy:U i < θ i∧θ i < V j+1:=⟨(hθ i).1,
          by linarith[(hθ i).2,(hBounds i).2.2,(hBounds j).1,(hBounds j).2.1]⟩
        exact hNo i j hi' _ _ (mem_range_self k) (Or.inl (mem_range_self i))
          (Or.inr ⟨hx.1,hx.2,hy.1,hy.2⟩)
      rw[he,Nat.mod_eq_of_lt i.isLt]
  exact hi'.symm.trans (congrArg v (Fin.ext hCyc.symm))

end GeneralMultibrot.ActualNormalizedFilledEnd
