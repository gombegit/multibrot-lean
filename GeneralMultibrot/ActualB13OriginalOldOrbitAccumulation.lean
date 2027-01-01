/- Accumulate the literal ORIGINAL paired old ray families
over a finite actual stage prefix. All earlier full ray
periods divide the later common actual period; hence the
whole original graph has one genuine finite periodic
phase envelope, and both original phase sets are equal.
This is used before selecting normalized model dictionaries. -/
module
public import GeneralMultibrot.ActualB13OriginalCompletePhaseMatch
@[expose] public section
noncomputable section
open Set Function Complex Filter Topology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualEventualPhaseForbidden
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

def accumulatedPhysicalMarks (X₀:Set ℂ)(X:ℕ→Set ℂ):ℕ→Set ℂ
  | 0 => X₀
  | n+1 => accumulatedPhysicalMarks X₀ X n∪X n

def originalPhaseSet {d:ℕ}(hd:2≤d)(c:ℂ)(X:Set ℂ):Set ℂ:=
  Prod.fst '' actualRayLandingPairs hd c X

theorem actual_original_phase_set_union {d:ℕ}(hd:2≤d)(c:ℂ)(X Y:Set ℂ):
    originalPhaseSet hd c (X∪Y)=originalPhaseSet hd c X∪originalPhaseSet hd c Y:=by
  ext u
  constructor
  · rintro ⟨⟨w,z⟩,⟨hw,hz,hL⟩,rfl⟩
    rcases hz with hx|hy
    · exact Or.inl ⟨(w,z),⟨hw,hx,hL⟩,rfl⟩
    · exact Or.inr ⟨(w,z),⟨hw,hy,hL⟩,rfl⟩
  · rintro (⟨⟨w,z⟩,⟨hw,hx,hL⟩,rfl⟩|⟨⟨w,z⟩,⟨hw,hy,hL⟩,rfl⟩)
    · exact ⟨(w,z),⟨hw,Or.inl hx,hL⟩,rfl⟩
    · exact ⟨(w,z),⟨hw,Or.inr hy,hL⟩,rfl⟩

theorem actual_periodic_original_phase_envelope_mono {d q Q:ℕ}(h:q∣Q):
    eventualPhaseSet d 0 q⊆eventualPhaseSet d 0 Q:=by
  obtain ⟨k,rfl⟩:=h
  rintro u ⟨hu,huP⟩
  have hp:u^(d^q)=u:=by simpa only[pow_zero,pow_one] using huP
  have H(k:ℕ):u^(d^(q*k))=u:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw[Nat.mul_succ q k,pow_add,pow_mul,ih,hp]
  exact ⟨hu,by simpa only[pow_zero,pow_one] using H k⟩

theorem actual_original_accumulated_phase_family {d:ℕ}(hd:2≤d){a b:ℂ}
    {X₀ Y₀:Set ℂ}(X Y:ℕ→Set ℂ)
    (hBase:originalPhaseSet hd a X₀=originalPhaseSet hd b Y₀)
    (hStep:∀j,originalPhaseSet hd a (X j)=originalPhaseSet hd b (Y j)):
    ∀n,originalPhaseSet hd a (accumulatedPhysicalMarks X₀ X n)=
      originalPhaseSet hd b (accumulatedPhysicalMarks Y₀ Y n):=by
  intro n
  induction n with
  | zero=>exact hBase
  | succ n ih=>rw[accumulatedPhysicalMarks,accumulatedPhysicalMarks,actual_original_phase_set_union,
      actual_original_phase_set_union,ih,hStep]

theorem actual_original_accumulated_phase_envelope {d:ℕ}(hd:2≤d){c:ℂ}
    {X₀:Set ℂ}(X:ℕ→Set ℂ){q₀ Q n:ℕ}(q:ℕ→ℕ)
    (hBase:originalPhaseSet hd c X₀⊆eventualPhaseSet d 0 q₀)(hQ₀:q₀∣Q)
    (hStep:∀j<n,originalPhaseSet hd c (X j)⊆eventualPhaseSet d 0 (q j))
    (hDiv:∀j<n,q j∣Q):
    originalPhaseSet hd c (accumulatedPhysicalMarks X₀ X n)⊆eventualPhaseSet d 0 Q:=by
  induction n with
  | zero=>exact hBase.trans (actual_periodic_original_phase_envelope_mono hQ₀)
  | succ n ih=>
    rw[accumulatedPhysicalMarks,actual_original_phase_set_union]
    exact union_subset (ih (fun j hj=>hStep j (hj.trans (Nat.lt_succ_self n)))
      (fun j hj=>hDiv j (hj.trans (Nat.lt_succ_self n))))
      ((hStep n (Nat.lt_succ_self n)).trans (actual_periodic_original_phase_envelope_mono (hDiv n (Nat.lt_succ_self n))))

end GeneralMultibrot.ActualNormalizedFilledEnd
