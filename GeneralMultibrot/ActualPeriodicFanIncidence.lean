/-
Private GeneralMultibrot research development.
Exact physical degree-d inverse fan contacts from the actual polynomial
and a marked petal system (AL §4.2). All noncritical phases are distinct
inverse sheets; every extra fan attaches at its own genuine preimage
of the common cusp in the critical petal.
-/
module
public import GeneralMultibrot.ActualOldStarCells
@[expose] public section
noncomputable section
open Set Function Complex
namespace GeneralMultibrot.ActualPeriodicFanIncidence

def rotate (ζ : ℂ) (Q : Set ℂ) : Set ℂ := (fun z : ℂ=>ζ*z) '' Q

def bush {q : ℕ} (Q : Fin q→Set ℂ) : Set ℂ := ⋃ i,Q i

def extraFan {q : ℕ} (Q : Fin q→Set ℂ) (i₀ : Fin q) (ζ : ℂ) : Set ℂ :=
  ⋃ i∈({i₀}ᶜ : Set (Fin q)),rotate ζ (Q i)

theorem rotation_maps {d : ℕ} {c ζ z : ℂ} (hζ : ζ^d=1) :
    criticalIter d c (ζ*z)=criticalIter d c z := by simp [criticalIter,mul_pow,hζ]

theorem rotated_petal_contact {d q : ℕ} {c a b ζ η : ℂ} {Q P : Fin q→Set ℂ}
    (hζ : ζ^d=1) (hη : η^d=1)
    (hP : ∀ i j : Fin q,i≠j→P i∩P j={b})
    (hmap : ∀ i : Fin q,MapsTo (criticalIter d c) (Q i) (P i))
    (ha : ∀ i : Fin q,a∈Q i) (hab : criticalIter d c a=b)
    {i j : Fin q} (hij : i≠j)
    (hi : InjOn (criticalIter d c) (Q i))
    (hj : InjOn (criticalIter d c) (Q j)) :
    rotate ζ (Q i)∩rotate η (Q j) ⊆ {ζ*a}∩{η*a} := by
  rintro x ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
  have hf : criticalIter d c u=criticalIter d c v := by
    change η*v=ζ*u at he
    rw [←rotation_maps (c:=c) (z:=u) hζ,←rotation_maps (c:=c) (z:=v) hη,he]
  have h : criticalIter d c u∈P i∩P j := ⟨hmap i hu,hf.symm ▸ hmap j hv⟩
  rw [hP _ _ hij,mem_singleton_iff] at h
  have hu' := hi hu (ha i) (h.trans hab.symm)
  have hv' := hj hv (ha j) (hf.symm.trans (h.trans hab.symm))
  exact ⟨by rw [mem_singleton_iff,hu'],by rw [mem_singleton_iff,←he,hv']⟩

theorem same_petal_rotations_disjoint {d : ℕ} {c ζ η : ℂ} {Q : Set ℂ}
    (hζ : ζ^d=1) (hη : η^d=1) (hne : ζ≠η)
    (hQ : InjOn (criticalIter d c) Q) (h0 : (0:ℂ)∉Q) :
    Disjoint (rotate ζ Q) (rotate η Q) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have hf : criticalIter d c u=criticalIter d c v := by
    change η*v=ζ*u at he
    rw [←rotation_maps (c:=c) (z:=u) hζ,←rotation_maps (c:=c) (z:=v) hη,he]
  have huv := hQ hu hv hf
  subst v
  exact hne (mul_right_cancel₀ (fun h=>h0 (h ▸ hu)) he.symm)

/-- The ζ fan, ζ≠1, touches the periodic bush at the single point ζ*a
inside the genuine full inverse critical petal, not an abstract vertex.
All distinct ζ fans are pairwise disjoint because a≠0. -/
theorem actual_inverse_fan_contacts {d q : ℕ} (hd : 2≤d) {c a b : ℂ}
    {Q P : Fin q→Set ℂ} {i₀ : Fin q} (hq : ∃ i : Fin q,i≠i₀)
    (ha : ∀ i,a∈Q i) (ha0 : a≠0) (hab : criticalIter d c a=b)
    (hP : ∀ i j : Fin q,i≠j→P i∩P j={b})
    (hmap : ∀ i : Fin q,MapsTo (criticalIter d c) (Q i) (P i))
    (hCrit : Q i₀=(criticalIter d c) ⁻¹' P i₀)
    (hInj : ∀ i≠i₀,InjOn (criticalIter d c) (Q i))
    (h0 : ∀ i≠i₀,(0:ℂ)∉Q i) :
    (∀ ζ : ℂ,ζ^d=1→ζ≠1→
      extraFan Q i₀ ζ∩bush Q={ζ*a} ∧ ζ*a∈Q i₀) ∧
    (∀ ζ η : ℂ,ζ^d=1→η^d=1→ζ≠η→
      Disjoint (extraFan Q i₀ ζ) (extraFan Q i₀ η)) := by
  constructor
  · intro ζ hζ hζ1
    have hzQ : ζ*a∈Q i₀ := by
      rw [hCrit,mem_preimage,rotation_maps hζ]
      exact hmap i₀ (ha i₀)
    refine ⟨?_,hzQ⟩
    ext x;constructor
    · rintro ⟨hxF,hxB⟩
      obtain ⟨i,hi,⟨u,hu,rfl⟩⟩ := mem_iUnion₂.1 hxF
      obtain ⟨j,hj⟩ := mem_iUnion.1 hxB
      have hi' : i≠i₀ := hi
      by_cases hj₀ : j=i₀
      · subst j
        have hf : criticalIter d c u∈P i∩P i₀ :=
          ⟨hmap i hu,rotation_maps hζ ▸ hmap i₀ hj⟩
        rw [hP _ _ hi',mem_singleton_iff] at hf
        have hu' := hInj i hi' hu (ha i) (hf.trans hab.symm)
        rw [mem_singleton_iff,hu']
      · have hj' : ζ*u∈rotate 1 (Q j) := ⟨ζ*u,hj,by simp⟩
        by_cases hij : i=j
        · subst j
          exact (Set.disjoint_left.1 (same_petal_rotations_disjoint hζ (one_pow d) hζ1
              (hInj i hi') (h0 i hi')) ⟨u,hu,rfl⟩ hj').elim
        · exact (rotated_petal_contact hζ (one_pow d) hP hmap ha hab hij
            (hInj i hi') (hInj j hj₀) ⟨⟨u,hu,rfl⟩,hj'⟩).1
    · rintro rfl
      obtain ⟨i,hi⟩ := hq
      exact ⟨mem_iUnion₂.2 ⟨i,hi,⟨a,ha i,rfl⟩⟩,mem_iUnion.2 ⟨i₀,hzQ⟩⟩
  · intro ζ η hζ hη hne
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.1 hx
    obtain ⟨j,hj,hy'⟩ := mem_iUnion₂.1 hy
    by_cases hij : i=j
    · subst j
      exact Set.disjoint_left.1 (same_petal_rotations_disjoint hζ hη hne (hInj i hi) (h0 i hi)) hx' hy'
    · have h := rotated_petal_contact hζ hη hP hmap ha hab hij (hInj i hi) (hInj j hj) ⟨hx',hy'⟩
      exact hne (mul_right_cancel₀ ha0 ((mem_singleton_iff.1 h.1).symm.trans (mem_singleton_iff.1 h.2)))

end GeneralMultibrot.ActualPeriodicFanIncidence
