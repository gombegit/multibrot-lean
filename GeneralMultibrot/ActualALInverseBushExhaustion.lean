/-
Private general-degree Multibrot AL6.3. The entire literal
polynomial inverse obstacle at a critical periodic bush is the
old periodic material plus the d−1 additional rotated fans.
There are no extra islands hidden by restricting to a chosen
inverse branch. The analogous entirety for every isolated
noncritical periodic bush is the union of all d rotated copies.
-/
module
public import GeneralMultibrot.ActualPeriodicFanIncidence

@[expose] public section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPeriodicFanIncidence
noncomputable section
namespace GeneralMultibrot.ActualALInverseBushExhaustion
set_option maxHeartbeats 1600000

def extraRotations (d:ℕ):Set ℂ:={ζ|ζ^d=1∧ζ≠1}

theorem actual_equal_fiber_rotation {d:ℕ}{c z w:ℂ}
    (hw:w≠0)(hf:criticalIter d c z=criticalIter d c w):
    ∃ζ:ℂ,ζ^d=1∧z=ζ*w:=by
  have he:z^d=w^d:=by
    change z^d+c=w^d+c at hf
    exact add_right_cancel hf
  refine ⟨z/w,?_,?_⟩
  · rw [div_pow,he,div_self (pow_ne_zero _ hw)]
  · exact (div_mul_cancel₀ z hw).symm

/-- Exhaust the full physical preimage of the target period-one
flower union. The critical petal already contains all its
preimages; every additional sheet of the other petals is one
of the exact nonidentity root rotations. -/
theorem actual_critical_bush_full_inverse {d q:ℕ}{c:ℂ}
    {P Q:Fin q→Set ℂ}{i₀:Fin q}
    (hMap:∀i,MapsTo (criticalIter d c) (Q i) (P i))
    (hSurj:∀i,SurjOn (criticalIter d c) (Q i) (P i))
    (hCrit:Q i₀=(criticalIter d c) ⁻¹' P i₀)
    (hNC:∀i≠i₀,(0:ℂ)∉Q i):
    (criticalIter d c) ⁻¹' bush P =
      bush Q ∪ ⋃ζ∈extraRotations d,extraFan Q i₀ ζ:=by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    by_cases he:i=i₀
    · subst i
      exact Or.inl (mem_iUnion.2 ⟨i₀,hCrit.symm ▸ hi⟩)
    obtain ⟨w,hw,hwEq⟩:=hSurj i hi
    have hW:w≠0:=fun hz=>hNC i he (hz ▸ hw)
    obtain ⟨ζ,hζ,rfl⟩:=actual_equal_fiber_rotation hW hwEq.symm
    by_cases h1:ζ=1
    · exact Or.inl (mem_iUnion.2 ⟨i,by simpa [h1] using hw⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨ζ,⟨hζ,h1⟩,
        mem_iUnion₂.2 ⟨i,he,⟨w,hw,rfl⟩⟩⟩)
  · rintro (hz|hz)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i,hMap i hi⟩
    · obtain ⟨ζ,hζ,hF⟩:=mem_iUnion₂.1 hz
      obtain ⟨i,hi,w,hw,rfl⟩:=mem_iUnion₂.1 hF
      change criticalIter d c (ζ*w)∈bush P
      rw [rotation_maps hζ.1]
      exact mem_iUnion.2 ⟨i,hMap i hw⟩

/-- Entire inverse of a noncritical periodic bush, once its
actual single periodic inverse branch is onto. This identity
is on all physical points of the global polynomial preimage. -/
theorem actual_noncritical_bush_full_inverse {d:ℕ}{c:ℂ}{B C:Set ℂ}
    (hMap:MapsTo (criticalIter d c) C B)(hSurj:SurjOn (criticalIter d c) C B)
    (hNC:(0:ℂ)∉C):
    (criticalIter d c) ⁻¹' B = ⋃ζ∈{ζ:ℂ|ζ^d=1},rotate ζ C:=by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,hwEq⟩:=hSurj hz
    have hW:w≠0:=fun he=>hNC (he ▸ hw)
    obtain ⟨ζ,hζ,rfl⟩:=actual_equal_fiber_rotation hW hwEq.symm
    exact mem_iUnion₂.2 ⟨ζ,hζ,⟨w,hw,rfl⟩⟩
  · intro hz
    obtain ⟨ζ,hζ,w,hw,rfl⟩:=mem_iUnion₂.1 hz
    change criticalIter d c (ζ*w)∈B
    rw [rotation_maps hζ]
    exact hMap hw

end GeneralMultibrot.ActualALInverseBushExhaustion
