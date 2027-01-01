/- AL6.3 contact set is the compact union of genuine nonperiodic
rotated petals INCLUDING their attachment tips. A cusp-free
periodic endpoint is outside this closed set. Every original
interior point avoids periodic material, so its fine contact
time belongs precisely to this closed extra-material set.
The actual whole polynomial preimage is exhausted algebraically. -/
module
public import GeneralMultibrot.ActualALInverseBushExhaustion
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.ActualALFiniteExtraRotations
public import GeneralMultibrot.CanonicalActualALRealizationStep

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.ActualALFiniteExtraRotations
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALPeriodicPetalMaps
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.ActualALContactDecomposition
set_option maxHeartbeats 2000000

/-- Compact actual extra petals in a full preimage of a periodic
union. Genuine same-phase injection and actual distinct-phase
intersection census force every periodic contact to be a marked
preimage of a true target dividing point. -/
theorem actual_full_cycle_extra_material {d n:ℕ}(hd:2≤d){c:ℂ}
    (Q P:Fin n→Set ℂ){i₀:Fin n}
    (hC:bush Q=bush P)(hQ:∀i,IsCompact (Q i))
    (hMap:∀i,MapsTo (criticalIter d c) (Q i) (P i))
    (hSurj:∀i,SurjOn (criticalIter d c) (Q i) (P i))
    (hCrit:Q i₀=(criticalIter d c)⁻¹' P i₀)
    (hNC:∀i≠i₀,(0:ℂ)∉Q i)(hInj:∀i≠i₀,InjOn (criticalIter d c) (Q i))
    {M:Set ℂ}(hTouch:∀i j:Fin n,i≠j→P i∩P j⊆M):
    let C:=bush Q
    let G:=⋃ζ∈extraRotations d,extraFan Q i₀ ζ
    let Z:=(criticalIter d c)⁻¹' C
    IsCompact G∧Z=C∪G∧C∩G⊆(criticalIter d c)⁻¹' M:=by
  intro C G Z
  have he:Z=C∪G:=by
    change (criticalIter d c)⁻¹' bush Q=bush Q∪⋃ζ∈extraRotations d,extraFan Q i₀ ζ
    rw [show (criticalIter d c)⁻¹' bush Q=(criticalIter d c)⁻¹' bush P from congrArg (Set.preimage (criticalIter d c)) hC]
    exact actual_critical_bush_full_inverse hMap hSurj hCrit hNC
  have hG:IsCompact G:=by
    obtain ⟨e⟩:=actual_extra_rotations_enum hd
    have hEq:G=⋃i:Fin (d-1),extraFan Q i₀ (e i).val:=by
      ext z;constructor
      · intro hz
        obtain ⟨ζ,hζ,hz⟩:=mem_iUnion₂.1 hz
        let i:=e.symm ⟨ζ,hζ⟩
        have hEq:e i=⟨ζ,hζ⟩:=e.apply_symm_apply _
        exact mem_iUnion.2 ⟨i,by simpa[hEq] using hz⟩
      · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        exact mem_iUnion₂.2 ⟨(e i).val,(e i).2,hi⟩
    rw[hEq]
    apply isCompact_iUnion
    intro i
    change IsCompact (⋃j:Fin n,⋃_:(j≠i₀),rotate (e i).val (Q j))
    apply isCompact_iUnion
    intro j
    by_cases hj:j=i₀
    · simp[hj]
    · have hC:= (hQ j).image (continuous_const.mul continuous_id : Continuous (fun z:ℂ=>(e i).val*z))
      simpa [hj,rotate] using hC
  refine ⟨hG,he,?_⟩
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hz.1
  obtain ⟨ζ,hζ,hFan⟩:=mem_iUnion₂.1 hz.2
  obtain ⟨i,hi,w,hw,hew⟩:=mem_iUnion₂.1 hFan
  have hF:criticalIter d c z=criticalIter d c w:=by rw[←hew,rotation_maps hζ.1]
  have hFw:criticalIter d c w∈P i:=hMap i hw
  have hFz:criticalIter d c z∈P j:=hMap j hj
  by_cases h:i=j
  · subst j
    have he':z=w:=hInj i hi hj hw hF
    have hw0:w≠0:=fun hh=>hNC i hi (hh ▸ hw)
    have hζ1:ζ=1:=mul_right_cancel₀ hw0 (by rw[one_mul];simpa [he'] using hew)
    exact False.elim (hζ.2 hζ1)
  · exact hTouch i j h ⟨hF.symm ▸ hFw,hFz⟩

/-- The actual augmented fine contact set equals the contact-time
set of compact extra material plus the two endpoints. Cusp-free
periodic endpoints are absent from that closed extra set. -/
theorem actual_AL_contact_times_extra_material {C G Z Cusp:Set ℂ}(hZ:Z=C∪G)
    (hCG:C∩G⊆Cusp)(γ:C(I,ℂ))(h0:γ 0∈C)(h1:γ 1∈C)
    (hOut:∀t∈Ioo (0:I) 1,γ t∉C)(hNo:∀t:I,γ t∉Cusp):
    γ ⁻¹' Z=(γ ⁻¹' G)∪{0,1}∧γ 0∉G∧γ 1∉G:=by
  refine ⟨?_,fun he=>hNo 0 (hCG ⟨h0,he⟩),fun he=>hNo 1 (hCG ⟨h1,he⟩)⟩
  ext t
  by_cases h:t=0
  · subst t; simp[hZ,h0]
  by_cases h':t=1
  · subst t;simp[hZ,h1]
  have hi:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h),lt_of_le_of_ne t.2.2 h'⟩
  simp[hZ,h,h',hOut t hi]

/-- True completed periodic vertical outside fine islands in
positive time avoids the whole compact extra obstacle, including
the landing (cusp-free), so every extra-material coarse contact
lies in the actual open avoiding domain. -/
theorem actual_AL_periodic_vertical_avoids_extra_material {C G Z Cusp:Set ℂ}(hZ:Z=C∪G)
    (hCG:C∩G⊆Cusp){η:ℝ→ℂ}(h0:η 0∈C)(hNo:η 0∉Cusp)
    (hOut:∀t∈Ioc (0:ℝ) 1,η t∉Z):
    Disjoint G (η '' Icc (0:ℝ) 1):=by
  rw[disjoint_left]
  rintro z hz ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · exact hNo (hCG ⟨h0,h.symm ▸ hz⟩)
  · exact hOut t ⟨h,ht.2⟩ (hZ.symm ▸ Or.inr hz)

end GeneralMultibrot.ActualALContactDecomposition
