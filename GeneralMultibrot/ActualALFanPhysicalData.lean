/-
Private general-degree Multibrot AL6.3: the d-1 supplementary inverse
fans are genuine compact, connected, full nontrivial continua, rather
than extra geometric assumptions of canonical marked fan assembly.
The only inputs here are actual little petals and their already proved
one-point physical incidence.
-/
module
public import GeneralMultibrot.ActualPeriodicFanIncidence
public import GeneralMultibrot.LittleCycleFullness

@[expose] public section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.LittleCycleFullness
noncomputable section
namespace GeneralMultibrot.ActualALFanPhysicalData

/-- A whole additional inverse fan consists of all rotated noncritical
petals; no deletion of its shared cusp nor closure operation is needed.
All required compact/full/connected properties follow from exact
physical one-point petal incidence. -/
theorem actual_extra_fan_continuum {q : ℕ} {Q : Fin q → Set ℂ}
    {i₀ : Fin q} {ζ a : ℂ} (hζ : ζ ≠ 0)
    (hq : ∃ i : Fin q, i ≠ i₀)
    (hQ : ∀ i ≠ i₀, IsCompact (Q i) ∧ IsPreconnected (Q i) ∧
      IsPreconnected (Q i)ᶜ ∧ (Q i).Nontrivial)
    (ha : ∀ i ≠ i₀, a ∈ Q i)
    (hTouch : ∀ i j : Fin q, i ≠ i₀ → j ≠ i₀ → i ≠ j →
      Q i ∩ Q j ⊆ {a}) :
    IsCompact (extraFan Q i₀ ζ) ∧ IsPreconnected (extraFan Q i₀ ζ) ∧
      IsPreconnected (extraFan Q i₀ ζ)ᶜ ∧
      (extraFan Q i₀ ζ).Nontrivial := by
  let H : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ζ hζ
  have hrot (i : Fin q) : rotate ζ (Q i) = H '' Q i := rfl
  let S (i : ℕ) : Set ℂ := if hi : i < q then
    if h : (⟨i, hi⟩ : Fin q) = i₀ then ∅ else rotate ζ (Q ⟨i,hi⟩) else ∅
  have hS (i : ℕ) (hi : i < q) : IsCompact (S i) ∧ IsPreconnected (S i)ᶜ := by
    simp only [S,dif_pos hi]
    split
    · exact ⟨isCompact_empty,by rw [compl_empty];exact isPreconnected_univ⟩
    · rename_i h
      rw [hrot,←H.image_compl]
      exact ⟨(hQ _ h).1.image H.continuous,(hQ _ h).2.2.1.image H H.continuous.continuousOn⟩
  have hScontact : ∀ i j : ℕ, i < j → j < q →
      ∀ z ∈ S i ∩ S j,z=ζ*a := by
    intro i j hij hj z hz
    have hi : i < q := hij.trans hj
    by_cases hi₀ : (⟨i,hi⟩ : Fin q) = i₀
    · exact False.elim (by simpa [S,hi,hi₀] using hz.1)
    by_cases hj₀ : (⟨j,hj⟩ : Fin q) = i₀
    · exact False.elim (by simpa [S,hj,hj₀] using hz.2)
    have hne : (⟨i,hi⟩ : Fin q) ≠ ⟨j,hj⟩ := by
      intro he
      exact hij.ne (congrArg Fin.val he)
    have h1 : z ∈ rotate ζ (Q ⟨i,hi⟩) := by simpa [S,hi,hi₀] using hz.1
    have h2 : z ∈ rotate ζ (Q ⟨j,hj⟩) := by simpa [S,hj,hj₀] using hz.2
    obtain ⟨u,hu,rfl⟩ := h1
    obtain ⟨v,hv,he⟩ := h2
    have huv : v=u := mul_left_cancel₀ hζ he
    subst v
    have hu' := hTouch _ _ hi₀ hj₀ hne ⟨hu,hv⟩
    rw [mem_singleton_iff] at hu'
    rw [hu']
  have hEq : (⋃ i ∈ Finset.range q,S i)=extraFan Q i₀ ζ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 hz
      have hi' : i<q := Finset.mem_range.1 hi
      by_cases h:(⟨i,hi'⟩:Fin q)=i₀
      · exact False.elim (by simpa [S,hi',h] using hzi)
      exact mem_iUnion₂.2 ⟨⟨i,hi'⟩,h,by simpa [S,hi',h] using hzi⟩
    · intro hz
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨i.val,Finset.mem_range.2 i.isLt,
        by simpa [S,i.isLt,show (⟨i.val,i.isLt⟩:Fin q)≠i₀ from hi] using hzi⟩
  have hCF := finite_marked_union_full S (fun _=>ζ*a) q
    (fun i hi=>(hS i hi).1) (fun i hi=>(hS i hi).2) hScontact
  rw [hEq] at hCF
  let P := fun i : {i : Fin q // i ≠ i₀}=>rotate ζ (Q i.val)
  have hEq' : (⋃ i,P i)=extraFan Q i₀ ζ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨i.val,i.property,hi⟩
    · intro hz
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨i,hi⟩,hzi⟩
  have hC : IsPreconnected (extraFan Q i₀ ζ) := by
    rw [←hEq']
    exact isPreconnected_iUnion ⟨ζ*a,mem_iInter.2 fun i=>⟨a,ha i.val i.property,rfl⟩⟩
      fun i=>(hQ i.val i.property).2.1.image H H.continuous.continuousOn
  obtain ⟨i,hi⟩:=hq
  obtain ⟨u,hu,v,hv,huv⟩ := (hQ i hi).2.2.2
  exact ⟨hCF.1,hC,hCF.2,ζ*u,mem_iUnion₂.2 ⟨i,hi,⟨u,hu,rfl⟩⟩,
    ζ*v,mem_iUnion₂.2 ⟨i,hi,⟨v,hv,rfl⟩⟩,fun he=>huv (mul_left_cancel₀ hζ he)⟩

end GeneralMultibrot.ActualALFanPhysicalData
