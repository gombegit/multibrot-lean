module

public import GeneralMultibrot.ActualRayReturnOrder

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder

namespace GeneralMultibrot.InvariantAccessOrder

set_option maxHeartbeats 1500000

noncomputable def deckTranslate (L : ℝ→ℂ) (k : ℤ) : ℝ→ℂ :=
  fun s=>L s+(2*Real.pi*(k:ℝ):ℝ)*I

def Between (J L : ℝ→ℂ) : Prop :=
  Below J L ∧ Below L (deckTranslate J 1)

theorem deckTranslate_arc {L : ℝ→ℂ} (h : Arc L) (k : ℤ) :
    Arc (deckTranslate L k) := h.add _

theorem deckTranslate_good {L : ℝ→ℂ} {s : ℝ} {k : ℤ} :
    Good (deckTranslate L k) s↔Good L s := good_add

theorem deckTranslate_re (L : ℝ→ℂ) (k : ℤ) (t : ℝ) :
    (deckTranslate L k t).re=(L t).re := by simp [deckTranslate]

theorem deckTranslate_im (L : ℝ→ℂ) (k : ℤ) (t : ℝ) :
    (deckTranslate L k t).im=(L t).im+2*Real.pi*(k:ℝ) := by simp [deckTranslate]

/-- Logarithmic lift can be uniquely normalized between an access and
its next deck translate, whenever the underlying accesses are
physically disjoint. No asymptotic direction of the internal access
is assumed. -/
theorem exists_between_deck {J L : ℝ→ℂ} (hJ : Arc J) (hL : Arc L)
    (hDis : ∀ k : ℤ,Dis J (deckTranslate L k)) :
    ∃ k : ℤ,Between J (deckTranslate L k) := by
  obtain ⟨s,hs,t,ht,hJs,hLt,he⟩ := exists_good2 hJ hL 0
  let a := ((J s).im-(L t).im)/(2*Real.pi)
  let k : ℤ := ⌊a⌋+1
  have hπ : 0<2*Real.pi := by positivity
  have h1 : a<(k:ℝ) := by
    dsimp [k]; exact_mod_cast Int.lt_floor_add_one a
  have h2 : (k:ℝ)≤a+1 := by
    dsimp [k]; push_cast; linarith [Int.floor_le a]
  have h1' : (J s).im<(L t).im+2*Real.pi*(k:ℝ) := by
    have h := (div_lt_iff₀ hπ).1 h1
    linarith
  have h2' : (L t).im+2*Real.pi*(k:ℝ)≤(J s).im+2*Real.pi := by
    have h : ((k:ℝ)-1)*(2*Real.pi)≤(J s).im-(L t).im :=
      (le_div_iff₀ hπ).1 (show (k:ℝ)-1≤a by linarith)
    nlinarith
  have h2strict : (L t).im+2*Real.pi*(k:ℝ)<(J s).im+2*Real.pi := by
    apply lt_of_le_of_ne h2'
    intro hh
    have hEq : J s=deckTranslate L (k-1) t := by
      apply Complex.ext
      · rwa [deckTranslate_re]
      · rw [deckTranslate_im]
        push_cast
        linarith
    exact hDis (k-1) s t hEq
  refine ⟨k,⟨⟨s,t,hJs,deckTranslate_good.2 hLt,?_,?_⟩,⟨t,s,deckTranslate_good.2 hLt,deckTranslate_good.2 hJs,?_,?_⟩⟩⟩
  · rwa [deckTranslate_re]
  · rwa [deckTranslate_im]
  · rw [deckTranslate_re,deckTranslate_re]; exact he.symm
  · simpa [deckTranslate_im] using h2strict

/-- Two deck translates of the same logarithmic arc cannot both occupy
the interval between an access and its next translate. -/
theorem between_deck_unique {J L : ℝ→ℂ} (hJ : Arc J) (hL : Arc L)
    (hDis : ∀ k l : ℤ,Dis (deckTranslate J k) (deckTranslate L l))
    (h0 : Between J L) {k : ℤ} (hk : Between J (deckTranslate L k)) : k=0 := by
  obtain ⟨s,hs,t,ht,hJs,hLt,he⟩ := exists_good2 hJ hL 0
  have hJ0 : deckTranslate J 0=J := by funext t; simp [deckTranslate]
  have hL0 : deckTranslate L 0=L := by funext t; simp [deckTranslate]
  have hJ1 := deckTranslate_arc hJ 1
  have hLk := deckTranslate_arc hL k
  have hD0 : Dis J L := by simpa [hJ0,hL0] using hDis 0 0
  have hD1 : Dis L (deckTranslate J 1) := by simpa [hL0] using (hDis 1 0).symm
  have hDk : Dis J (deckTranslate L k) := by simpa [hJ0] using hDis 0 k
  have hDk1 : Dis (deckTranslate L k) (deckTranslate J 1) := (hDis 1 k).symm
  have hlow := h0.1.good hJ hL hD0 hJs hLt he
  have hhigh := h0.2.good hL hJ1 hD1 hLt (deckTranslate_good.2 hJs)
    (by rw [deckTranslate_re]; exact he.symm)
  have hlow' := hk.1.good hJ hLk hDk hJs (deckTranslate_good.2 hLt)
    (by rwa [deckTranslate_re])
  have hhigh' := hk.2.good hLk hJ1 hDk1 (deckTranslate_good.2 hLt) (deckTranslate_good.2 hJs)
    (by rw [deckTranslate_re,deckTranslate_re]; exact he.symm)
  rw [deckTranslate_im] at hhigh hlow'
  rw [deckTranslate_im,deckTranslate_im] at hhigh'
  push_cast at hhigh hhigh'
  have hπ : 0<2*Real.pi := by positivity
  have hk1 : (k:ℝ)<1 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h hπ.le
    linarith
  have hkn : (-1:ℝ)<k := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h hπ.le
    linarith
  have hk1' : k<1 := by exact_mod_cast hk1
  have hkn' : -1<k := by exact_mod_cast hkn
  omega

end GeneralMultibrot.InvariantAccessOrder
