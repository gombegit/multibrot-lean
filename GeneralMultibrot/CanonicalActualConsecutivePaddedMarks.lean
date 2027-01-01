/- AL6.3 exact true marked intervals from the full padded sorted
physical dictionary. The actual endpoint membership excludes
padding, and every integer turn is included in the mark census. -/
module
public import GeneralMultibrot.CanonicalActualPaddedSideMarks
public import GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
public import GeneralMultibrot.CanonicalActualSortedDeckIndex

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualSortedDeckIndex
open GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
noncomputable section
namespace GeneralMultibrot.CanonicalActualConsecutivePaddedMarks

theorem actual_padded_interval_consecutive {ι:Type*}{b:ℕ}
    (m:ι→ℕ)(r:ι→ℕ→ℝ)(hr:∀ (e:ι) (j:ℕ),j < m e → r e j < r e (j+1))
    (hp:∀e,r e (m e)=r e 0+1){M:ι→Set ℝ}
    (hM:∀e x,x∈M e↔∃v:Fin (m e),∃k:ℤ,x=r e v+k)
    {e:ι}{u:Fin b}{n:ℤ}{x:ℝ}
    (hx:x∈Ioo (paddedLo m r e u+n) (paddedHi m r e u+n)):
    ConsecutiveRealMarked (M e) (paddedLo m r e u+n) (paddedHi m r e u+n):=by
  have hu:u.val<m e:=(actual_active_padded_side m r hr).mp (by linarith [hx.1,hx.2])
  simp only [paddedLo,paddedHi,if_pos hu] at hx ⊢
  have hm:0<m e:=by omega
  refine ⟨(hM _ _).2 ⟨⟨u.val,hu⟩,n,rfl⟩,?_,?_⟩
  · by_cases h:u.val+1<m e
    · exact (hM _ _).2 ⟨⟨u.val+1,h⟩,n,rfl⟩
    · have he:u.val+1=m e:=by omega
      refine (hM _ _).2 ⟨⟨0,hm⟩,n+1,?_⟩
      rw [he,hp]
      push_cast
      ring
  · rw [disjoint_left]
    intro y hy hY
    obtain ⟨v,k,rfl⟩:=(hM _ _).1 hY
    have hmono {i j:ℕ}(hij:i≤j)(hj:j≤m e):r e i≤r e j:=by
      rcases hij.eq_or_lt with he|he
      · rw [he]
      · exact (actual_sorted_mark_strict (r e) (hr e) hj he).le
    have hv₀:=hmono (i:=0) (j:=v.val) (Nat.zero_le _) v.isLt.le
    have hv₁:=hmono (i:=v.val) (j:=m e) v.isLt.le le_rfl
    have hu₀:=hmono (i:=0) (j:=u.val) (Nat.zero_le _) hu.le
    have hu₁:=hmono (i:=u.val+1) (j:=m e) (by omega) le_rfl
    rcases lt_trichotomy k n with hk|hk|hk
    · have hki:(k:ℝ)+1≤n:=by exact_mod_cast (show k+1≤n by omega)
      rw [hp] at hv₁
      linarith [hy.1]
    · subst k
      by_cases hle:v.val≤u.val
      · have h:=hmono hle hu.le
        linarith [hy.1]
      · have h:=hmono (show u.val+1≤v.val by omega) v.isLt.le
        linarith [hy.2]
    · have hki:(n:ℝ)+1≤k:=by exact_mod_cast (show n+1≤k by omega)
      rw [hp] at hu₁
      linarith [hy.2]

theorem actual_padded_mark_set_periodic {ι:Type*}(m:ι→ℕ)(r:ι→ℕ→ℝ)(M:ι→Set ℝ)
    (hM:∀e x,x∈M e↔∃v:Fin (m e),∃k:ℤ,x=r e v+k)(e:ι)(x:ℝ)(n:ℤ):
    x∈M e↔x+n∈M e:=by
  rw [hM,hM]
  constructor
  · rintro ⟨v,k,hk⟩
    refine ⟨v,k+n,?_⟩
    push_cast
    rw [hk]
    ring
  · rintro ⟨v,k,hk⟩
    refine ⟨v,k-n,?_⟩
    push_cast
    linarith

end GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
