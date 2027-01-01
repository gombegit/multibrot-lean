module

public import GeneralMultibrot.InvariantAccessOrder

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder

namespace GeneralMultibrot.InvariantAccessOrder

theorem deck_zero (L : ℝ→ℂ) : deckTranslate L 0=L := by
  funext s; simp [deckTranslate]

theorem deck_add (L : ℝ→ℂ) (a b : ℤ) :
    deckTranslate (deckTranslate L a) b=deckTranslate L (a+b) := by
  funext s
  unfold deckTranslate
  push_cast
  ring

theorem below_deck_sub {L M : ℝ→ℂ} {a b : ℤ} (h : Below (deckTranslate L a) (deckTranslate M b)) (k : ℤ) :
    Below (deckTranslate L (a-k)) (deckTranslate M (b-k)) := by
  have he := h.add (2*Real.pi*((-k:ℤ):ℝ))
  change Below (deckTranslate (deckTranslate L a) (-k)) (deckTranslate (deckTranslate M b) (-k)) at he
  simpa only [deck_add,sub_eq_add_neg] using he

theorem dis_deck_of_physical {x : ℂ} {P Q L M : ℝ→ℂ}
    (hL : IsLog x P L) (hM : IsLog x Q M) (h : Dis P Q) :
    ∀ a b : ℤ, Dis (deckTranslate L a) (deckTranslate M b) := by
  intro a b s t he
  have hE := congrArg exp he
  change exp (L s+(2*Real.pi*(a:ℝ):ℝ)*I)=exp (M t+(2*Real.pi*(b:ℝ):ℝ)*I) at hE
  rw [(hL.add a).eq,(hM.add b).eq] at hE
  exact h s t (sub_left_injective hE)

theorem normalized_unique {x : ℂ} {P Q J L M : ℝ→ℂ}
    (hJ : IsLog x P J) (hL : IsLog x Q L) (hM : IsLog x Q M)
    (h : Dis P Q) (hJL : Between J L) (hJM : Between J M) :
    M=L := by
  obtain ⟨k,hk⟩ := hL.unique hM
  change M=deckTranslate L k at hk
  have he := between_deck_unique hJ.arc hL.arc (dis_deck_of_physical hJ hL h) hJL (hk ▸ hJM)
  rw [hk,he,deck_zero]

/-- The fixed access determines the same deck displacement for every
image of an arc in its adjacent strip. -/
theorem map_normalized_deck {F G : ℂ→ℂ} {x : ℂ} {R : ℝ}
    (hG : LogForm F x x R G) {J L M : ℝ→ℂ}
    (hJ : Arc J) (hL : Arc L) (hM : Arc M)
    (hDL : ∀ a b : ℤ,Dis (deckTranslate J a) (deckTranslate L b))
    (hDM : ∀ a b : ℤ,Dis (deckTranslate J a) (deckTranslate M b))
    (hJL : Between J L) (hJM : Between J M)
    {m k : ℤ} {b t : ℝ}
    (eJ : ∀ᶠ s in atBot,G (J s)=deckTranslate J m (s+b))
    (eL : ∀ᶠ s in atBot,G (L s)=deckTranslate M k (s+t)) :
    k=m := by
  have hu : Below (deckTranslate J m) (deckTranslate M k) := by
    apply below_shift
    exact Below.map hJ hL ((deckTranslate_arc hJ m).shift b)
      ((deckTranslate_arc hM k).shift t)
      (by simpa only [deck_zero] using hDL 0 0) hG.near
      (eJ.mono fun _ hs=>hs.symm) (eL.mono fun _ hs=>hs.symm) hJL.1
  have eJ1 : ∀ᶠ s in atBot,G (deckTranslate J 1 s)=deckTranslate J (m+1) (s+b) := by
    filter_upwards [eJ] with s hs
    change G (J s+(2*Real.pi*(1:ℤ):ℝ)*I)=_
    rw [hG.add,hs,← deck_add]
    rfl
  have hl : Below (deckTranslate M k) (deckTranslate J (m+1)) := by
    apply below_shift
    exact Below.map hL (deckTranslate_arc hJ 1) ((deckTranslate_arc hM k).shift t)
      ((deckTranslate_arc hJ (m+1)).shift b)
      (by simpa only [deck_zero] using (hDL 1 0).symm) hG.near
      (eL.mono fun _ hs=>hs.symm) (eJ1.mono fun _ hs=>hs.symm) hJL.2
  have hu' := below_deck_sub hu m
  have hl' := below_deck_sub hl m
  rw [sub_self,deck_zero] at hu'
  rw [show m+1-m=1 by omega] at hl'
  have h := between_deck_unique hJ hM hDM hJM ⟨hu',hl'⟩
  omega

end GeneralMultibrot.InvariantAccessOrder
