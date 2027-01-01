/-
Private general-degree Multibrot. Genuine complete ordinary real
marks and paired distinct physical cusp rays. A sufficiently small
physical excursion cannot cross two distinct ordinary phases,
and avoidance of actual physical cusp cuts forces its two ends
to belong to the same component of every paired mark circle.
Together these imply that NO actual real mark intervenes. This
removes the circular-side-match assumption from the small-gap
argument, retaining exact real deck phase.
-/
module
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
public import GeneralMultibrot.CanonicalShortSameSideDeck

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal

/-- No true mark is inside any one open interval of a complete
increasing actual real mark list. -/
theorem actual_sorted_interval_mark_free {θ P:ℂ→ℂ} {h:ℝ}
    (R : ReflectedOrdinaryEnd θ P h) {C:Set ℂ}
    {m:ℕ} (r:ℕ→ℝ) (hlt:∀ i<m,r i<r (i+1)) (hper:r m=r 0+1)
    (hCover : ∀ x:ℝ,R.axisPhase x∈C↔∃ i:Fin m,∃ n:ℤ,x=r i+n)
    {i:Fin m} {n:ℤ} {x:ℝ}
    (hx:x∈Ioo (r i+n) (r (i+1)+n)) : R.axisPhase x∉C := by
  intro hc
  obtain ⟨j,k,hxj⟩ := (hCover x).mp hc
  let y:= (x+min (r (i+1)+n) (r (j+1)+k))/2
  have hy : x<y := by
    dsimp [y]
    have hmin : x<min (r (i+1)+n) (r (j+1)+k) := by
      refine lt_min hx.2 ?_
      rw [hxj];linarith [hlt j j.isLt]
    linarith
  have hyi : y∈Ioo (r i+n) (r (i+1)+n) := by
    refine ⟨hx.1.trans hy,?_⟩
    dsimp [y]
    linarith [min_le_left (r (i+1)+(n:ℝ)) (r (j+1)+(k:ℝ)), hx.2]
  have hyj : y∈Ioo (r j+k) (r (j+1)+k) := by
    refine ⟨hxj ▸ hy,?_⟩
    dsimp [y]
    have hR : x<r (j+1)+(k:ℝ) := by rw [hxj];linarith [hlt j j.isLt]
    linarith [min_le_right (r (i+1)+(n:ℝ)) (r (j+1)+(k:ℝ))]
  let D:= actualIncreasingSidePartition (ι:=Unit) (fun _=>m) (fun _=>r)
    (fun _=>hlt) (fun _=>hper)
  obtain ⟨he,_⟩ := D.overlap () i j n k ⟨y,hyi,hyj⟩
  change r i+(n:ℝ)=r j+(k:ℝ) at he
  linarith [hx.1]

/-- Small connected angular oscillation prohibits two distinct
crossed mark phases. A paired mark is not crossed from the same
actual physical-cut side. Hence no real mark is strictly between
the two actual lifted endpoint marks x,y. This uses the companion
mark b (at the SAME physical cusp), not an arbitrary other phase. -/
theorem actual_paired_marks_no_intervening {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h) {C:Set ℂ} {x y:ℝ}
    (hx:R.axisPhase x∉C) (hy:R.axisPhase y∉C)
    (hTwo : ∀ a b:ℝ,R.axisPhase a∈C→R.axisPhase b∈C→
      a∈Ioo (min x y) (max x y)→b∈Ioo (min x y) (max x y)→R.axisPhase a=R.axisPhase b)
    (hPair : ∀ a:ℝ,R.axisPhase a∈C→∃ b:ℝ,a<b∧b<a+1∧R.axisPhase b∈C∧
      ((R.axisPhase x∈R.axisPhase '' Ioo a b∧R.axisPhase y∈R.axisPhase '' Ioo a b)∨
       (R.axisPhase x∈R.axisPhase '' Ioo b (a+1)∧R.axisPhase y∈R.axisPhase '' Ioo b (a+1)))) :
    ∀ a∈Ioo (min x y) (max x y),R.axisPhase a∉C := by
  have main {s t:ℝ} (hs:R.axisPhase s∉C) (ht:R.axisPhase t∉C)
      (hTwo' : ∀ a b:ℝ,R.axisPhase a∈C→R.axisPhase b∈C→
        a∈Ioo s t→b∈Ioo s t→R.axisPhase a=R.axisPhase b)
      (hPair' : ∀ a:ℝ,R.axisPhase a∈C→∃ b:ℝ,a<b∧b<a+1∧R.axisPhase b∈C∧
        ((R.axisPhase s∈R.axisPhase '' Ioo a b∧R.axisPhase t∈R.axisPhase '' Ioo a b)∨
         (R.axisPhase s∈R.axisPhase '' Ioo b (a+1)∧R.axisPhase t∈R.axisPhase '' Ioo b (a+1)))) :
      ∀ a∈Ioo s t,R.axisPhase a∉C := by
    intro a ha haC
    obtain ⟨b,hab,hb1,hbC,hSame⟩ := hPair' a haC
    have hne : R.axisPhase a≠R.axisPhase b := by
      intro he
      obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
      have h₀:(0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) from by linarith)
      have h₁:n<1 := by exact_mod_cast (show (n:ℝ)<1 from by linarith)
      omega
    have hPer : R.axisPhase (b-1)=R.axisPhase b := by
      simpa [sub_eq_add_neg] using R.axisPhase_period b (-1:ℤ)
    have hbN : b∉Ioo s t := fun hb=>hne (hTwo' a b haC hbC ha hb)
    have hbN' : b-1∉Ioo s t := fun hb=>hne (by rw [←hPer];exact hTwo' a (b-1) haC (hPer.symm ▸ hbC) ha hb)
    have hbt : t<b := by
      have htb:t≤b := by
        by_contra! hh
        exact hbN ⟨ha.1.trans hab,hh⟩
      refine lt_of_le_of_ne htb ?_
      intro he
      exact ht (he.symm ▸ hbC)
    have hbs : b-1<s := by
      have hsb : b-1≤s := by
        by_contra! hh
        exact hbN' ⟨hh,by linarith [ha.2]⟩
      refine lt_of_le_of_ne hsb ?_
      intro he
      exact hs (he ▸ (hPer.symm ▸ hbC))
    let A:=R.axisPhase '' Ioo a b
    let B:=R.axisPhase '' Ioo b (a+1)
    have hA : R.axisPhase t∈A := ⟨t,⟨ha.2,hbt⟩,rfl⟩
    have hB : R.axisPhase s∈B := ⟨s+1,⟨by linarith,by linarith [ha.1]⟩,
      by simpa using R.axisPhase_period s 1⟩
    have hDis := (R.actual_axis_phase_interval_partition hab hb1).2.2.2.2.1
    rcases hSame with hh|hh
    · exact disjoint_left.mp hDis hh.1 hB
    · exact disjoint_left.mp hDis hA hh.2
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy] at hTwo ⊢
    exact main hx hy hTwo hPair
  · rw [min_eq_right hyx,max_eq_left hyx] at hTwo ⊢
    exact main hy hx hTwo (fun a ha=>by
      obtain ⟨b,h1,h2,h3,hh⟩:=hPair a ha
      exact ⟨b,h1,h2,h3,hh.elim (fun z=>Or.inl z.symm) (fun z=>Or.inr z.symm)⟩)

/-- Exact same translated interval from absence of intervening
actual real marks. The complete list records ALL turns. -/
theorem actual_no_intervening_same_interval {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h) {C:Set ℂ} {m:ℕ} (r:ℕ→ℝ)
    (hCover : ∀ x:ℝ,R.axisPhase x∈C↔∃ i:Fin m,∃ n:ℤ,x=r i+n)
    (hSide : ∀ x:ℝ,R.axisPhase x∉C→∃ i:Fin m,∃ n:ℤ,x∈Ioo (r i+n) (r (i+1)+n))
    (hNext:∀ i:Fin m,∀ n:ℤ,R.axisPhase (r (i+1)+n)∈C)
    {x y:ℝ} (hx:R.axisPhase x∉C) (hy:R.axisPhase y∉C)
    (hNone : ∀ a∈Ioo (min x y) (max x y),R.axisPhase a∉C) :
    ∃ i:Fin m,∃ n:ℤ,x∈Ioo (r i+n) (r (i+1)+n)∧y∈Ioo (r i+n) (r (i+1)+n) := by
  obtain ⟨i,n,hi⟩:=hSide x hx
  have hLo : r i+(n:ℝ)<y := by
    by_contra! he
    have hMark : R.axisPhase (r i+n)∈C := (hCover _).mpr ⟨i,n,rfl⟩
    rcases lt_or_eq_of_le he with hlt|heq
    · have hyx:y≤x := (hlt.trans hi.1).le
      apply hNone _ _ hMark
      rw [min_eq_right hyx,max_eq_left hyx]
      exact ⟨hlt,hi.1⟩
    · exact hy (heq.symm ▸ hMark)
  have hHi : y<r (i+1)+(n:ℝ) := by
    by_contra! he
    rcases lt_or_eq_of_le he with hlt|heq
    · have hxy:x≤y := (hi.2.trans hlt).le
      apply hNone _ _ (hNext i n)
      rw [min_eq_left hxy,max_eq_right hxy]
      exact ⟨hi.2,hlt⟩
    · exact hy (heq ▸ hNext i n)
  exact ⟨i,n,hi,hLo,hHi⟩

end GeneralMultibrot.CanonicalFullContinuum
