/-
An exact cyclic order lift that transfers a consecutive pair to an
adjacent pair generates every phase in one orbit. Quantitative gap
lower bound gives termination of the monotone successor chain.
-/
module
public import GeneralMultibrot.ActualFixedPortraitTransitive

@[expose] public section
open Set Function Filter Topology
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.DegreeOneCyclicPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.CyclicAdjacentTransitivity
set_option maxHeartbeats 1600000

/-- Iterating an exact successor map reaches every actual ordered point
to the right; no finite enumeration of the entire phase circle. -/
theorem forward_adjacent_reaches {Θ:Set ℝ} {F:ℝ→ℝ} {δ:ℝ} (hδ:0<δ)
    (hStep:∀x y,NextGap Θ x y→NextGap Θ (F x) (F y))
    (hMin:∀x y,NextGap Θ x y→δ≤y-x) {a:ℝ} (ha:NextGap Θ a (F a)) :
    ∀y∈Θ,a≤y→∃j:ℕ,F^[j] a=y := by
  have hGap (i:ℕ):NextGap Θ (F^[i] a) (F^[i+1] a) := by
    induction i with
    | zero=>simpa using ha
    | succ i ih=>rw [Function.iterate_succ_apply',show i+1+1=(i+1).succ by rfl,Function.iterate_succ_apply']; exact hStep _ _ ih
  have hGrow:∀i:ℕ,a+δ*i≤F^[i] a := by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      have he:=hMin _ _ (hGap i)
      push_cast;linarith
  intro y hy hay
  obtain ⟨N,hN⟩ := exists_nat_gt ((y-a)/δ)
  have hEx:∃i:ℕ,y≤F^[i] a := by
    refine ⟨N,?_⟩
    have he:=(div_lt_iff₀ hδ).1 hN
    nlinarith [hGrow N]
  let j:=Nat.find hEx
  have hj:y≤F^[j] a:=Nat.find_spec hEx
  by_cases hj0:j=0
  · refine ⟨0,?_⟩
    rw [hj0] at hj
    simpa using le_antisymm hay hj
  have hPrev:F^[j-1] a<y := lt_of_not_ge (Nat.find_min hEx (by dsimp [j];omega))
  have hEd:NextGap Θ (F^[j-1] a) (F^[j] a) := by
    have he:=hGap (j-1)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)] at he
  have hEq:y=F^[j] a := by
    by_contra he
    exact hEd.2.2.2.2 y hy ⟨hPrev,lt_of_le_of_ne hj he⟩
  exact ⟨j,hEq.symm⟩

/-- Analogous exact predecessor chain reaches every ordered point to
the left. -/
theorem backward_adjacent_reaches {Θ:Set ℝ} {F:ℝ→ℝ} {δ:ℝ} (hδ:0<δ)
    (hStep:∀x y,NextGap Θ x y→NextGap Θ (F x) (F y))
    (hMin:∀x y,NextGap Θ x y→δ≤y-x) {a:ℝ} (ha:NextGap Θ (F a) a) :
    ∀y∈Θ,y≤a→∃j:ℕ,F^[j] a=y := by
  have hGap (i:ℕ):NextGap Θ (F^[i+1] a) (F^[i] a) := by
    induction i with
    | zero=>simpa using ha
    | succ i ih=>
      simpa only [←Function.iterate_succ_apply' F (i+1) a,←Function.iterate_succ_apply' F i a] using hStep _ _ ih
  have hGrow:∀i:ℕ,F^[i] a≤a-δ*i := by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      have he:=hMin _ _ (hGap i)
      push_cast;linarith
  intro y hy hay
  obtain ⟨N,hN⟩ := exists_nat_gt ((a-y)/δ)
  have hEx:∃i:ℕ,F^[i] a≤y := by
    refine ⟨N,?_⟩
    have he:=(div_lt_iff₀ hδ).1 hN
    nlinarith [hGrow N]
  let j:=Nat.find hEx
  have hj:F^[j] a≤y:=Nat.find_spec hEx
  by_cases hj0:j=0
  · refine ⟨0,?_⟩
    rw [hj0] at hj
    simpa using le_antisymm hj hay
  have hPrev:y<F^[j-1] a := lt_of_not_ge (Nat.find_min hEx (by dsimp [j];omega))
  have hEd:NextGap Θ (F^[j] a) (F^[j-1] a) := by
    have he:=hGap (j-1)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)] at he
  have hEq:F^[j] a=y := by
    by_contra he
    exact hEd.2.2.2.2 y hy ⟨lt_of_le_of_ne hj he,hPrev⟩
  exact ⟨j,hEq⟩

/-- Exact phase cyclic transitivity from transfer of an adjacent gap
endpoint either forward or backward by a positive iterate. -/
theorem phase_transitive_of_adjacent_move {Θ:Set ℝ} {H:ℝ→ℝ} {D:ℕ}
    (hMap:MapsTo H Θ Θ) (hMono:StrictMonoOn H Θ)
    (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) (hAdd:∀x∈Θ,∀k:ℤ,H (x+k)=H x+k)
    (hSurj:∀z∈Θ,∃w∈Θ,H w=z) (hCong:∀x∈Θ,∃k:ℤ,H x=(D:ℝ)*x+k)
    {δ:ℝ} (hδ:0<δ) (hMin:∀x y,NextGap Θ x y→δ≤y-x)
    {a b:ℝ} (hG:NextGap Θ a b) {r:ℕ}
    (hMove:phaseAngle (H^[r] a)=phaseAngle b ∨ phaseAngle (H^[r] b)=phaseAngle a) :
    ∀y∈Θ,∃j:ℕ,phaseAngle y=(phaseAngle a)^(D^j) := by
  have hStepIter:∀r:ℕ,∀x y,NextGap Θ x y→NextGap Θ (H^[r] x) (H^[r] y) := by
    intro r x y hg
    induction r with
    | zero=>exact hg
    | succ r ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact nextGap_map hMap hMono hShift hAdd hSurj ih
  have hAux (k:ℤ) (F:ℝ→ℝ) (hF:∀x,F x=H^[r] x+(k:ℝ))
      (hDir:NextGap Θ a (F a) ∨ NextGap Θ (F a) a) :
      ∀y∈Θ,∃j:ℕ,phaseAngle y=(phaseAngle a)^(D^j) := by
    have hFM:MapsTo F Θ Θ := fun x hx=>by rw [hF];exact hShift _ (hMap.iterate r hx) k
    have hFC:∀x∈Θ,∃l:ℤ,F x=((D^r:ℕ):ℝ)*x+l := by
      intro x hx
      obtain ⟨l,hl⟩ := iterate_phase_congruence hMap hCong r hx
      exact ⟨l+k,by rw [hF,hl];push_cast;ring⟩
    have hFStep:∀x y,NextGap Θ x y→NextGap Θ (F x) (F y) := by
      intro x y hg
      rw [hF x,hF y]
      exact nextGap_shift hShift (hStepIter r x y hg) k
    intro y hy
    have hReach:∃ t:ℝ,∃ k':ℤ,t=y+k' ∧ ∃i:ℕ,F^[i] a=t := by
      rcases hDir with h|h
      · let k':ℤ:=-⌊y-a⌋
        have hY:a≤y+k' := by dsimp [k'];push_cast;linarith [Int.floor_le (y-a)]
        exact ⟨y+k',k',rfl,forward_adjacent_reaches hδ hFStep hMin h _ (hShift y hy k') hY⟩
      · let k':ℤ:=⌊a-y⌋
        have hY:y+k'≤a := by dsimp [k'];linarith [Int.floor_le (a-y)]
        exact ⟨y+k',k',rfl,backward_adjacent_reaches hδ hFStep hMin h _ (hShift y hy k') hY⟩
    obtain ⟨t,k',ht,i,hi⟩ := hReach
    obtain ⟨l,hl⟩ := iterate_phase_congruence hFM hFC i hG.1
    rw [hi,ht] at hl
    refine ⟨r*i,?_⟩
    rw [pow_mul,←phaseAngle_pow]
    apply phaseAngle_eq_iff.2
    refine ⟨l-k',?_⟩
    push_cast at *
    linarith
  rcases hMove with he|he
  · obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 he
    let F:ℝ→ℝ := fun x=>H^[r] x+(-k:ℤ)
    have hF:F a=b := by dsimp [F];rw [hk];push_cast;ring
    exact hAux (-k) F (fun _=>rfl) (Or.inl (by rw [hF];exact hG))
  · obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 he
    let F:ℝ→ℝ := fun x=>H^[r] x+(-k:ℤ)
    have hF:F b=a := by dsimp [F];rw [hk];push_cast;ring
    have hh:NextGap Θ (F a) (F b) := nextGap_shift hShift (hStepIter r a b hG) (-k)
    rw [hF] at hh
    exact hAux (-k) F (fun _=>rfl) (Or.inr hh)

end GeneralMultibrot.CyclicAdjacentTransitivity
