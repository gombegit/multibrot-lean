/- A genuinely invariant physical access from the filled set prevents
cyclic permutations of external periodic rays at its endpoint. -/
module

public import GeneralMultibrot.InvariantAccessMap

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.InvariantAccessOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod

namespace GeneralMultibrot.ActualInvariantInternalAccess

set_option maxHeartbeats 2500000

theorem actual_internal_access_fixes_periodic_ray {d p : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d)
    (hfix : orbitPoint d c x p=x) (hm : cycleMultiplier d c x p≠0)
    {P : ℝ→ℂ} (hP : Continuous P) (hPx : ∀ s,P s≠x)
    (hPK : ∀ s,P s∈filledJuliaSet d c) (hPend : Tendsto P atBot (𝓝 x))
    {b : ℝ} (hPinv : ∀ s,orbitPoint d c (P s) p=P (s+b))
    {θ : ℝ} (hθ : θ∈landingAngles d hd c x)
    {r : ℕ} (hr : 0<r)
    (hperiod : IsPeriodicPt (fun u : ℂ=>u^(d^p)) r (phaseAngle θ)) :
    phaseAngle θ^(d^p)=phaseAngle θ := by
  classical
  let D : ℝ := (d:ℝ)^p
  let F : ℂ→ℂ := fun z=>orbitPoint d c z p
  let f : ℂ→ℂ := fun u=>u^(d^p)
  let t := Real.log D
  let Θ := landingAngles d hd c x
  have hF : AnalyticAt ℂ F x := AnalyticAt.comp (f:=fun z : ℂ=>(c,z))
    (analyticAt_orbitPoint_joint d p (c,x)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨R,G,hG⟩ := exists_logForm hF hfix (hasDerivAt_orbitPoint d c x p) hm
  obtain ⟨J,hJ⟩ := exists_isLog hP hPx hPend
  have hPr (a : ℝ) : Dis P (pr d hd c a) := by
    intro s v h
    have hK := hPK s
    rw [h] at hK
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle a) (Real.exp_pos v) hK
  have hMul (a : Θ) : D*(a:ℝ)∈Θ := landingAngles_mul hd hc hfix a.2
  let next : Θ→Θ := fun a=>⟨D*a,hMul a⟩
  choose L₀ hL₀ using fun a : Θ=>exists_lift hd hc a a.2
  have hN (a : Θ) : ∃ k : ℤ,Between J (deckTranslate (L₀ a) k) := by
    apply exists_between_deck hJ.arc (hL₀ a).log.arc
    intro k
    simpa only [deck_zero] using dis_deck_of_physical hJ (hL₀ a).log (hPr a) 0 k
  choose k hk using hN
  let L : Θ→ℝ→ℂ := fun a=>deckTranslate (L₀ a) (k a)
  have hL (a : Θ) : IsLog x (pr d hd c a) (L a) := (hL₀ a).log.add (k a)
  have hEq (a a' : Θ) (he : phaseAngle a=phaseAngle a') : L a'=L a := by
    have hp : pr d hd c a=pr d hd c a' := by funext s; simp only [pr,he]
    have hL' := hL a'
    rw [← hp] at hL'
    exact normalized_unique hJ (hL a) hL' (hPr a) (hk a) (hk a')
  have hDis (a a' : Θ) (hne : phaseAngle a≠phaseAngle a') : Dis (L a) (L a') := by
    have hPhys : Dis (pr d hd c a) (pr d hd c a') := by
      intro s v he
      have he' := congrArg (greenPotential d c) he
      rw [pr_green hd hc,pr_green hd hc] at he'
      have heq : s=v := Real.exp_injective he'
      subst v
      have hPhi := congrArg (globalPhi d hd c) he
      rw [pr_phi hd hc,pr_phi hd hc,exp_add,exp_add] at hPhi
      exact hne (mul_left_cancel₀ (exp_ne_zero _) hPhi)
    simpa only [deck_zero] using dis_deck_of_physical (hL a) (hL a') hPhys 0 0
  have hJmap : ∃ m : ℤ,∀ᶠ s in atBot,
      G (J s)=deckTranslate J m (s+b) := by
    apply hG.adjust hJ.arc (hJ.arc.shift b).cont
    intro s
    rw [hJ.eq,hJ.eq]
    change P (s+b)-x=orbitPoint d c (x+(P s-x)) p-x
    rw [show x+(P s-x)=P s by ring,hPinv]
  obtain ⟨m,hmJ⟩ := hJmap
  have hMap (a : Θ) : ∀ᶠ s in atBot,G (L a s)=deckTranslate (L (next a)) m (s+t) := by
    have hM : ∃ k' : ℤ,∀ᶠ s in atBot,G (L a s)=deckTranslate (L (next a)) k' (s+t) := by
      apply hG.adjust (hL a).arc ((hL (next a)).arc.shift t).cont
      intro s
      rw [(hL (next a)).eq,(hL a).eq]
      change pr d hd c (D*(a:ℝ)) (s+t)-x=orbitPoint d c (x+(pr d hd c a s-x)) p-x
      rw [show x+(pr d hd c a s-x)=pr d hd c a s by ring,pr_iterate hd hc]
    obtain ⟨k',hM⟩ := hM
    have he := map_normalized_deck hG hJ.arc (hL a).arc (hL (next a)).arc
      (dis_deck_of_physical hJ (hL a) (hPr a))
      (dis_deck_of_physical hJ (hL (next a)) (hPr (next a)))
      (hk a) (hk (next a)) hmJ hM
    simpa only [he] using hM
  have hMono (a a' : Θ) (hne : phaseAngle a≠phaseAngle a')
      (h : Below (L a) (L a')) : Below (L (next a)) (L (next a')) := by
    have hu : Below (deckTranslate (L (next a)) m) (deckTranslate (L (next a')) m) := by
      apply below_shift
      exact Below.map (hL a).arc (hL a').arc
        ((deckTranslate_arc (hL (next a)).arc m).shift t)
        ((deckTranslate_arc (hL (next a')).arc m).shift t)
        (hDis a a' hne) hG.near ((hMap a).mono fun _ hs=>hs.symm)
        ((hMap a').mono fun _ hs=>hs.symm) h
    simpa only [sub_self,deck_zero] using below_deck_sub hu m
  let a : Θ := ⟨θ,hθ⟩
  let n := minimalPeriod f (phaseAngle θ)
  have hn : 0<n := hperiod.minimalPeriod_pos hr
  let A : ℕ→Θ := fun i=>next^[i] a
  have hstep (i : ℕ) : A (i+1)=next (A i) := by simp [A,Function.iterate_succ_apply']
  have hphase (i : ℕ) : phaseAngle (A i)=f^[i] (phaseAngle θ) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hstep,Function.iterate_succ_apply',← ih]
      change phaseAngle (D*(A i:ℝ))=f (phaseAngle (A i))
      rw [show D=(d^p:ℕ) by dsimp [D];push_cast;rfl,phaseAngle_pow]
  by_contra hne
  have hn1 : 1<n := by
    by_contra! hn1
    have he : n=1 := by omega
    have h := isPeriodicPt_minimalPeriod f (phaseAngle θ)
    change f^[n] (phaseAngle θ)=phaseAngle θ at h
    rw [he,Function.iterate_one] at h
    exact hne h
  have hcycle : phaseAngle (A n)=phaseAngle (A 0) := by
    rw [hphase,hphase]
    exact isPeriodicPt_minimalPeriod f (phaseAngle θ)
  have hAdj (i : ℕ) (hi : i<n) : phaseAngle (A i)≠phaseAngle (A (i+1)) := by
    intro he
    by_cases h : i+1<n
    · rw [hphase,hphase,iterate_eq_iterate_iff_of_lt_minimalPeriod hi h] at he
      omega
    · have hi' : i+1=n := by omega
      rw [hi',hcycle,hphase,hphase,iterate_eq_iterate_iff_of_lt_minimalPeriod hi hn] at he
      omega
  have hFirst (i : ℕ) (hi : 0 < i) (hin : i<n) : Dis (L (A 0)) (L (A i)) := by
    apply hDis
    intro he
    rw [hphase,hphase,iterate_eq_iterate_iff_of_lt_minimalPeriod hn hin] at he
    omega
  have hEnd : L (A n)=L (A 0) := hEq _ _ hcycle.symm
  have hAdjDis (i : ℕ) (hi : i<n) := hDis _ _ (hAdj i hi)
  rcases below_or (hL (A 0)).arc (hL (A 1)).arc (hAdjDis 0 hn) with h | h
  · have hChain (i : ℕ) (hi : i<n) : Below (L (A i)) (L (A (i+1))) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [hstep i,hstep (i+1)]
        exact hMono _ _ (hAdj i (by omega)) (ih (by omega))
    have hFinal (i : ℕ) (hi : 0 < i) (hi' : i≤n) : Below (L (A 0)) (L (A i)) := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases he : i=0
        · simpa [he] using h
        · exact Below.trans (hL (A 0)).arc (hL (A i)).arc (hL (A (i+1))).arc
            (hFirst i (by omega) (by omega)) (hAdjDis i (by omega))
            (ih (by omega) (by omega)) (hChain i (by omega))
    have hB := hFinal n hn le_rfl
    rw [hEnd] at hB
    exact not_below_self _ hB
  · have hChain (i : ℕ) (hi : i<n) : Below (L (A (i+1))) (L (A i)) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [hstep i,hstep (i+1)]
        exact hMono _ _ ((hAdj i (by omega)).symm) (ih (by omega))
    have hFinal (i : ℕ) (hi : 0 < i) (hi' : i≤n) : Below (L (A i)) (L (A 0)) := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases he : i=0
        · simpa [he] using h
        · exact Below.trans (hL (A (i+1))).arc (hL (A i)).arc (hL (A 0)).arc
            (hAdjDis i (by omega)).symm (hFirst i (by omega) (by omega)).symm
            (hChain i (by omega)) (ih (by omega) (by omega))
    have hB := hFinal n hn le_rfl
    rw [hEnd] at hB
    exact not_below_self _ hB

end GeneralMultibrot.ActualInvariantInternalAccess
