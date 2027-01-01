/-
An increasing lift of an expanding cyclic action cannot have an
aperiodic point between two consecutive translates of a fixed point.
Combined with the actual logarithmic ray order, this proves that every
ray landing together with one periodic ray has the same phase period,
including rays not a priori rational.
-/
module
public import GeneralMultibrot.ActualCoLandingPeriod
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
open Set Function Filter Topology
open GeneralMultibrot.DegreeOneCyclicPeriod
namespace GeneralMultibrot.ExpandingLiftFiniteFibers
set_option maxHeartbeats 1000000

/-- The exact expanding affine congruence excludes a nontrivial monotone
bounded orbit under a cyclic lift with fixed endpoints. -/
theorem fixed_between_anchors {Θ : Set ℝ} {F : ℝ→ℝ} {D : ℕ} (hD : 1<D)
    (hMap : MapsTo F Θ Θ) (hMono : StrictMonoOn F Θ)
    (hCong : ∀ t∈Θ,∃ k : ℤ,F t=(D:ℝ)*t+k)
    {x y : ℝ} (hx : x∈Θ) (hx1 : x+1∈Θ) (hy : y∈Θ) (hxy : x≤y) (hyx : y<x+1)
    (hFx : F x=x) (hFx1 : F (x+1)=x+1) : F y=y := by
  by_contra hne
  let a : ℕ→ℝ := fun n=>F^[n] y
  have ha (n : ℕ) : a n∈Θ := hMap.iterate n hy
  have hlow (n : ℕ) : x≤a n := by
    have h := (iterate_strictMonoOn hMap hMono n).monotoneOn hx hy hxy
    rwa [Function.iterate_fixed hFx n] at h
  have hhigh (n : ℕ) : a n<x+1 := by
    have h := iterate_strictMonoOn hMap hMono n hy hx1 hyx
    rwa [Function.iterate_fixed hFx1 n] at h
  have hAsc : StrictMono a ∨ StrictAnti a := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact Or.inr (strictAnti_nat_of_succ_lt fun n=>by
        change F^[n+1] y<F^[n] y
        rw [iterate_succ_apply]
        exact iterate_strictMonoOn hMap hMono n (hMap hy) hy hlt)
    · exact Or.inl (strictMono_nat_of_lt_succ fun n=>by
        change F^[n] y<F^[n+1] y
        rw [iterate_succ_apply]
        exact iterate_strictMonoOn hMap hMono n hy (hMap hy) hgt)
  have hLim : ∃ l : ℝ,Tendsto a atTop (𝓝 l) := by
    rcases hAsc with h|h
    · exact ⟨_,tendsto_atTop_ciSup h.monotone ⟨x+1,by rintro _ ⟨n,rfl⟩;exact (hhigh n).le⟩⟩
    · exact ⟨_,tendsto_atTop_ciInf h.antitone ⟨x,by rintro _ ⟨n,rfl⟩;exact hlow n⟩⟩
  obtain ⟨l,hl⟩ := hLim
  let δ : ℕ→ℝ := fun n=>a (n+1)-a n
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := ((tendsto_add_atTop_iff_nat 1).2 hl).sub hl
    rwa [sub_self] at h
  have hδne (n : ℕ) : δ n≠0 := by
    rcases hAsc with h|h
    · exact sub_ne_zero.2 (h (show n<n+1 by omega)).ne'
    · exact sub_ne_zero.2 (h (show n<n+1 by omega)).ne
  have hrec (n : ℕ) : ∃ k : ℤ,δ (n+1)-(D:ℝ)*δ n=k := by
    obtain ⟨i,hi⟩ := hCong _ (ha n)
    obtain ⟨j,hj⟩ := hCong _ (ha (n+1))
    have hA (n : ℕ) : a (n+1)=F (a n) := iterate_succ_apply' F n y
    refine ⟨j-i,?_⟩
    dsimp [δ]
    rw [hA (n+1),hj]
    have h := hA n
    rw [hi] at h
    push_cast
    linear_combination -h
  have hE : Tendsto (fun n=>δ (n+1)-(D:ℝ)*δ n) atTop (𝓝 0) := by
    have h := ((tendsto_add_atTop_iff_nat 1).2 hδ).sub (hδ.const_mul (D:ℝ))
    simpa using h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hE.abs.eventually_lt_const (show |(0:ℝ)|<1 by norm_num))
  have hRecur (n : ℕ) (hn : N≤n) : δ (n+1)=(D:ℝ)*δ n := by
    obtain ⟨k,hk⟩ := hrec n
    have hh := hN n hn
    rw [hk,abs_lt] at hh
    have h₁ : (-1:ℤ)<k := by exact_mod_cast hh.1
    have h₂ : k<(1:ℤ) := by exact_mod_cast hh.2
    have hk0 : k=0 := by omega
    rw [hk0,Int.cast_zero] at hk
    exact sub_eq_zero.1 hk
  have hδmono (m : ℕ) : |δ N|≤|δ (N+m)| := by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [Nat.add_succ,hRecur _ (by omega),abs_mul,abs_of_nonneg (a:=(D:ℝ)) (Nat.cast_nonneg D)]
      have hD' : (1:ℝ)≤D := by exact_mod_cast hD.le
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hD')
  have hpos : 0 < |δ N| := abs_pos.2 (hδne N)
  have hδabs : Tendsto (fun n=>|δ n|) atTop (𝓝 0) := by simpa only [abs_zero] using hδ.abs
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hδabs.eventually_lt_const hpos)
  exact (not_lt_of_ge (hδmono M)) (hM (N+M) (by omega))

/-- Transfer the anchor's phase period without assuming the other point
periodic. Integer translations reduce the other angle to its fundamental
interval, and the checked preceding expanding-orbit lemma excludes drift. -/
theorem phase_period_transfer_no_presumed_period {Θ : Set ℝ} {H : ℝ→ℝ}
    {D : ℕ} (hD : 1<D) (hMap : MapsTo H Θ Θ) (hMono : StrictMonoOn H Θ)
    (hShift : ∀ x∈Θ,∀ k : ℤ,x+k∈Θ)
    (hAdd : ∀ x∈Θ,∀ k : ℤ,H (x+k)=H x+k)
    (hCong : ∀ t∈Θ,∃ k : ℤ,H t=(D:ℝ)*t+k)
    {x y : ℝ} (hx : x∈Θ) (hy : y∈Θ) {n : ℕ} (hn : 0<n)
    {q : ℤ} (hfix : H^[n] x=x+q) : H^[n] y=y+q := by
  let F : ℝ→ℝ := fun t=>H^[n] t+(-q:ℤ)
  have hFM : MapsTo F Θ Θ := fun t ht=>hShift _ (hMap.iterate n ht) (-q)
  have hFS : StrictMonoOn F Θ := by
    intro t ht s hs hts
    change H^[n] t+(-q:ℤ)<H^[n] s+(-q:ℤ)
    linarith [iterate_strictMonoOn hMap hMono n ht hs hts]
  have hFC : ∀ t∈Θ,∃ k : ℤ,F t=((D^n:ℕ):ℝ)*t+k := by
    intro t ht
    obtain ⟨k,hk⟩ := iterate_phase_congruence hMap hCong n ht
    refine ⟨k-q,?_⟩
    dsimp [F]
    rw [hk]
    push_cast;ring
  have hFX : F x=x := by dsimp [F];rw [hfix];push_cast;ring
  have hFX' : F (x+1)=x+1 := by
    dsimp [F]
    have h := iterate_shift hMap hAdd n hx (1:ℤ)
    rw [show H^[n] (x+1)=H^[n] x+1 from by simpa using h,hfix]
    push_cast;ring
  let k : ℤ := -⌊y-x⌋
  let y' := y+(k:ℝ)
  have hy' : y'∈Θ := hShift y hy k
  have hxy' : x≤y' := by
    have h := Int.floor_le (y-x)
    dsimp [y',k]
    push_cast;linarith
  have hy'x : y'<x+1 := by
    have h := Int.lt_floor_add_one (y-x)
    dsimp [y',k]
    push_cast;linarith
  have hx1 : x+1∈Θ := by simpa using hShift x hx (1:ℤ)
  have he := fixed_between_anchors (D:=D^n) (one_lt_pow₀ hD hn.ne') hFM hFS hFC hx hx1 hy' hxy' hy'x hFX hFX'
  change H^[n] (y+(k:ℝ))+(-q:ℤ)=y+(k:ℝ) at he
  rw [iterate_shift hMap hAdd n hy] at he
  push_cast at he
  linarith

end GeneralMultibrot.ExpandingLiftFiniteFibers
