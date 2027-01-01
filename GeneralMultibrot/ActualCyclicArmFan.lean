/-
Degree-neutral cyclic order of alternating arms and rays.
Adapted from Kaarel Kurik, MLC/ArcOrder.lean, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The dynamical rotation number is input from the actual physical portrait;
all lift/order implications are independent of degree.
-/
module
public import GeneralMultibrot.ActualArcOrderCore
@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ArcOrder
set_option maxHeartbeats 2000000
lemma periodic_int_congr {α:Type*} {F:ℤ→α} {n:ℕ} (h:∀ i,F (i+n)=F i) {i j:ℤ}
    (hd:(n:ℤ)∣j-i):F j=F i:=by
  obtain ⟨m, hm⟩ := hd
  have key : ∀ (m i : ℤ), F (i + m * n) = F i := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => intro i; rw [← ih i, ← h (i + m * n)]; ring_nf
    | pred m ih => intro i; rw [← ih i, ← h (i + (-(m : ℤ) - 1) * n)]; ring_nf
  rw [show j = i + m * n by rw [mul_comm]; omega, key]

structure Fan (F : ℂ → ℂ) (v : ℂ) (k : ℕ) (ν : ℤ) (a R : ℤ → ℝ → ℂ) : Prop where
  k_pos : 0 < k
  form : ∃ ρ G, LogForm F v v ρ G
  a_cont : ∀ j, Continuous (a j)
  a_ne : ∀ j s, a j s ≠ v
  a_lim : ∀ j, Tendsto (a j) atBot (𝓝 v)
  a_per : ∀ j, a (j + k) = a j
  a_dyn : ∀ j, ∃ e : ℝ, ∀ s, F (a j s) = a (j + 1) (s + e)
  R_arc : ∀ r, Arc (R r)
  R_per : ∀ r s, R (r + k) s = R r s + (2 * π : ℝ) * I
  R_dis : ∀ r r', r ≠ r' → Dis (R r) (R r')
  R_succ : ∀ r, Below (R r) (R (r + 1))
  R_dyn : ∃ e : ℝ, ∀ r s, F (v + exp (R r s)) = v + exp (R (r + ν) (s + e))
  dis : ∀ r j s t, exp (R r s) ≠ a j t - v

namespace Fan
variable {F : ℂ → ℂ} {v : ℂ} {k : ℕ} {ν : ℤ} {a R : ℤ → ℝ → ℂ} (P : Fan F v k ν a R)
include P

lemma R_add (r n : ℤ) (s : ℝ) : R (r + k * n) s = R r s + (2 * π * n : ℝ) * I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show r + (k : ℤ) * (n + 1) = r + k * n + k by ring, P.R_per, ih]; push_cast; ring
  | pred n ih =>
    have := P.R_per (r + k * (-n - 1)) s
    rw [show r + (k : ℤ) * (-n - 1) + k = r + k * (-n) by ring, ih] at this
    push_cast at this ⊢; linear_combination -this

lemma R_lt {r r' : ℤ} (h : r < r') : Below (R r) (R r') := by
  have : ∀ n : ℕ, Below (R r) (R (r + 1 + n)) := fun n => by
    induction n with
    | zero => simpa using P.R_succ r
    | succ n ih =>
      have h1 := P.R_succ (r + 1 + n)
      rw [show r + 1 + (n : ℤ) + 1 = r + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact ih.trans (P.R_arc _) (P.R_arc _) (P.R_arc _) (P.R_dis _ _ (by omega)) (P.R_dis _ _ (by push_cast; omega)) h1
  have h1 := this (r' - r - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show r + 1 + (r' - r - 1) = r' by ring] at h1

lemma lt_of_R {r r' : ℤ} (h : Below (R r) (R r')) (hne : r ≠ r') : r < r' := by
  by_contra h1
  exact h.not (P.R_arc _) (P.R_arc _) (P.R_dis _ _ hne) (P.R_lt (by omega))

lemma a_per' {j j' : ℤ} (h : (k : ℤ) ∣ j - j') : a j = a j' := periodic_int_congr P.a_per h

/-- the arc `α` lies between the rays `r` and `r + 1` -/
def Pos (R : ℤ → ℝ → ℂ) (α : ℝ → ℂ) (r : ℤ) : Prop := Below (R r) α ∧ Below α (R (r + 1))

lemma dis_log {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) (r : ℤ) : Dis (R r) α := fun s t e =>
  P.dis r j s t (by rw [e, hα.eq])

lemma exists_pos {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) : ∃ r, Pos R α r := by
  have hk : (0 : ℤ) < k := by exact_mod_cast P.k_pos
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 (P.R_arc 0) hα.arc 0
  have hpi := Real.two_pi_pos
  have key : ∀ m : ℤ, R (k * m) = fun s => R 0 s + (2 * π * m : ℝ) * I := fun m => funext fun s => by rw [← P.R_add, zero_add]
  obtain ⟨m, hm⟩ := exists_int_lt (((α t).im - (R 0 s).im) / (2 * π))
  obtain ⟨m', hm'⟩ := exists_int_gt (((α t).im - (R 0 s).im) / (2 * π))
  rw [lt_div_iff₀ hpi] at hm
  rw [div_lt_iff₀ hpi] at hm'
  have b1 : Below (R (k * m)) α := ⟨s, t, by rw [key]; exact good_add.2 h1, h2, by rw [key]; simpa using h3, by rw [key]; simp; linarith⟩
  have b2 : Below α (R (k * m')) := ⟨t, s, h2, by rw [key]; exact good_add.2 h1, by rw [key]; simpa using h3.symm, by rw [key]; simp; linarith⟩
  obtain ⟨r, hr, hmax⟩ := Int.exists_greatest_of_bdd (P := fun r => Below (R r) α) ⟨k * m', fun r hr => by
    by_contra h
    exact (hr.not (P.R_arc _) hα.arc (P.dis_log hα r)) (b2.trans hα.arc (P.R_arc _) (P.R_arc _) (P.dis_log hα _).symm (P.R_dis _ _ (by omega))
      (P.R_lt (not_le.1 h)))⟩ ⟨_, b1⟩
  refine ⟨r, hr, ?_⟩
  rcases below_or (P.R_arc (r + 1)) hα.arc (P.dis_log hα _) with h | h
  · have := hmax _ h; omega
  · exact h

lemma pos_le {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) {r r' : ℤ} (h : Pos R α r) (h' : Pos R α r') : r' ≤ r := by
  by_contra hlt
  have h1 : Below α (R r') := by
    rcases eq_or_lt_of_le (show r + 1 ≤ r' by omega) with e | e
    · rw [← e]; exact h.2
    · exact h.2.trans hα.arc (P.R_arc _) (P.R_arc _) (P.dis_log hα _).symm (P.R_dis _ _ (by omega)) (P.R_lt e)
  exact h1.not hα.arc (P.R_arc _) (P.dis_log hα _).symm h'.1

lemma pos_unique {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) {r r' : ℤ} (h : Pos R α r) (h' : Pos R α r') : r = r' :=
  le_antisymm (P.pos_le hα h' h) (P.pos_le hα h h')

lemma pos_add {α : ℝ → ℂ} {r : ℤ} (h : Pos R α r) (n : ℤ) : Pos R (fun s => α s + (2 * π * n : ℝ) * I) (r + k * n) := by
  have e : ∀ r : ℤ, R (r + k * n) = fun s => R r s + (2 * π * n : ℝ) * I := fun r => funext fun s => P.R_add r n s
  refine ⟨by rw [e]; exact h.1.add _, ?_⟩
  rw [show r + (k : ℤ) * n + 1 = r + 1 + k * n by ring, e]; exact h.2.add _

/-- `F` shifts the rays by a fixed number of places, and the arms with them -/
lemma exists_shift : ∃ p : ℤ → ℤ, (∀ r, (k : ℤ) ∣ p r - (r + ν)) ∧ ∀ (j : ℤ) (α β : ℝ → ℂ), IsLog v (a j) α → IsLog v (a (j + 1)) β → ∀ r, Pos R α r →
    ∃ n : ℤ, Pos R β (p r + k * n) := by
  obtain ⟨ρ, G, hG⟩ := P.form
  obtain ⟨e, he⟩ := P.R_dyn
  have h1 : ∀ r, ∃ n : ℤ, ∀ᶠ s in atBot, G (R r s) = R (r + ν + k * n) (s + e) := fun r => by
    obtain ⟨n, hn⟩ := hG.adjust (P.R_arc r) (g' := fun s => R (r + ν) (s + e)) ((P.R_arc _).shift e).cont fun s => by rw [he, add_sub_cancel_left]
    exact ⟨n, hn.mono fun s hs => by rw [hs, P.R_add]⟩
  choose n hn using h1
  set p : ℤ → ℤ := fun r => r + ν + k * n r with hp
  have hmono : ∀ r r', r < r' → p r < p r' := fun r r' h => by
    have hne : p r ≠ p r' := fun h2 => by
      obtain ⟨T, hT⟩ := eventually_atBot.1 ((hn r).and ((hn r').and (((P.R_arc r).bot.eventually_lt_atBot ρ).and ((P.R_arc r').bot.eventually_lt_atBot ρ))))
      obtain ⟨c1, c2, c3, c4⟩ := hT T le_rfl
      have c5 := hG.near _ _ c3 c4
      have c6 : r + ν + k * n r = r' + ν + k * n r' := h2
      rw [c1, c2, c6, sub_self, zero_sub, norm_neg] at c5
      have c7 : 0 < ‖R r T - R r' T‖ := norm_pos_iff.2 (sub_ne_zero.2 (P.R_dis _ _ h.ne T T))
      linarith
    refine P.lt_of_R (below_shift (a := e) (b := e) ?_) hne
    exact (P.R_lt h).map (P.R_arc _) (P.R_arc _) ((P.R_arc _).shift e) ((P.R_arc _).shift e) (P.R_dis _ _ h.ne) hG.near
      ((hn r).mono fun s hs => hs.symm) ((hn r').mono fun s hs => hs.symm)
  have hper : ∀ r, p (r + k) = p r + k := fun r => by
    by_contra hne
    obtain ⟨s, c1, c2⟩ := ((hn r).and (hn (r + k))).exists
    have c3 := hG.add (R r s) 1
    rw [c1, ← P.R_add, mul_one, c2, ← P.R_add, mul_one] at c3
    exact P.R_dis _ _ hne _ _ c3
  have hge : ∀ (r : ℤ) (m : ℕ), p r + m ≤ p (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih => have := hmono (r + m) (r + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega); push_cast at this ⊢; omega
  have hsucc : ∀ r, p (r + 1) = p r + 1 := fun r => by
    have h1 := hmono r (r + 1) (by omega)
    have hk := P.k_pos
    have h2 := hge (r + 1) (k - 1)
    rw [show r + 1 + ((k - 1 : ℕ) : ℤ) = r + k by omega, hper] at h2
    omega
  refine ⟨p, fun r => ⟨n r, by simp only [hp]; ring⟩, fun j α β hα hβ r hr => ?_⟩
  obtain ⟨e', he'⟩ := P.a_dyn j
  obtain ⟨m, hm⟩ := hG.adjust hα.arc (g' := fun s => β (s + e')) (hβ.arc.shift e').cont fun s => by
    rw [hβ.eq, hα.eq, add_sub_cancel, he']
  have hβ' := hβ.add m
  have e1 : ∀ᶠ s in atBot, (fun s => β (s + e') + (2 * π * m : ℝ) * I) s = G (α s) := hm.mono fun s hs => hs.symm
  have k1 : Pos R (fun s => β s + (2 * π * m : ℝ) * I) (p r) := by
    constructor
    · exact below_shift (a := e) (b := e') (hr.1.map (P.R_arc _) hα.arc ((P.R_arc _).shift e) (hβ'.arc.shift e') (P.dis_log hα _) hG.near
        ((hn r).mono fun s hs => hs.symm) e1)
    · rw [← hsucc]
      exact below_shift (a := e') (b := e) (hr.2.map hα.arc (P.R_arc _) (hβ'.arc.shift e') ((P.R_arc _).shift e) (P.dis_log hα _).symm hG.near e1
        ((hn (r + 1)).mono fun s hs => hs.symm))
  refine ⟨-m, ?_⟩
  have k2 := P.pos_add k1 (-m)
  convert k2 using 2
  push_cast; ring

/-- the place of the arm `j` is `j ν` places after that of the arm `0` -/
lemma place : ∃ r₀ : ℤ, ∀ (j : ℕ) (α : ℝ → ℂ), IsLog v (a j) α → ∀ r, Pos R α r → (k : ℤ) ∣ r - (r₀ + j * ν) := by
  obtain ⟨α₀, hα₀⟩ := exists_isLog (P.a_cont 0) (P.a_ne 0) (P.a_lim 0)
  obtain ⟨r₀, hr₀⟩ := P.exists_pos hα₀
  obtain ⟨p, hp, hp'⟩ := P.exists_shift
  refine ⟨r₀, fun j => ?_⟩
  induction j with
  | zero =>
    intro α hα r hr
    obtain ⟨n, rfl⟩ := hα₀.unique (by simpa using hα)
    rw [P.pos_unique hα hr (P.pos_add hr₀ n)]
    exact ⟨n, by push_cast; ring⟩
  | succ j ih =>
    intro β hβ r hr
    obtain ⟨α, hα⟩ := exists_isLog (P.a_cont j) (P.a_ne j) (P.a_lim j)
    obtain ⟨q, hq⟩ := P.exists_pos hα
    obtain ⟨n, hn⟩ := hp' j α β hα (by simpa using hβ) q hq
    rw [P.pos_unique hβ hr hn]
    obtain ⟨x, hx⟩ := ih α hα q hq
    obtain ⟨y, hy⟩ := hp q
    exact ⟨x + y + n, by push_cast; linear_combination hx + hy⟩

/-- **[Jas26b, Lemma 5.2(a), (b)], the order.** In the logarithmic coordinate at the vertex the arms and the rays alternate, and the `r`-th arm in the
positive order is the arm of index `r ν'`, where `ν ν' ≡ 1` modulo `k`; so `F` takes each arm to the one that is `ν` places further. -/
theorem alternate {ν' : ℤ} (hν : (k : ℤ) ∣ ν * ν' - 1) : ∃ (U : ℤ → ℝ → ℂ) (r₀ : ℤ), (∀ r, IsLog v (a (r * ν')) (U r)) ∧
    (∀ r s, U (r + k) s = U r s + (2 * π : ℝ) * I) ∧ ∀ r, Below (R (r₀ + r)) (U r) ∧ Below (U r) (R (r₀ + r + 1)) := by
  obtain ⟨r₀, hr₀⟩ := P.place
  have hk : (0 : ℤ) < k := by exact_mod_cast P.k_pos
  have h1 : ∀ r : ℤ, ∃ U, IsLog v (a (r * ν')) U ∧ Pos R U (r₀ + r) := fun r => by
    obtain ⟨α, hα⟩ := exists_isLog (P.a_cont (r * ν')) (P.a_ne _) (P.a_lim _)
    obtain ⟨q, hq⟩ := P.exists_pos hα
    have hj : (((r * ν') % k).toNat : ℤ) = (r * ν') % k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
    have hdiv : (r * ν') % k = r * ν' - k * (r * ν' / k) := Int.emod_def _ _
    have e : a (r * ν') = a (((r * ν') % k).toNat : ℤ) := P.a_per' ⟨r * ν' / k, by rw [hj, hdiv]; ring⟩
    obtain ⟨x, hx⟩ := hr₀ _ α (e ▸ hα) q hq
    obtain ⟨y, hy⟩ := hν
    rw [hj, hdiv] at hx
    refine ⟨_, hα.add (-(x + r * y - r * ν' / k * ν)), ?_⟩
    have := P.pos_add hq (-(x + r * y - r * ν' / k * ν))
    convert this using 1
    linear_combination -hx - r * hy
  choose U hU hP using h1
  refine ⟨U, r₀, hU, fun r => ?_, fun r => hP r⟩
  have e : a ((r + k) * ν') = a (r * ν') := P.a_per' ⟨ν', by ring⟩
  obtain ⟨n, hn⟩ := (hU r).unique (e ▸ hU (r + k))
  have h2 := P.pos_add (hP r) n
  rw [← hn] at h2
  have h3 := P.pos_unique (hU _) (hP (r + k)) h2
  have h4 : n = 1 := by
    have : (k : ℤ) * (n - 1) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 this with h | h <;> omega
  intro s
  rw [hn, h4]; simp

end Fan


end GeneralMultibrot.ArcOrder
