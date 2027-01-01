/-
SPDX-License-Identifier: Apache-2.0
Additive full-global-monodromy variant of the existing independently
checked PrimitiveWalkLoss source. Original files and theorem API remain
unchanged. Only the global subgroup premise is corrected: local marked
loop generators belong to the full genuine transitive monodromy group.
Exact generic short/many-walk counts and retained family lower
bound of Kurik WalksB.lean (pinned 1927e00ddc59), with arbitrary
local degree bound D, critical count τ, original degree d₀.
Combines CtA–CtC long/exit losses with verified genuine metric inputs.
-/
module
public import GeneralMultibrot.PrimitiveWalkLossFullC

@[expose] public section
open Set MeasureTheory ENNReal
open scoped Classical Finset
open GeneralMultibrot.PrimitiveQuantitative
noncomputable section
namespace GeneralMultibrot.PrimitiveWalkLossFull
set_option maxHeartbeats 5000000
namespace Base
variable {p : ℕ} [NeZero p] {τ D : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ D κ w Wout Cerr)
theorem X_le (α : B.Arc) : B.X α≤2*w := by
  have h1 := Finset.single_le_sum (f:=B.X) (fun β _=>B.X_nonneg β)
    (Finset.mem_filter.2 ⟨Finset.mem_univ α,rfl⟩ : α∈Finset.univ.filter fun β=>B.asrc β=B.asrc α)
  have h2 := B.inc_le (B.asrc α)
  have h3 := B.lw_le (B.asrc α)
  have h4 := B.V_nonneg (B.asrc α)
  nlinarith [B.κ_le,B.w_pos]
/-- Out-degree of the graph of disks and allowed segments. -/
lemma encard_out_le {a : ℝ} (ha : 0 < a) (Y : B.Disk) :
    {s | B.sSrc s = Y ∧ B.Allowed a s}.encard ≤ (nb a * D : ℕ) := by
  have h1 : {s | B.sSrc s = Y ∧ B.Allowed a s} ⊆
      ⋃ α ∈ ((Finset.univ.filter fun α => B.asrc α = B.ov Y ∧ a * w ≤ B.X α : Finset B.Arc) : Set B.Arc),
        {s | B.sSrc s = Y ∧ B.proj s = some α} := by
    rintro s ⟨hs, α, hα, hX⟩
    refine mem_iUnion₂.2 ⟨α, ?_, hs, hα⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨by rw [B.proj_src s α hα, hs], hX⟩
  refine (encard_le_encard h1).trans (encard_biUnion_le ?_ fun α _ => ?_)
  · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast B.card_big_src ha _
  · exact (B.lift_card Y α).trans (by exact_mod_cast B.deg_le Y)


end Base
/-- `C₁` of Section 3.9. -/
def C1 (D m : ℕ) (a : ℝ) : ℕ := (∑ k ∈ Finset.range m, (nb a * D) ^ k) * (nb a * D)

/-- `C' = ∑_{k ≤ r} (2 d / a_m)^k`. -/
def Cw (D r : ℕ) (a : ℝ) : ℕ := ∑ k ∈ Finset.range (r + 1), (nb a * D) ^ k

namespace Base
variable {p : ℕ} [NeZero p] {τ D : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ D κ w Wout Cerr)

/-- The walk of a leaf: its non-trivial segments, in order. -/
def walk (ℓ : B.Leaf) : List B.Seg := (List.range (B.slen ℓ)).map (B.seg ℓ)

/-- Leaves that are not rejected and meet fewer than `m` disks other than the start. -/
def Short (m : ℕ) (a : ℕ → ℝ) : Set B.Leaf := {ℓ | ℓ ∉ B.Rejected m a ∧ ℓ ∉ B.Reaches m}

lemma walk_eq {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') :
    B.slen ℓ = B.slen ℓ' ∧ ∀ n < B.slen ℓ, B.seg ℓ n = B.seg ℓ' n := by
  have h1 : B.slen ℓ = B.slen ℓ' := by simpa [walk] using congrArg List.length h
  refine ⟨h1, fun n hn => ?_⟩
  have h2 := congrArg (fun l => l[n]?) h
  simp only [walk, List.getElem?_map, List.getElem?_range hn, List.getElem?_range (h1 ▸ hn),
    Option.map_some, Option.some.injEq] at h2
  exact h2

lemma dvis_congr {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') {n : ℕ} (hn : n ≤ B.slen ℓ) :
    B.dvis ℓ n = B.dvis ℓ' n := by
  obtain ⟨-, h2⟩ := B.walk_eq h
  cases n with
  | zero => simp only [dvis, vis, h2 0 (B.slen_pos ℓ)]
  | succ n => simp only [dvis, vis, h2 n (by omega)]

lemma met_congr {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') {n : ℕ} (hn : n ≤ B.slen ℓ) :
    met (B.dvis ℓ) n = met (B.dvis ℓ') n := by
  ext x; rw [mem_met, mem_met]
  exact exists_congr fun k => and_congr_right fun hk => by rw [B.dvis_congr h (hk.trans hn)]

lemma short_congr {m : ℕ} {a : ℕ → ℝ} {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ')
    (hs : ℓ ∈ B.Short m a) : ℓ' ∈ B.Short m a := by
  obtain ⟨h1, h2⟩ := B.walk_eq h
  refine ⟨fun ⟨n, hn, h3, h4⟩ => hs.1 ⟨n, h1 ▸ hn, ?_, ?_⟩, fun ⟨n, hn, h3⟩ => hs.2 ⟨n, h1 ▸ hn, ?_⟩⟩
  · rw [B.met_congr h (h1 ▸ hn.le)]; exact h3
  · rw [B.met_congr h (h1 ▸ hn.le), h2 n (h1 ▸ hn)]; exact h4
  · rw [B.met_congr h (h1 ▸ hn)]; exact h3

lemma allowed_short {m : ℕ} {a : ℕ → ℝ} (hanti : Antitone a) {ℓ : B.Leaf} (h : ℓ ∈ B.Short m a) {n : ℕ}
    (hn : n < B.slen ℓ) : B.Allowed (a m) (B.seg ℓ n) := by
  have h1 : #(met (B.dvis ℓ) n) ≤ m := by
    by_contra hc; exact h.2 ⟨n, hn.le, by omega⟩
  have h2 : B.Allowed (a #(met (B.dvis ℓ) n)) (B.seg ℓ n) := by
    by_contra hc; exact h.1 ⟨n, hn, h1, hc⟩
  obtain ⟨α, h3, h4⟩ := h2
  exact ⟨α, h3, (mul_le_mul_of_nonneg_right (hanti h1) B.w_pos.le).trans h4⟩

lemma encard_prim_le : (range B.prim).encard ≤ (p : ℕ) := by
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]

/-- The non-trivial segments used by the leaves in `Short` lie in at most `C₁ p` classes. -/
lemma exists_classes {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    ∃ E : Finset B.Seg, #E ≤ C1 D m (a m) * p ∧ (∀ s ∈ E, B.Allowed (a m) s) ∧
      ∀ ℓ ∈ B.Short m a, ∀ n < B.slen ℓ, B.seg ℓ n ∈ E := by
  set Vs : Set B.Disk := ⋃ k ∈ Finset.range m, Reach B.sSrc B.sTgt (B.Allowed (a m)) (range B.prim) k
  have hVs : Vs.encard ≤ (∑ k ∈ Finset.range m, p * (nb (a m) * D) ^ k : ℕ) :=
    encard_reach_lt_le B.encard_prim_le (fun Y => B.encard_out_le (ha m) Y) m
  have hEs := encard_biUnion_le hVs fun Y _ => B.encard_out_le (ha m) Y
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hEs
  refine ⟨hfin.toFinset, ?_, fun s hs => ?_, fun ℓ hℓ n hn => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine hcard.trans (le_of_eq ?_)
    rw [C1, ← Finset.mul_sum]; ring
  · obtain ⟨Y, -, h⟩ := mem_iUnion₂.1 (hfin.mem_toFinset.1 hs); exact h.2
  · have hal := fun i (hi : i < n) => B.allowed_short hanti hℓ (hi.trans hn)
    obtain ⟨k, hk, hk'⟩ := met_subset_reach (src := B.sSrc) (tgt := B.sTgt) (ok := fun _ => B.Allowed (a m))
      (fun _ _ _ _ h => h) (f := B.seg ℓ) (n := n) (fun i hi => B.dvis_eq ℓ (hi.trans hn)) hal
      (B.sSrc (B.seg ℓ n)) (mem_met.2 ⟨n, le_rfl, B.dvis_eq ℓ hn⟩)
    have h1 : #(met (vis B.sSrc B.sTgt (B.seg ℓ)) n) ≤ m := by
      by_contra hc; exact hℓ.2 ⟨n, hn.le, not_le.1 hc⟩
    have h2 : 1 ≤ #(met (vis B.sSrc B.sTgt (B.seg ℓ)) n) := one_le_card_met (B.dvis_zero ℓ) n
    refine hfin.mem_toFinset.2 (mem_iUnion₂.2 ⟨_, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩,
      rfl, B.allowed_short hanti hℓ hn⟩)
    have hmonoS : ∀ (S S' : Set B.Disk) (ok : B.Seg → Prop), S ⊆ S' → ∀ k,
        Reach B.sSrc B.sTgt ok S k ⊆ Reach B.sSrc B.sTgt ok S' k := by
      intro S S' ok hS k
      induction k with
      | zero => exact hS
      | succ k ih => rintro y ⟨s, h2, h3, h4⟩; exact ⟨s, ih h2, h3, h4⟩
    refine hmonoS _ _ _ ?_ k hk'
    rw [singleton_subset_iff, B.seg_start]; exact ⟨_, rfl⟩

/-- Walks with more than `r` non-trivial segments carry mass at most `κ C₁ p (2w+3) / r²`. -/
lemma mass_many_le (test_metric : ∀ s α, B.proj s=some α→
    ∃ ρ : B.UN→ℝ≥0∞,Measurable ρ∧∫⁻ y,ρ y^2 ∂B.AN≤ENNReal.ofReal (B.X α+3)∧
      ∀ ℓ n,n<B.slen ℓ→ B.seg ℓ n=s→1≤B.flow.len ρ ℓ (B.piece ℓ n))
    {m r : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    (r : ℝ≥0∞) ^ 2 * B.μ {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} ≤
      ENNReal.ofReal (κ * (C1 D m (a m) * p * (2 * w + 3))) := by
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  obtain ⟨E, hE, hEa, hEs⟩ := B.exists_classes (m := m) ha hanti
  have hex : ∀ s : E, ∃ ρ : B.UN → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂B.AN ≤ ENNReal.ofReal (2 * w + 3) ∧
      ∀ ℓ n, n < B.slen ℓ → B.seg ℓ n = s → 1 ≤ B.flow.len ρ ℓ (B.piece ℓ n) := by
    rintro ⟨s, hs⟩
    obtain ⟨α, hα, -⟩ := hEa s hs
    obtain ⟨ρ, h1, h2, h3⟩ := test_metric s α hα
    exact ⟨ρ, h1, h2.trans (ENNReal.ofReal_le_ofReal (by linarith [X_le B α])), h3⟩
  choose ρ hρ hA hl using hex
  have hmeas : Measurable fun y => ⨆ s, ρ s y := Measurable.iSup hρ
  have h := B.flow.length_area hmeas (S := {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ}) (L := r) (by
    rintro ℓ ⟨hℓ, hr⟩
    calc (r : ℝ≥0∞) ≤ B.slen ℓ := by exact_mod_cast hr.le
      _ = ∑ _n ∈ Finset.range (B.slen ℓ), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range (B.slen ℓ), B.flow.len (fun y => ⨆ s, ρ s y) ℓ (B.piece ℓ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn := Finset.mem_range.1 hn
          exact (hl ⟨_, hEs ℓ hℓ n hn⟩ ℓ n hn rfl).trans
            (B.flow.len_mono fun y => le_iSup (fun s => ρ s y) ⟨_, hEs ℓ hℓ n hn⟩)
      _ ≤ _ := B.flow.sum_len_le _ (fun n _ => B.piece_meas _ _)
          (fun n hn n' hn' hne => B.piece_disj ℓ _ _ (Finset.mem_range.1 hn) (Finset.mem_range.1 hn') hne)
          fun n _ => B.piece_sub _ _)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hκ]
  gcongr
  calc _ ≤ ∫⁻ y, ∑ s, ρ s y ^ 2 ∂B.AN := by
        refine lintegral_mono fun y => ?_
        rcases isEmpty_or_nonempty E with h | h
        · simp
        · obtain ⟨s, h1⟩ := exists_eq_ciSup_of_finite (f := fun s => ρ s y)
          dsimp only
          rw [← h1]
          exact Finset.single_le_sum (f := fun s => ρ s y ^ 2) (fun _ _ => bot_le) (Finset.mem_univ s)
    _ = ∑ s, ∫⁻ y, ρ s y ^ 2 ∂B.AN := lintegral_finsetSum _ fun s _ => (hρ s).pow_const 2
    _ ≤ ∑ _s : E, ENNReal.ofReal (2 * w + 3) := Finset.sum_le_sum fun s _ => hA s
    _ = ENNReal.ofReal (#E * (2 * w + 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        have := B.w_pos
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact_mod_cast hE

/-- A walk is determined by its primary start and its segments: at most `C' p` walks with at most `r`
non-trivial segments. -/
lemma encard_walks_le {m r : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    (B.walk '' {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r}).encard ≤ (Cw D r (a m) * p : ℕ) := by
  set q := nb (a m) * D
  let P : ℕ → Set (ZMod p × List B.Seg) := fun k => {x | ∃ ℓ ∈ B.Short m a, k ≤ B.slen ℓ ∧
    x = (B.start ℓ, (List.range k).map (B.seg ℓ))}
  have hP : ∀ k, (P k).encard ≤ (p * q ^ k : ℕ) := by
    intro k
    induction k with
    | zero =>
      have : P 0 ⊆ (fun i => (i, [])) '' (univ : Set (ZMod p)) := by
        rintro _ ⟨ℓ, -, -, rfl⟩; exact ⟨B.start ℓ, mem_univ _, by simp⟩
      refine (encard_le_encard this).trans ((encard_image_le _ _).trans ?_)
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]; simp
    | succ k ih =>
      have hrep : ∀ x ∈ P k, ∃ o : Option B.Disk, ∀ ℓ ∈ B.Short m a, k ≤ B.slen ℓ →
          x = (B.start ℓ, (List.range k).map (B.seg ℓ)) → B.dvis ℓ k = o := by
        rintro _ ⟨ℓ, -, -, rfl⟩
        refine ⟨B.dvis ℓ k, fun ℓ' _ _ he => ?_⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        cases k with
        | zero => rw [B.dvis_zero, B.dvis_zero]; exact congrArg _ (congrArg _ h1.symm)
        | succ k =>
          have h3 := congrArg (fun l => l[k]?) h2
          simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_self k), Option.map_some,
            Option.some.injEq] at h3
          simp only [dvis, vis, h3]
      choose! o ho using hrep
      have hsub : P (k + 1) ⊆ ⋃ x ∈ P k, (fun s => (x.1, x.2 ++ [s])) ''
          {s | some (B.sSrc s) = o x ∧ B.Allowed (a m) s} := by
        rintro _ ⟨ℓ, hℓ, hk, rfl⟩
        refine mem_iUnion₂.2 ⟨(B.start ℓ, (List.range k).map (B.seg ℓ)), ⟨ℓ, hℓ, by omega, rfl⟩,
          B.seg ℓ k, ⟨?_, B.allowed_short hanti hℓ (by omega)⟩, ?_⟩
        · rw [← ho _ ⟨ℓ, hℓ, by omega, rfl⟩ ℓ hℓ (by omega) rfl, B.dvis_eq ℓ (by omega)]
        · simp [List.range_succ]
      have hstep : ∀ x ∈ P k, ((fun s => (x.1, x.2 ++ [s])) ''
          {s | some (B.sSrc s) = o x ∧ B.Allowed (a m) s}).encard ≤ q := by
        intro x _
        refine (encard_image_le _ _).trans ?_
        rcases h : o x with _ | Y
        · simp
        · refine le_trans (encard_le_encard fun s hs => ?_) (B.encard_out_le (ha m) Y)
          exact ⟨Option.some.inj hs.1, hs.2⟩
      refine (encard_le_encard hsub).trans ((encard_biUnion_le ih hstep).trans (le_of_eq ?_))
      rw [pow_succ, mul_assoc]
  have hsub : B.walk '' {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r} ⊆
      Prod.snd '' ⋃ k ∈ Finset.range (r + 1), P k := by
    rintro _ ⟨ℓ, ⟨hℓ, hr⟩, rfl⟩
    exact ⟨(B.start ℓ, B.walk ℓ), mem_iUnion₂.2 ⟨B.slen ℓ, Finset.mem_range.2 (by omega), ℓ, hℓ, le_rfl, rfl⟩, rfl⟩
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  have : ∀ n, (⋃ k ∈ Finset.range n, P k).encard ≤ (∑ k ∈ Finset.range n, p * q ^ k : ℕ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp), Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hP n) ih)
  refine (this _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, mul_comm]; rfl

end Base

/-- The properties of a family of retained leaves (Proposition 3.11), as used in Section 4: at most `C' p`
walks; whole walk classes, each of mass at least `c w`; only segments allowed for the cutoff `am`, at most `r` of
them; and the last disk is primary, so the walk is horizontal. -/
structure Retained {p : ℕ} [NeZero p] {τ D : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ D κ w Wout Cerr) (C' r : ℕ) (c am : ℝ)
    (R : Set B.Leaf) : Prop where
  /-- at most `C' p` walks -/
  card_walks : (B.walk '' R).encard ≤ (C' * p : ℕ)
  /-- whole walk classes -/
  full : ∀ ℓ ∈ R, ∀ ℓ', B.walk ℓ' = B.walk ℓ → ℓ' ∈ R
  /-- each walk is carried by mass at least `c w` -/
  mass : ∀ ℓ ∈ R, c * w ≤ B.μ.real {ℓ' | B.walk ℓ' = B.walk ℓ}
  /-- every segment is allowed for the cutoff `am` -/
  allowed : ∀ ℓ ∈ R, ∀ n < B.slen ℓ, B.Allowed am (B.seg ℓ n)
  /-- at most `r` segments -/
  short : ∀ ℓ ∈ R, B.slen ℓ ≤ r
  /-- the walk ends at a primary disk -/
  ends : ∀ ℓ ∈ R, ∃ i, B.sTgt (B.seg ℓ (B.slen ℓ - 1)) = some (B.prim i)


/-- Genuine primitive-specific geometric inputs in addition to CtA:
local peripheral widths, total transverse horizontal mass, actual
terminal primary disks, and actual lifted-class admissible tests. -/
structure PrimitiveLeafExtra {p : ℕ} [NeZero p] {τ D : ℕ} {κ w Wout Cerr : ℝ}
    (d₀ : ℕ) (B : Base p τ D κ w Wout Cerr) where
  hlw : ∀ i,w/((d₀:ℝ)*κ)≤B.lw i
  mass_ge : B.toArcs.horiz-1≤B.μ.real univ
  ends : ∀ ℓ Y,B.sTgt (B.seg ℓ (B.slen ℓ-1))=some Y→∃ i,Y=B.prim i
  test_metric : ∀ s α,B.proj s=some α→
    ∃ ρ : B.UN→ℝ≥0∞,Measurable ρ∧∫⁻ y,ρ y^2 ∂B.AN≤ENNReal.ofReal (B.X α+3)∧
      ∀ ℓ n,n<B.slen ℓ→ B.seg ℓ n=s→1≤B.flow.len ρ ℓ (B.piece ℓ n)

/-- **Proposition 3.11.** All constants are fixed before `p`, in the order `m`, cutoffs, `r`, `c`. The error
`o(pw)` of the paper is `K (p + W_out)` here; see `error_small`. The lower bound `1 ≤ w` replaces "for large
`w`". -/
theorem prop_3_11 (τ D d₀ : ℕ) (hD : 0<D) (hd₀ : 0<d₀) (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr) {η : ℝ} (hη : 0 < η) :
    ∃ (C' r : ℕ) (c am K : ℝ), 0 < c ∧ 0 < am ∧ 0 < K ∧
      ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p τ D κ w Wout Cerr) (_ : PrimitiveLeafExtra d₀ B) (_ : Cover B T), 1 ≤ w →
        ∃ R : Set B.Leaf, Retained B C' r c am R ∧
          p * w / (2*(d₀:ℝ)*κ) - 4 * η * (p * w) - K * (p + Wout) ≤ B.μ.real R := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  -- first `m`, then the cutoffs, then `r`, then `c`
  obtain ⟨m, hmη⟩ := exists_nat_ge (5 * D / η)
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hmη
  have hm : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨a, -, ha, hanti, hcut⟩ := GeneralMultibrot.PrimitiveQuantitative.exists_cutoffs hη hd hm0
  obtain ⟨r, hrη⟩ := exists_nat_ge (6 * C1 D m (a m) / η + 1)
  have hr1 : (1:ℝ) ≤ r := le_trans (by have : (0:ℝ) ≤ 6 * C1 D m (a m) / η := by positivity
                                       linarith) hrη
  have hCw : (1:ℝ) ≤ Cw D r (a m) := by
    have : 1 ≤ Cw D r (a m) := by
      rw [Cw, Finset.sum_range_succ']; simp
    exact_mod_cast this
  set K₀ := ∑ s ∈ Finset.Icc 1 m, 2 * (D:ℝ) * Base.Mn D a s * (Cerr + 14)
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun s _ => by positivity
  have hC310 : 0 ≤ C310 D τ T m (a m) := by rw [C310]; positivity
  refine ⟨Cw D r (a m), r, η / Cw D r (a m), a m, K₀ + C310 D τ T m (a m) + Cerr + 2, by positivity, ha m,
    by positivity, fun p _ κ w Wout B E C hw1 => ?_⟩
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  set c := η / Cw D r (a m)
  let St : Set B.Leaf := {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r}
  let R : Set B.Leaf := {ℓ | ℓ ∈ St ∧ c * w ≤ B.μ.real {ℓ' | B.walk ℓ' = B.walk ℓ}}
  have hSt := B.encard_walks_le (m := m) (r := r) ha hanti
  have hStc : ∀ {ℓ ℓ'}, B.walk ℓ = B.walk ℓ' → ℓ ∈ St → ℓ' ∈ St := fun h hs =>
    ⟨B.short_congr h hs.1, (B.walk_eq h).1 ▸ hs.2⟩
  refine ⟨R, ⟨?_, ?_, fun ℓ (hℓ : ℓ ∈ R) => hℓ.2, fun ℓ (hℓ : ℓ ∈ R) n hn => B.allowed_short hanti hℓ.1.1 hn,
    fun ℓ (hℓ : ℓ ∈ R) => hℓ.1.2, fun ℓ (hℓ : ℓ ∈ R) => ?_⟩, ?_⟩
  · exact (encard_le_encard (image_mono fun ℓ (hℓ : ℓ ∈ R) => hℓ.1)).trans hSt
  · intro ℓ hℓ ℓ' h; exact ⟨hStc h.symm hℓ.1, by rw [h]; exact hℓ.2⟩
  · have hs := B.slen_pos ℓ
    obtain ⟨α, hα, -⟩ := B.allowed_short hanti hℓ.1.1 (Nat.sub_lt hs one_pos)
    obtain ⟨Y, hY, -⟩ := B.proj_tgt _ α hα
    obtain ⟨i, rfl⟩ := E.ends ℓ Y hY
    exact ⟨i, hY⟩
  · -- the leaves with many segments
    have h1 : B.μ.real {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} ≤ η * (p * w) := by
      have h2 := B.mass_many_le E.test_metric (m := m) (r := r) ha hanti
      have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h3
      change (r:ℝ) ^ 2 * B.μ.real _ ≤ _ at h3
      have h4 : κ * (C1 D m (a m) * p * (2 * w + 3)) ≤ (r:ℝ) ^ 2 * (η * (p * w)) := by
        have h5 : 6 * (C1 D m (a m) : ℝ) ≤ r * η := by
          have := (div_le_iff₀ hη).1 (le_trans (by linarith : 6 * (C1 D m (a m) : ℝ) / η ≤ _) hrη)
          exact this
        have h6 : κ * (2 * w + 3) ≤ 6 * w := by nlinarith
        have h7 : (r:ℝ) ≤ r ^ 2 := by nlinarith
        calc _ = (κ * (2 * w + 3)) * (C1 D m (a m) * p) := by ring
          _ ≤ (6 * w) * (C1 D m (a m) * p) := by gcongr
          _ = (6 * C1 D m (a m)) * (p * w) := by ring
          _ ≤ (r * η) * (p * w) := by gcongr
          _ ≤ (r ^ 2 * η) * (p * w) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left (h3.trans h4) (by positivity)
    -- the walks of small mass
    have h2 : B.μ.real (St \ R) ≤ η * (p * w) := by
      obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hSt
      have hsub : St \ R ⊆ ⋃ σ ∈ hfin.toFinset.filter fun σ => B.μ.real {ℓ | B.walk ℓ = σ} ≤ c * w,
          {ℓ | B.walk ℓ = σ} := by
        rintro ℓ ⟨h3, h4⟩
        refine mem_iUnion₂.2 ⟨B.walk ℓ, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨ℓ, h3, rfl⟩, ?_⟩, rfl⟩
        by_contra h5; exact h4 ⟨h3, (not_le.1 h5).le⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ (c * w) fun σ hσ => (Finset.mem_filter.1 hσ).2).trans ?_
      have h3 : ((hfin.toFinset.filter fun σ => B.μ.real {ℓ | B.walk ℓ = σ} ≤ c * w).card : ℝ) ≤
          Cw D r (a m) * p := by
        have := (Finset.card_filter_le hfin.toFinset fun σ => B.μ.real {ℓ | B.walk ℓ = σ} ≤ c * w).trans
          ((Set.ncard_eq_toFinset_card _ hfin).symm.le.trans hcard)
        exact_mod_cast this
      rw [nsmul_eq_mul]
      calc _ ≤ (Cw D r (a m) * p) * (c * w) := by gcongr
        _ = _ := by simp only [c]; field_simp
    have h3 := B.mass_rejected_le' hm hCerr ha hanti hcut
    have h4 := C.mass_long_le hm ha hanti
    have h5 : 4 * κ * D * (p * w) / m ≤ η * (p * w) := by
      rw [div_le_iff₀ hm0]
      have h6 : 5 * (D:ℝ) ≤ m * η := (div_le_iff₀ hη).1 hmη
      have h7 : 4 * κ * D ≤ η * m := by nlinarith
      calc _ ≤ (η * m) * (p * w) := by gcongr
        _ = _ := by ring
    have h6 : B.μ.real univ ≤ B.μ.real (B.Rejected m a) + B.μ.real (B.Long m a) +
        B.μ.real {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} + B.μ.real (St \ R) + B.μ.real R := by
      have hcov : (univ : Set B.Leaf) ⊆ (((B.Rejected m a ∪ B.Long m a) ∪
          {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ}) ∪ (St \ R)) ∪ R := by
        intro ℓ _
        by_cases e1 : ℓ ∈ B.Rejected m a
        · exact Or.inl (Or.inl (Or.inl (Or.inl e1)))
        by_cases e2 : ℓ ∈ B.Reaches m
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e1, e2⟩)))
        rcases Nat.lt_or_ge r (B.slen ℓ) with e3 | e3
        · exact Or.inl (Or.inl (Or.inr ⟨⟨e1, e2⟩, e3⟩))
        by_cases e4 : ℓ ∈ R
        · exact Or.inr e4
        · exact Or.inl (Or.inr ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩)
      refine (measureReal_mono hcov (measure_ne_top _ _)).trans ?_
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measureReal_union_le _ _
    have h7 := E.mass_ge
    have h8 := B.toArcs.horiz_ge hd₀ E.hlw
    have h9 : C310 D τ T m (a m) * p ≤ C310 D τ T m (a m) * (p + Wout) := by gcongr; linarith
    have h10 : Cerr * p / 2 + Wout / 2 + 1 ≤ (Cerr + 2) * (p + Wout) := by
      nlinarith [mul_nonneg hCerr hW, mul_nonneg hCerr (by linarith : (0:ℝ) ≤ p)]
    have h11 : (K₀ + C310 D τ T m (a m) + Cerr + 2) * (p + Wout) = K₀ * (p + Wout) +
        C310 D τ T m (a m) * (p + Wout) + (Cerr + 2) * (p + Wout) := by ring
    rw [h11]; linarith


end GeneralMultibrot.PrimitiveWalkLossFull
