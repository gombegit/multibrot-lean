/-
Private general-degree Multibrot.
Reference Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/SurfaceCoverW.lean §39, Apache-2.0. The actual first-hit count is
factored out of the quadratic dynamics and keeps the number q of
punctures per local disk and maximal local degree D explicit.
-/
module
public import GeneralMultibrot.RouteClassBound
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Set Filter Topology Function
open scoped Classical Finset
noncomputable section
namespace GeneralMultibrot.RouteOrder
open GeneralMultibrot.RouteFirstHits (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit)

/-- In a tower of p disjoint marked disks traversed cyclically, L*p
orbit steps contribute at most L punctures to any one disk. This is
unconditional on the polynomial degree and removes the total period
from the local rank bound. -/
theorem local_orbit_puncture_count (p L : ℕ) [NeZero p]
    (z : ℕ → ℂ) (W : ZMod p → Set ℂ)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hcyc : ∀ k < L*p, z (k+1) ∈ W ((k+1 : ℕ) : ZMod p))
    (i : ZMod p) :
    (((fun k : ℕ => z (k+1)) '' Iio (L*p)) ∩ W i).encard ≤ (L : ℕ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have e : ((fun k : ℕ => z (k+1)) '' Iio (L*p)) ∩ W i ⊆
      (fun k => z (k+1)) '' {k | k < L*p ∧ ((k+1 : ℕ) : ZMod p) = i} := by
    rintro _ ⟨⟨k,hk,rfl⟩,hW⟩
    refine ⟨k,⟨hk,?_⟩,rfl⟩
    by_contra hne
    exact disjoint_left.mp (hdis _ _ hne) (hcyc k hk) hW
  refine (encard_le_encard e).trans ((encard_image_le _ _).trans ?_)
  have h3 : InjOn (fun k : ℕ => k/p) {k | k < L*p ∧ ((k+1 : ℕ) : ZMod p) = i} := by
    rintro k ⟨-,h3⟩ k' ⟨-,h4⟩ h5
    have h6 : ((k : ℕ) : ZMod p) = k' := by
      have := h3.trans h4.symm
      push_cast at this
      exact add_right_cancel this
    have h7 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h6
    simp only at h5
    rw [← Nat.div_add_mod k p,← Nat.div_add_mod k' p,h5,h7]
  rw [← h3.encard_image]
  refine (encard_le_encard (t := (Finset.range L : Set ℕ)) ?_).trans
    (by rw [encard_coe_eq_coe_finsetCard,Finset.card_range])
  rintro _ ⟨k,⟨hk,-⟩,rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)))

/-- One common certified number for both types of actual marked classes. -/
def actualTraceClassBound (D q v e : ℕ) : ℕ :=
  (D+D+D*D*actualClassBound (D*q+1) v e) +
    (v*D+D+v*D*D*actualClassBound 0 0 e)

section
variable {X Isl Λ C : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {A : Arch X Isl} {Z : Sys A Λ} {B : Rim A}
  (W : Pas Z C) (hX : GeneralMultibrot.PlaneUniversalCover.PlaneCov X)

include hX in
/-- For a finite family of actual physical leaves with common start and
first-hit trace, all first-hit prefix and terminal parallel classes
obey the same explicit bound. The previously assumed abstract count
has been removed, and this holds for any local degree D and puncture
count q, independently of the total orbit period. -/
theorem trace_count_checked {m : ℕ} (I₀ : Isl) (h' : Fin m → Option Isl)
    (Q : Finset Λ) (V : Finset Isl) (Ed : Finset C) (D q : ℕ)
    (hcf : ∀ I, Finite (B.Cir I)) (hD : ∀ I ∈ V, Nat.card (B.Cir I) ≤ D)
    (hG : ∀ I ∈ V, Gen (D*q+1) (W.Q I))
    (hQ : ∀ ℓ ∈ Q, Z.Hits ℓ m ∧ (∀ I, Z.st ℓ ∉ A.intr I) ∧
      Z.v ℓ 0 = some I₀ ∧ (∀ j : Fin m, Z.v ℓ (Z.M ℓ (j+1)) = h' j) ∧
      met (Z.v ℓ) (Z.M ℓ m) ⊆ V ∧ ∀ n < Z.M ℓ m, W.cls ℓ n ∈ Ed)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    #(Q.image (Z.pcls B j)) ≤ actualTraceClassBound D q #V #Ed ∧
      #(Q.image (Z.lcls B j)) ≤ actualTraceClassBound D q #V #Ed := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨ℓ₀,hℓ₀⟩
  · simp
  have hH : ∀ ℓ ∈ Q, ∀ i ≤ m, Z.Hits ℓ i := fun ℓ hℓ i hi => (hQ ℓ hℓ).1.mono hi
  have hMm : ∀ ℓ ∈ Q, ∀ i ≤ m, Z.M ℓ i ≤ Z.M ℓ m := by
    intro ℓ hℓ i hi
    rcases hi.lt_or_eq with h | rfl
    · exact (GeneralMultibrot.RouteFirstHits.hit_lt_hit h (hH ℓ hℓ m le_rfl).ex).le
    · exact le_rfl
  have hVm : ∀ ℓ ∈ Q, ∀ n ≤ Z.M ℓ m, ∀ J, Z.v ℓ n = some J → J ∈ V :=
    fun ℓ hℓ n hn J he => (hQ ℓ hℓ).2.2.2.2.1 (mem_met.mpr ⟨n,hn,he⟩)
  have hhit : ∀ ℓ ∈ Q, ∀ i, 1 ≤ i → ∀ hi : i ≤ m,
      Z.v ℓ (Z.M ℓ i) = h' ⟨i-1,by omega⟩ := by
    intro ℓ hℓ i h hi
    have := (hQ ℓ hℓ).2.2.2.1 ⟨i-1,by omega⟩
    simp only [Nat.sub_add_cancel h] at this
    exact this
  obtain ⟨I,hI,-⟩ := hit_new hj (hH ℓ₀ hℓ₀ j hjm).ex
  replace hI : Z.v ℓ₀ (Z.M ℓ₀ j) = some I := hI
  have hI' : ∀ ℓ ∈ Q, Z.v ℓ (Z.M ℓ j) = some I :=
    fun ℓ hℓ => by rw [hhit ℓ hℓ j hj hjm,← hhit ℓ₀ hℓ₀ j hj hjm,hI]
  have hb : ∀ ℓ ∈ Q, Z.bef ℓ j = Z.bef ℓ₀ j := by
    intro ℓ hℓ
    ext J
    constructor
    · rintro ⟨i,i1,i2,i3⟩
      exact ⟨i,i1,i2,by rw [hhit ℓ₀ hℓ₀ i i1 (by omega),← hhit ℓ hℓ i i1 (by omega),i3]⟩
    · rintro ⟨i,i1,i2,i3⟩
      exact ⟨i,i1,i2,by rw [hhit ℓ hℓ i i1 (by omega),← hhit ℓ₀ hℓ₀ i i1 (by omega),i3]⟩
  have hbV : Z.bef ℓ₀ j ⊆ V := by
    rintro J ⟨i,i1,i2,i3⟩
    exact hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ i (by omega)) J i3
  have hEd : ∀ ℓ ∈ Q, ∀ n < Z.M ℓ j, W.cls ℓ n ∈ Ed :=
    fun ℓ hℓ n hn => (hQ ℓ hℓ).2.2.2.2.2 n (hn.trans_le (hMm ℓ hℓ j hjm))
  have hIV : I ∈ V := hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ j hjm) I hI
  have hI₀V : I₀ ∈ V := hVm ℓ₀ hℓ₀ 0 (Nat.zero_le _) I₀ (hQ ℓ₀ hℓ₀).2.2.1
  constructor
  · exact (topo_pre_checked W hX hj Q (R := I₀) (I := I)
      (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,(hQ ℓ hℓ).2.1,(hQ ℓ hℓ).2.2.1,hI' ℓ hℓ,hb ℓ hℓ⟩)
      (hcf _) (hcf _) (hD _ hI₀V) (hD _ hIV) hbV (fun J hJ => hG J (hbV hJ)) hEd).trans
      (Nat.le_add_right _ _)
  · exact (topo_term_checked W hX hj Q (I := I)
      (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,hI' ℓ hℓ,fun J hJ =>
        hVm ℓ hℓ _ ((Nat.sub_le _ _).trans (hMm ℓ hℓ j hjm)) J hJ⟩)
      hcf hD (hD _ hIV) hEd).trans (Nat.le_add_left _ _)

end
end GeneralMultibrot.RouteOrder
