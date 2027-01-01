/-
SPDX-License-Identifier: Apache-2.0.
Finite circular access model for the marked primitive proof.
The fine sectors are the actual ordered sheets of a degree-e circle map;
old cuts are a subset of its pulled-back cut set. Collapsing fine to old
sectors is constructed by the cyclic preceding-cut operation, not assumed
surjective. Exact fine lift counts, old valence, and two-cycle exhaustion
are proved separately from the geometric curve-lifting construction.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Set Function
open scoped Classical

namespace GeneralMultibrot.PrimitiveSectorCounts

noncomputable section

/-! ## The degree-e ordered circle cover -/

/-- A fine-sector index has target-sector residue modulo b. -/
def targetSector {e b : ℕ} (hb : 0 < b) (k : Fin (e*b)) : Fin b :=
  ⟨k.val % b, Nat.mod_lt k.val hb⟩

/-- The sheet of a fine sector is its quotient by b. -/
def sheetIndex {e b : ℕ} (hb : 0 < b) (k : Fin (e*b)) : Fin e :=
  ⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr k.isLt⟩

/-- These are exactly the e lifts of target sector j. -/
def liftIndex {e b : ℕ} (j : Fin b) (k : Fin e) : Fin (e*b) :=
  ⟨j.val+b*k.val, by
    have h := Nat.mul_le_mul_left b (show k.val+1 ≤ e from k.isLt)
    rw [Nat.mul_succ, Nat.mul_comm b e] at h
    omega⟩

@[simp] theorem targetSector_liftIndex {e b : ℕ} (hb : 0 < b) (j : Fin b) (k : Fin e) :
    targetSector hb (liftIndex j k) = j := by
  apply Fin.ext
  change (j.val+b*k.val)%b = j.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem sheetIndex_liftIndex {e b : ℕ} (hb : 0 < b) (j : Fin b) (k : Fin e) :
    sheetIndex hb (liftIndex j k) = k := by
  apply Fin.ext
  change (j.val+b*k.val)/b = k.val
  rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt j.isLt,zero_add]

@[simp] theorem liftIndex_target_sheet {e b : ℕ} (hb : 0 < b) (k : Fin (e*b)) :
    liftIndex (targetSector hb k) (sheetIndex hb k) = k := by
  apply Fin.ext
  exact Nat.mod_add_div k.val b

/-- Actual fine lifts of a marked sector form a type equivalent to Fin e. -/
def fineLiftEquiv {e b : ℕ} (hb : 0 < b) (j : Fin b) :
    Fin e ≃ {k : Fin (e*b) // targetSector hb k = j} where
  toFun k := ⟨liftIndex j k,targetSector_liftIndex hb j k⟩
  invFun k := sheetIndex hb k.val
  left_inv k := sheetIndex_liftIndex hb j k
  right_inv k := by
    apply Subtype.ext
    have h := liftIndex_target_sheet hb k.val
    rwa [k.property] at h

theorem exact_fine_lift_count {e b : ℕ} (hb : 0 < b) (j : Fin b) :
    Nat.card {k : Fin (e*b) // targetSector hb k = j} = e := by
  rw [← Nat.card_congr (fineLiftEquiv hb j), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Given actual increasing cut angles in [0,1), the indexed preimage
cut angles for multiplication by e. No uniform angular spacing is
assumed in the target. -/
def preimageAngle {e b : ℕ} (hb : 0 < b) (t : Fin b → ℝ) (k : Fin (e*b)) : ℝ :=
  (t (targetSector hb k) + (sheetIndex hb k).val) / e

theorem preimageAngle_exact {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (k : Fin (e*b)) :
    (e:ℝ)*preimageAngle hb t k =
      t (targetSector hb k) + (sheetIndex hb k).val := by
  have he' : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  unfold preimageAngle
  rw [← mul_div_assoc, mul_comm (e:ℝ), mul_div_cancel_right₀ _ he']

theorem preimageAngle_mem_unit {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (ht : ∀ j, t j ∈ Ico 0 1) (k : Fin (e*b)) :
    preimageAngle hb t k ∈ Ico 0 1 := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have htarget := ht (targetSector hb k)
  have hsheet : ((sheetIndex hb k).val:ℝ) + 1 ≤ (e:ℝ) := by
    exact_mod_cast (show (sheetIndex hb k).val + 1 ≤ e from (sheetIndex hb k).isLt)
  refine ⟨div_nonneg (add_nonneg htarget.1 (Nat.cast_nonneg _)) he'.le, ?_⟩
  unfold preimageAngle
  apply (div_lt_iff₀ he').mpr
  linarith [htarget.2]

/-- Increasing target cut angles produce increasing preimage cut angles
in the fine-sector indexing. Thus the modulo/quotient decomposition
does respect actual circular order inside a fundamental interval. -/
theorem preimageAngle_strictMono {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (ht : ∀ j, t j ∈ Ico 0 1) (hmono : StrictMono t) :
    StrictMono (preimageAngle (e:=e) hb t) := by
  intro k l hkl
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hq : (sheetIndex hb k).val ≤ (sheetIndex hb l).val :=
    Nat.div_le_div_right (show k.val ≤ l.val from hkl.le)
  have hkn : (targetSector hb k).val + b*(sheetIndex hb k).val = k.val :=
    Nat.mod_add_div _ _
  have hln : (targetSector hb l).val + b*(sheetIndex hb l).val = l.val :=
    Nat.mod_add_div _ _
  unfold preimageAngle
  apply (div_lt_div_iff_of_pos_right he').2
  rcases eq_or_lt_of_le hq with hs | hs
  · have hdiff : (targetSector hb k).val < (targetSector hb l).val := by
      rw [hs] at hkn
      omega
    exact add_lt_add_of_lt_of_le (hmono hdiff) (by exact_mod_cast hs.le)
  · have hdiff : ((sheetIndex hb k).val:ℝ)+1 ≤ ((sheetIndex hb l).val:ℝ) := by
      exact_mod_cast (show (sheetIndex hb k).val + 1 ≤ (sheetIndex hb l).val from hs)
    have hk := ht (targetSector hb k)
    have hl := ht (targetSector hb l)
    linarith [hk.2,hl.1]

/-- Right endpoint of the marked sector, with the last one ending at
the upper end of the fundamental interval. When the first cut is 0 this
is the full circular sector partition. -/
def cutUpper {b : ℕ} (t : Fin b → ℝ) (j : Fin b) : ℝ :=
  if h : j.val+1 < b then t ⟨j.val+1,h⟩ else 1

def openSector {b : ℕ} (t : Fin b → ℝ) (j : Fin b) : Set ℝ :=
  Ioo (t j) (cutUpper t j)

theorem openSector_nonempty {b : ℕ} (t : Fin b → ℝ) (ht : ∀ j, t j ∈ Ico 0 1)
    (hmono : StrictMono t) (j : Fin b) :
    (openSector t j).Nonempty := by
  apply nonempty_Ioo.mpr
  unfold cutUpper
  split
  · exact hmono (by change j.val < j.val+1; omega)
  · exact (ht j).2

/-- The angle of fine lift (j,k) is the actual affine inverse branch
of the degree-e circle map. -/
theorem preimageAngle_liftIndex {e b : ℕ} (hb : 0 < b) (t : Fin b → ℝ)
    (j : Fin b) (k : Fin e) :
    preimageAngle hb t (liftIndex j k) = (t j + k.val)/e := by
  simp [preimageAngle]

/-- No other real preimage cuts in [0,1) are missed by the fine indexing.
The integer sheet difference is forced into 0,…,e−1 by the true
angle inequalities. -/
theorem actual_preimage_cut_iff {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (ht : ∀ j, t j ∈ Ico 0 1)
    {θ : ℝ} (hθ : θ ∈ Ico 0 1) :
    (∃ j : Fin b, ∃ m : ℤ, (e:ℝ)*θ = t j + m) ↔
      ∃ k : Fin (e*b), θ = preimageAngle hb t k := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  constructor
  · rintro ⟨j,m,hm⟩
    have h0 : 0 ≤ (e:ℝ)*θ := mul_nonneg he'.le hθ.1
    have hlt : (e:ℝ)*θ < e := by
      calc
        (e:ℝ)*θ < (e:ℝ)*1 := mul_lt_mul_of_pos_left hθ.2 he'
        _ = e := by simp
    have hm0 : 0 ≤ m := by
      by_contra hn
      have hneg : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 from by omega)
      linarith [(ht j).2]
    have hm1 : m < (e:ℤ) := by
      by_contra hn
      have hge : (e:ℝ) ≤ (m:ℝ) := by
        exact_mod_cast (show (e:ℤ) ≤ m from le_of_not_gt hn)
      linarith [(ht j).1]
    have hme : m.toNat < e := by omega
    let k : Fin e := ⟨m.toNat,hme⟩
    refine ⟨liftIndex j k,?_⟩
    rw [preimageAngle_liftIndex hb]
    apply (eq_div_iff (show (e:ℝ) ≠ 0 from he'.ne')).mpr
    have hmcast : (k.val:ℝ) = (m:ℝ) := by
      change (m.toNat:ℝ) = (m:ℝ)
      exact_mod_cast (Int.toNat_of_nonneg hm0)
    rw [hmcast,mul_comm]
    exact hm
  · rintro ⟨k,rfl⟩
    refine ⟨targetSector hb k, ((sheetIndex hb k).val:ℤ),?_⟩
    simpa using preimageAngle_exact he hb t k

/-- The right endpoint of every fine sector is the same sheet's
affine inverse image of the right endpoint of its target sector.
The proof explicitly handles both kinds of wrap-around. -/
theorem cutUpper_preimageAngle {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (h0 : t ⟨0,hb⟩ = 0) (j : Fin b) (k : Fin e) :
    cutUpper (preimageAngle hb t) (liftIndex j k) = (cutUpper t j + k.val)/e := by
  by_cases hj : j.val+1 < b
  · let j' : Fin b := ⟨j.val+1,hj⟩
    have heq : (liftIndex j k).val+1 = (liftIndex j' k).val := by
      change (j.val+b*k.val)+1 = (j.val+1)+b*k.val
      omega
    have hl : (liftIndex j k).val+1 < e*b := heq.symm ▸ (liftIndex j' k).isLt
    unfold cutUpper
    rw [dite_eq_left hl,dite_eq_left hj]
    have hix : (⟨(liftIndex j k).val+1,hl⟩ : Fin (e*b)) = liftIndex j' k := Fin.ext heq
    rw [hix,preimageAngle_liftIndex hb]
  · have hjb : j.val+1 = b := by omega
    by_cases hk : k.val+1 < e
    · let j0 : Fin b := ⟨0,hb⟩
      let k' : Fin e := ⟨k.val+1,hk⟩
      have heq : (liftIndex j k).val + 1 = (liftIndex j0 k').val := by
        change j.val+b*k.val+1 = 0+b*(k.val+1)
        rw [Nat.mul_succ]
        omega
      have hl : (liftIndex j k).val+1 < e*b := heq.symm ▸ (liftIndex j0 k').isLt
      unfold cutUpper
      rw [dite_eq_left hl,dite_eq_right hj]
      have hix : (⟨(liftIndex j k).val+1,hl⟩ : Fin (e*b)) = liftIndex j0 k' := Fin.ext heq
      rw [hix,preimageAngle_liftIndex hb]
      change (t ⟨0,hb⟩ + ((k.val+1:ℕ):ℝ))/e = (1+(k.val:ℝ))/e
      rw [h0,zero_add,Nat.cast_succ,add_comm]
    · have hke : k.val+1 = e := by omega
      have hl : ¬(liftIndex j k).val+1 < e*b := by
        change ¬j.val+b*k.val+1 < e*b
        have hm : b*(k.val+1) = b*e := congrArg (b*·) hke
        rw [Nat.mul_succ,Nat.mul_comm b e] at hm
        omega
      unfold cutUpper
      rw [dite_eq_right hl,dite_eq_right hj]
      have he' : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
      have heq : 1+(k.val:ℝ) = e := by exact_mod_cast (show 1+k.val = e by omega)
      rw [heq,div_self he']

/-- Actual angular open intervals map onto their target interval by
multiplying the angle by e and removing its integer sheet. This proves
that the exact combinatorial fine lifts above are genuine sectors of
the degree-e affine circle model. -/
theorem fine_sector_image_eq {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (t : Fin b → ℝ) (h0 : t ⟨0,hb⟩ = 0) (j : Fin b) (k : Fin e) :
    (fun θ : ℝ => (e:ℝ)*θ-k.val) '' openSector (preimageAngle hb t) (liftIndex j k) =
      openSector t j := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  unfold openSector
  rw [preimageAngle_liftIndex hb,cutUpper_preimageAngle he hb t h0]
  ext y
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    have hlow := (div_lt_iff₀ he').mp hθ.1
    have hupp := (lt_div_iff₀ he').mp hθ.2
    exact ⟨by linarith [mul_comm (e:ℝ) θ],by linarith [mul_comm (e:ℝ) θ]⟩
  · intro hy
    refine ⟨(y+(k.val:ℝ))/e,⟨?_,?_⟩,?_⟩
    · exact (div_lt_div_iff_of_pos_right he').mpr (by linarith [hy.1])
    · exact (div_lt_div_iff_of_pos_right he').mpr (by linarith [hy.2])
    · change (e:ℝ)*((y+(k.val:ℝ))/e) - (k.val:ℝ) = y
      rw [← mul_div_assoc,mul_comm (e:ℝ),mul_div_cancel_right₀ _ he'.ne',add_sub_cancel_right]

/-! ## Collapse from preimage fine intervals to original sectors -/

/-- Preceding retained cut in cyclic order, with wrap-around at the
first cut. The old cuts are an actual subset of the ordered fine cuts. -/
def precedingCut {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty) (j : Fin N) :
    {k : Fin N // k ∈ C} :=
  if h : (C.filter (fun k => k ≤ j)).Nonempty then
    ⟨(C.filter (fun k => k ≤ j)).max' h,
      (Finset.mem_filter.mp (Finset.max'_mem _ h)).1⟩
  else ⟨C.max' hC, Finset.max'_mem _ hC⟩

/-- A retained cut begins its own old sector. This yields surjectivity
of collapse, regardless of how many other cuts subdivide it. -/
theorem precedingCut_fixed {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty)
    {j : Fin N} (hj : j ∈ C) :
    precedingCut C hC j = ⟨j,hj⟩ := by
  let Cj := C.filter (fun k => k ≤ j)
  have hj' : j ∈ Cj := Finset.mem_filter.mpr ⟨hj,le_rfl⟩
  have hn : Cj.Nonempty := ⟨j,hj'⟩
  unfold precedingCut
  rw [dite_eq_left hn]
  apply Subtype.ext
  change Cj.max' hn = j
  exact le_antisymm (Finset.max'_le Cj hn j (fun x hx => (Finset.mem_filter.mp hx).2))
    (Finset.le_max' Cj j hj')

theorem precedingCut_surjective {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty) :
    Surjective (precedingCut C hC) := by
  rintro ⟨j,hj⟩
  exact ⟨j, precedingCut_fixed C hC hj⟩

/-- An angle in a genuine fine open interval encounters exactly the
retained cuts indexed at or before that fine sector. Thus sorting the
actual cuts and cyclic preceding-index collapse are the same operation. -/
theorem retained_cuts_before_angle {N : ℕ}
    (t : Fin N → ℝ) (hmono : StrictMono t) (C : Finset (Fin N))
    (j : Fin N) {θ : ℝ} (hθ : θ ∈ openSector t j) :
    C.filter (fun k => t k ≤ θ) = C.filter (fun k => k ≤ j) := by
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hC,hk⟩
    refine ⟨hC,?_⟩
    by_contra hne
    have hjk : j.val < k.val := lt_of_not_ge hne
    have hjNext : j.val+1 < N := lt_of_le_of_lt hjk k.isLt
    have hupper := hθ.2
    unfold cutUpper at hupper
    rw [dite_eq_left hjNext] at hupper
    have hle : (⟨j.val+1,hjNext⟩ : Fin N) ≤ k := by change j.val+1 ≤ k.val; omega
    exact (not_lt_of_ge hk) (hupper.trans_le (hmono.monotone hle))
  · rintro ⟨hC,hkj⟩
    exact ⟨hC,(hmono.monotone hkj).trans hθ.1.le⟩

/-- The actual preceding marked cut of a representative angle (taking
the last cut if the angle lies before the first). -/
def precedingAngleCut {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty)
    (t : Fin N → ℝ) (θ : ℝ) : {k : Fin N // k ∈ C} :=
  if h : (C.filter (fun k => t k ≤ θ)).Nonempty then
    ⟨(C.filter (fun k => t k ≤ θ)).max' h,
      (Finset.mem_filter.mp (Finset.max'_mem _ h)).1⟩
  else ⟨C.max' hC, Finset.max'_mem _ hC⟩

/-- Old-sector labels remain constant across the whole fine interval:
their literal angular predecessor agrees with the combinatorial cut
collapse, including wrap around the first retained cut. -/
theorem precedingAngleCut_eq {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty)
    (t : Fin N → ℝ) (hmono : StrictMono t) (j : Fin N) {θ : ℝ}
    (hθ : θ ∈ openSector t j) :
    precedingAngleCut C hC t θ = precedingCut C hC j := by
  have hfilter := retained_cuts_before_angle t hmono C j hθ
  unfold precedingAngleCut precedingCut
  apply Subtype.ext
  by_cases hn : (C.filter (fun k => k ≤ j)).Nonempty
  · have hn' : (C.filter (fun k => t k ≤ θ)).Nonempty := hfilter.symm ▸ hn
    rw [dite_eq_left hn',dite_eq_left hn]
    change (C.filter (fun k => t k ≤ θ)).max' hn' = (C.filter (fun k => k ≤ j)).max' hn
    have h1 := Finset.max'_mem (C.filter (fun k => t k ≤ θ)) hn'
    have h2 := Finset.max'_mem (C.filter (fun k => k ≤ j)) hn
    have h1' : (C.filter (fun k => t k ≤ θ)).max' hn' ∈ C.filter (fun k => k ≤ j) :=
      hfilter ▸ h1
    have h2' : (C.filter (fun k => k ≤ j)).max' hn ∈ C.filter (fun k => t k ≤ θ) :=
      hfilter.symm ▸ h2
    exact le_antisymm (Finset.le_max' _ _ h1') (Finset.le_max' _ _ h2')
  · have hn' : ¬(C.filter (fun k => t k ≤ θ)).Nonempty := by rwa [hfilter]
    rw [dite_eq_right hn',dite_eq_right hn]

/-- Count of the old sectors is no more than the number of refined
sectors, by the genuine cut-collapse surjection. -/
theorem cut_count_le {N : ℕ} (C : Finset (Fin N)) (hC : C.Nonempty) :
    C.card ≤ N := by
  have h := Nat.card_le_card_of_surjective (precedingCut C hC) (precedingCut_surjective C hC)
  simpa [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin] using h


/-! ## Marked period-p circle model -/

/-- Critical phase has local degree d, every other phase degree one. -/
def localDegree {p : ℕ} (d : ℕ) (i : ZMod p) : ℕ := if i = 0 then d else 1

theorem localDegree_pos {p d : ℕ} (hd : 0 < d) (i : ZMod p) :
    0 < localDegree d i := by
  unfold localDegree
  split <;> omega

/-- At each phase, old cuts are embedded among the cyclically ordered
fine cuts pulled back from the next phase. Their labels, which count
the old sectors, may be arbitrary. Exact fine lifts and old collapse
are both constructed using the preceding independent theorems. -/
structure MarkedSectors (p d : ℕ) where
  b : ZMod p → ℕ
  b_pos : ∀ i, 0 < b i
  oldCuts : ∀ i : ZMod p, Finset (Fin (localDegree d i * b (i+1)))
  oldNonempty : ∀ i, (oldCuts i).Nonempty
  label : ∀ i, {j : Fin (localDegree d i * b (i+1)) // j ∈ oldCuts i} ≃ Fin (b i)

namespace MarkedSectors
variable {p d : ℕ} (M : MarkedSectors p d)

/-- The old sector of a fine lift is its preceding retained cut,
converted to the phase's label. -/
def collapse (i : ZMod p) (k : Fin (localDegree d i * M.b (i+1))) : Fin (M.b i) :=
  M.label i (precedingCut (M.oldCuts i) (M.oldNonempty i) k)

theorem collapse_surjective (i : ZMod p) : Surjective (M.collapse i) := by
  intro x
  let c := (M.label i).symm x
  obtain ⟨k,hk⟩ := precedingCut_surjective (M.oldCuts i) (M.oldNonempty i) c
  exact ⟨k,by unfold collapse; rw [hk]; exact (M.label i).apply_symm_apply x⟩

/-- The literal finite-sector backward lifting relation: a fine sector
projects to target y and collapses into old predecessor sector x. -/
def Lifts (i : ZMod p) (y : Fin (M.b (i+1))) (x : Fin (M.b i)) : Prop :=
  ∃ k : Fin (localDegree d i * M.b (i+1)),
    targetSector (M.b_pos (i+1)) k = y ∧ M.collapse i k = x

theorem lift_exists (hd : 0 < d) (i : ZMod p) (y : Fin (M.b (i+1))) :
    ∃ x, M.Lifts i y x := by
  let k := liftIndex y (⟨0,localDegree_pos hd i⟩ : Fin (localDegree d i))
  exact ⟨M.collapse i k,k,targetSector_liftIndex (M.b_pos (i+1)) _ _,rfl⟩

/-- Every old sector is hit by some fine lift. This is the geometric
subdivision-collapse mechanism, not an assumed backward-surjectivity. -/
theorem every_old_sector_hit (i : ZMod p) (x : Fin (M.b i)) :
    ∃ y, M.Lifts i y x := by
  obtain ⟨k,hk⟩ := M.collapse_surjective i x
  exact ⟨targetSector (M.b_pos (i+1)) k,k,rfl,hk⟩

/-- Old lifts may coalesce after the finer cuts are removed. The actual
old-sector lift count is therefore at most e, while the fine count is
exactly e. -/
theorem old_lift_count_le (i : ZMod p) (y : Fin (M.b (i+1))) :
    Nat.card {x : Fin (M.b i) // M.Lifts i y x} ≤ localDegree d i := by
  let F := {k : Fin (localDegree d i * M.b (i+1)) //
    targetSector (M.b_pos (i+1)) k = y}
  let f : F → {x : Fin (M.b i) // M.Lifts i y x} :=
    fun k => ⟨M.collapse i k.val, k.val,k.property,rfl⟩
  have hs : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨k,hky,hkx⟩ := hx
    exact ⟨⟨k,hky⟩,Subtype.ext hkx⟩
  have h := Nat.card_le_card_of_surjective f hs
  exact h.trans (le_of_eq (exact_fine_lift_count (M.b_pos (i+1)) y))

/-- The valence comparison b_i ≤ e_i b_{i+1}, using only the genuine
finite ordered-cut collapse rather than a postulated scalar inequality. -/
theorem valence_step (i : ZMod p) : M.b i ≤ localDegree d i * M.b (i+1) := by
  have h := Nat.card_le_card_of_surjective (M.collapse i) (M.collapse_surjective i)
  simpa [Nat.card_eq_fintype_card,Fintype.card_fin] using h

theorem valence_noncritical {i : ZMod p} (hi : i ≠ 0) :
    M.b i ≤ M.b (i+1) := by
  simpa [localDegree,hi] using M.valence_step i

theorem valence_critical : M.b 0 ≤ d*M.b 1 := by
  simpa [localDegree] using M.valence_step 0

section Valence
variable [NeZero p]

omit [NeZero p] in
/-- All positive integral indices <p correspond to noncritical
phases. Hence the valences are monotone along 1,2,…,p≡0. -/
theorem valence_chain {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ p) :
    M.b (m : ZMod p) ≤ M.b (n : ZMod p) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n+1
    · simp [h]
    · have hmn' : m ≤ n := by omega
      have hprev := ih hmn' (by omega)
      have hnpos : 0 < n := by omega
      have hnlt : n < p := by omega
      have hnc : (n : ZMod p) ≠ 0 := by
        intro h0
        exact hnpos.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n p).mp h0) hnlt)
      have hs := M.valence_noncritical hnc
      rw [Nat.cast_succ]
      exact hprev.trans hs

/-- Each phase lies between valence at 1 and the critical valence at 0,
including when the leaf phase itself is 0. -/
theorem valence_between (i : ZMod p) :
    M.b 1 ≤ M.b i ∧ M.b i ≤ M.b 0 := by
  by_cases hi : i = 0
  · subst i
    have h := M.valence_chain (m:=1) (n:=p) le_rfl (NeZero.pos p) le_rfl
    exact ⟨by simpa using h,le_rfl⟩
  · have hiv : 0 < i.val := by
      by_contra h
      have he : i.val = 0 := by omega
      exact hi (by rw [← ZMod.natCast_zmod_val i,he,Nat.cast_zero])
    have h1 := M.valence_chain (m:=1) (n:=i.val) le_rfl (by omega) i.val_lt.le
    have h2 := M.valence_chain (m:=i.val) (n:=p) (by omega) i.val_lt.le le_rfl
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- A single leaf phase forces the phase-1 count exactly one and all
valences at most d, independently of p. -/
theorem singleton_phase_one_and_uniform_valence (hleaf : ∃ j : ZMod p, M.b j = 1) :
    M.b 1 = 1 ∧ ∀ i : ZMod p, 1 ≤ M.b i ∧ M.b i ≤ d := by
  obtain ⟨j,hj⟩ := hleaf
  have hlow := (M.valence_between j).1
  rw [hj] at hlow
  have h1 : M.b 1 = 1 := le_antisymm hlow (M.b_pos 1)
  have h0 := M.valence_critical
  rw [h1,mul_one] at h0
  exact ⟨h1,fun i => ⟨M.b_pos i,(M.valence_between i).2.trans h0⟩⟩

end Valence

/-! ## Exhaustion of all generations -/

/-- Global access is an actual phase together with its old sector label. -/
def Access := Σ i : ZMod p, Fin (M.b i)

def fullPhase (i : ZMod p) : Set M.Access := {x | x.1 = i}

/-- One genuine backward lift, from next phase to predecessor. -/
def Step (s t : M.Access) : Prop :=
  ∃ (i : ZMod p) (y : Fin (M.b (i+1))) (x : Fin (M.b i)),
    s = ⟨i+1,y⟩ ∧ t = ⟨i,x⟩ ∧ M.Lifts i y x

def backward (S : Set M.Access) : Set M.Access := {t | ∃ s ∈ S, M.Step s t}

theorem backward_mono : Monotone M.backward := by
  intro S T hST x hx
  obtain ⟨s,hs,hstep⟩ := hx
  exact ⟨s,hST hs,hstep⟩

/-- Every predecessor old sector is reached from a full next phase;
every such lift stays in that predecessor phase. -/
theorem backward_fullPhase (i : ZMod p) :
    M.backward (M.fullPhase (i+1)) = M.fullPhase i := by
  ext t
  constructor
  · rintro ⟨s,hs,i',y,x,rfl,rfl,_⟩
    change i'+1 = i+1 at hs
    exact add_right_cancel hs
  · rcases t with ⟨j,x⟩
    intro hj
    change j = i at hj
    subst j
    obtain ⟨y,hy⟩ := M.every_old_sector_hit i x
    exact ⟨⟨i+1,y⟩,rfl,i,y,x,rfl,rfl,hy⟩

theorem backward_nonempty (hd : 0 < d) {S : Set M.Access} (hS : S.Nonempty) :
    (M.backward S).Nonempty := by
  obtain ⟨⟨i,y⟩,hs⟩ := hS
  obtain ⟨j,hj⟩ : ∃ j : ZMod p, j+1 = i := ⟨i-1,sub_add_cancel _ _⟩
  subst i
  obtain ⟨x,hx⟩ := M.lift_exists hd j y
  exact ⟨⟨j,x⟩,⟨j+1,y⟩,hs,j,y,x,rfl,rfl,hx⟩

/-- n-step successive backward generation, allowing all old lifts. -/
def generation (s : M.Access) : ℕ → Set M.Access
  | 0 => {s}
  | n+1 => M.backward (generation s n)

theorem generation_nonempty (hd : 0 < d) (s : M.Access) (n : ℕ) :
    (M.generation s n).Nonempty := by
  induction n with
  | zero => exact singleton_nonempty _
  | succ n ih => exact M.backward_nonempty hd ih

theorem phase_pred_succ (i : ZMod p) (n : ℕ) :
    (i-((n+1:ℕ):ZMod p))+1 = i-(n:ZMod p) := by
  rw [Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel]

/-- At generation n every point has its literal cyclic backward phase. -/
theorem generation_subset_phase (s : M.Access) (n : ℕ) :
    M.generation s n ⊆ M.fullPhase (s.1-(n:ZMod p)) := by
  induction n with
  | zero =>
    intro t ht
    obtain rfl := mem_singleton_iff.mp ht
    simp [fullPhase]
  | succ n ih =>
    calc
      M.generation s (n+1) ⊆ M.backward (M.fullPhase (s.1-(n:ZMod p))) :=
        M.backward_mono ih
      _ = M.fullPhase (s.1-((n+1:ℕ):ZMod p)) := by
        rw [← phase_pred_succ s.1 n, M.backward_fullPhase]

/-- Once one entire phase has been reached, the complete predecessor
phases appear successively, with no extra assumption of exhaustion. -/
theorem generation_add_of_fullPhase {s : M.Access} {n : ℕ} {i : ZMod p}
    (hfull : M.generation s n = M.fullPhase i) :
    ∀ k : ℕ, M.generation s (n+k) = M.fullPhase (i-(k:ZMod p)) := by
  intro k
  induction k with
  | zero => simpa using hfull
  | succ k ih =>
    calc
      M.generation s (n+(k+1)) = M.backward (M.generation s (n+k)) := rfl
      _ = M.backward (M.fullPhase (i-(k:ZMod p))) := by rw [ih]
      _ = M.fullPhase (i-((k+1:ℕ):ZMod p)) := by
        rw [← phase_pred_succ i k, M.backward_fullPhase]

/-- Valence one gives one actual old sector, so a nonempty subset of the
phase is the whole phase. -/
theorem fullPhase_subsingleton {i : ZMod p} (hb : M.b i = 1)
    {s t : M.Access} (hs : s ∈ M.fullPhase i) (ht : t ∈ M.fullPhase i) : s = t := by
  rcases s with ⟨j,x⟩
  rcases t with ⟨k,y⟩
  change j = i at hs
  change k = i at ht
  subst j
  subst k
  have hx := x.isLt
  have hy := y.isLt
  have he : x = y := Fin.ext (by omega)
  rw [he]

section Exhaust
variable [NeZero p]

/-- From any single starting access, at most p−1 steps reaches the
unique phase-1 sector; then at most p−1 more steps reaches any given
access, including all phases. This is the precise finite generation
exhaustion needed for the invariant horizontal-diagram argument. -/
theorem all_accesses_reached (hd : 0 < d) (hleaf : ∃ j : ZMod p, M.b j = 1)
    (s t : M.Access) :
    ∃ n ≤ 2*(p-1), t ∈ M.generation s n := by
  have h1 := (M.singleton_phase_one_and_uniform_valence hleaf).1
  let n := (s.1 - 1).val
  have hn : n < p := ZMod.val_lt _
  have hnphase : s.1-(n:ZMod p) = 1 := by
    change s.1-((s.1-1).val:ZMod p) = 1
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  have hsub := M.generation_subset_phase s n
  rw [hnphase] at hsub
  obtain ⟨u,hu⟩ := M.generation_nonempty hd s n
  have hfull : M.generation s n = M.fullPhase 1 := by
    refine Subset.antisymm hsub ?_
    intro v hv
    exact (M.fullPhase_subsingleton h1 (hsub hu) hv) ▸ hu
  let k := (1 - t.1).val
  have hk : k < p := ZMod.val_lt _
  have hkphase : (1:ZMod p)-(k:ZMod p) = t.1 := by
    change (1:ZMod p)-((1-t.1).val:ZMod p) = t.1
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  have hgen := M.generation_add_of_fullPhase hfull k
  rw [hkphase] at hgen
  exact ⟨n+k,by omega,by rw [hgen]; rfl⟩

/-- A nonempty set of accesses closed under actual backward lift
contains the complete set of sectors. No eventual exhaustion or
uniform valence is assumed as a hypothesis. -/
theorem nonempty_backwardInvariant_eq_univ (hd : 0 < d)
    (hleaf : ∃ j : ZMod p, M.b j = 1) (S : Set M.Access)
    (hS : S.Nonempty) (hback : M.backward S ⊆ S) :
    S = univ := by
  obtain ⟨s,hs⟩ := hS
  have hgen : ∀ n, M.generation s n ⊆ S := by
    intro n
    induction n with
    | zero => exact singleton_subset_iff.mpr hs
    | succ n ih => exact (M.backward_mono ih).trans hback
  refine Subset.antisymm (subset_univ _) ?_
  intro t _
  obtain ⟨n,_,ht⟩ := M.all_accesses_reached hd hleaf s t
  exact hgen n ht

/-! ## Leaf phases supplied by a genuine finite incidence tree -/

/-- In a finite contracted hull incidence tree, if every non-disk
vertex has degree at least two and phase valence equals the degree
of its marked disk vertex, a leaf phase exists. This is derived from
mathlib's actual tree-leaf theorem, not assumed from the desired conclusion. -/
theorem leaf_phase_of_incidence_tree {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (disk : ZMod p ↪ V)
    (hDegree : ∀ i : ZMod p, M.b i = G.degree (disk i))
    (hNoOtherLeaf : ∀ v : V, v ∉ range disk → 2 ≤ G.degree v) :
    ∃ i : ZMod p, M.b i = 1 := by
  obtain ⟨v,hv⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hvd : v ∈ range disk := by
    by_contra hn
    have h := hNoOtherLeaf v hn
    omega
  obtain ⟨i,rfl⟩ := hvd
  exact ⟨i,(hDegree i).trans hv⟩

/-- Width-marking application of the finite contracted incidence tree:
all phase counts are ≤d and each actual sector is reached within
2(p−1) backward generations from every individual sector. -/
theorem incidence_tree_uniform_valence_and_exhaustion {V : Type*}
    [Fintype V] [Nontrivial V]
    (hd : 0 < d) (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (disk : ZMod p ↪ V)
    (hDegree : ∀ i : ZMod p, M.b i = G.degree (disk i))
    (hNoOtherLeaf : ∀ v : V, v ∉ range disk → 2 ≤ G.degree v) :
    (M.b 1 = 1 ∧ ∀ i : ZMod p, 1 ≤ M.b i ∧ M.b i ≤ d) ∧
      ∀ s t : M.Access, ∃ n ≤ 2*(p-1), t ∈ M.generation s n := by
  have hleaf := M.leaf_phase_of_incidence_tree G hTree disk hDegree hNoOtherLeaf
  exact ⟨M.singleton_phase_one_and_uniform_valence hleaf, M.all_accesses_reached hd hleaf⟩

end Exhaust
end MarkedSectors

end
end GeneralMultibrot.PrimitiveSectorCounts
