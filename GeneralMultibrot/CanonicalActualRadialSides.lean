/-
Private general-degree Multibrot. Physical low-collar cuts on the
actual AF universal cover. Their complementary cells are actual
connected components, and each coherent ordinary side interval is
exactly the low-lift range of the corresponding cell. No LC needed.
The finite ordered radial cuts are prescribed physical marks; selection
of the particular dynamical gates is a separate input.
-/
module
public import GeneralMultibrot.CanonicalAnnularCutPartition
public import GeneralMultibrot.CanonicalPeripheralClassCount
public import GeneralMultibrot.CanonicalCoherentSideMarkers

@[expose] public section
open Set Filter Topology Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedLocalBranches (strip_open)

/-- A sufficiently low ordinary AF strip is a genuine cyclic annular
cover of its physical image (though the full universal AF cover can
have infinitely many other sheets over that image). -/
theorem actual_AF_low_annular_cover {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h : ℝ} (A : AF Y N P h) (hY : IsOpen Y) :
    ∃ ε>0,ε≤h∧∀ k,0<k→k≤ε→
      AnnularStripCover k ((fun z=>P (I*z)) '' verticalStrip k) (fun z=>P (I*z)) ∧
        (∀ z∈verticalStrip k,∀ w∈verticalStrip k,P (I*z)=P (I*w)→
          ∃ n : ℤ,w=z+(n:ℂ)*I) := by
  obtain ⟨δ,hδ,hF⟩ := A.inj
  let ε := min h δ
  refine ⟨ε,lt_min A.h_pos hδ,min_le_left _ _,?_⟩
  intro k hk hke
  let B := A.vertical_cover hY
  have hkh : k≤h := hke.trans (min_le_left _ _)
  have hkδ : k≤δ := hke.trans (min_le_right _ _)
  have hs : verticalStrip k⊆verticalStrip h := fun z hz=>⟨hz.1,hz.2.trans_le hkh⟩
  have hf : ∀ z∈verticalStrip k,∀ w∈verticalStrip k,P (I*z)=P (I*w)→
      ∃ n : ℤ,w=z+(n:ℂ)*I := by
    intro z hz w hw he
    have hez : (I*z).im<δ := by simpa [mul_im] using hz.2.trans_le hkδ
    have hew : (I*w).im<δ := by simpa [mul_im] using hw.2.trans_le hkδ
    obtain ⟨n,hn⟩ := hF _ (rotate_to_horizontal (hs hz)) _ (rotate_to_horizontal (hs hw)) hez hew he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn + (w-z)*I_sq
  exact ⟨strip_cover_of_periodic_holo hk (B.holo.mono hs) (fun z hz=>B.deriv_ne z (hs hz))
    (fun z hz=>B.period z (hs hz)) hf,hf⟩

/-- The open cells of a partition by actual ordered annular cuts are
exactly the actual components, not just disjoint simply connected
regions which happen to cover its complement. -/
theorem actual_annular_cut_components {h : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (hs : ∀ y∈Y,∃ z∈verticalStrip h,P z=y)
    (fib : ∀ z∈verticalStrip h,∀ w∈verticalStrip h,P z=P w→∃ n : ℤ,w=z+(n:ℂ)*I)
    {m : ℕ} (hm : 0<m) (r : ℕ→ℝ)
    (hr : ∀ i<m,r i<r (i+1)) (hrm : r m=r 0+1) :
    ∀ (i : Fin m) z,z∈P '' cutSector h (r i) (r (i+1))→
      connectedComponentIn (Y\⋃ j : Fin m,P '' cutStrip h (r j)) z=
        P '' cutSector h (r i) (r (i+1)) := by
  obtain ⟨hop,hdis,hfull⟩ := actual_annular_standard_cut_partition A hs fib hm r hr hrm
  intro i z hz
  let C := fun i : Fin m=>P '' cutSector h (r i) (r (i+1))
  let D := Y\⋃ j : Fin m,P '' cutStrip h (r j)
  let V := ⋃ j : {j : Fin m // j≠i},C j
  have hV : IsOpen V := isOpen_iUnion fun j=>(hop j).1
  have hDi : Disjoint (C i) V := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact disjoint_left.mp (hdis j.2.symm) hw hj
  have hDC : D=C i∪V := by
    change Y\⋃ j : Fin m,P '' cutStrip h (r j)=C i∪V
    rw [←hfull]
    ext w
    constructor
    · intro hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      by_cases hij : j=i
      · exact Or.inl (hij ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hij⟩,hj⟩)
    · rintro (hw|hw)
      · exact mem_iUnion.mpr ⟨i,hw⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨j,hj⟩
  have hsub : C i⊆D := by rw [hDC];exact subset_union_left
  have hzc : z∈connectedComponentIn D z := mem_connectedComponentIn (hsub hz)
  change connectedComponentIn D z=C i
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hop i).1 hV hDi (fun w hw=>by rw [←hDC];exact connectedComponentIn_subset D z hw) ⟨z,hzc,hz⟩
  · exact (hop i).2.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hz hsub

/-- Exact actual low-horizontal side cell obtained from the vertical
radial cut coordinate. The boundary phase interval is therefore
(-r_{i+1}, -r_i), not a separately assigned abstract label. -/
theorem actual_AF_horizontal_radial_side {P : ℂ→ℂ} {k a b : ℝ} :
    (fun z=>P (I*z)) '' cutSector k a b =
      P '' {z|z∈S k∧z.re∈Ioo (-b) (-a)} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨I*z,⟨rotate_to_horizontal hz.1,by simpa [mul_re] using
      (show -b< -z.im ∧ -z.im< -a from ⟨neg_lt_neg hz.2.2,neg_lt_neg hz.2.1⟩)⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨-I*z,⟨rotate_to_vertical hz.1,?_⟩,?_⟩
    · change a<(-I*z).im∧(-I*z).im<b
      simp [mul_im]
      constructor <;> linarith [hz.2.1,hz.2.2]
    · change P (I*(-I*z))=P z
      rw [show I*(-I*z)=z by linear_combination (-z)*I_sq]

lemma phase_mono {m : ℕ} {r : ℕ→ℝ}
    (hr : ∀ i<m,r i<r (i+1)) : ∀ i j : ℕ,i≤j → j≤m → r i≤r j := by
  intro i j
  induction j with
  | zero => intro hij _;rw [show i=0 by omega]
  | succ j ih =>
    intro hij hjm
    rcases hij.eq_or_lt with e|hl
    · rw [e]
    · exact (ih (by omega) (by omega)).trans (hr j (by omega)).le

/-- Ordinary real side intervals induced by consecutive one-turn
radial phases have disjoint translates or identical endpoints. -/
theorem actual_radial_overlap {m : ℕ} {r : ℕ→ℝ}
    (hr : ∀ i<m,r i<r (i+1)) (hm : r m=r 0+1)
    (i j : Fin m) (n p : ℤ)
    (he : ((Ioo (-(r ((i:ℕ)+1))+n) (-r i+n))∩
      (Ioo (-(r ((j:ℕ)+1))+p) (-r j+p))).Nonempty) :
    -(r ((i:ℕ)+1))+n=-(r ((j:ℕ)+1))+p ∧ -r i+n= -r j+p := by
  obtain ⟨x,hx,hy⟩ := he
  have hi1 := phase_mono hr 0 i (Nat.zero_le _) i.isLt.le
  have hi2 := phase_mono hr (i+1) m (Nat.succ_le_of_lt i.isLt) le_rfl
  have hj1 := phase_mono hr 0 j (Nat.zero_le _) j.isLt.le
  have hj2 := phase_mono hr (j+1) m (Nat.succ_le_of_lt j.isLt) le_rfl
  rw [hm] at hi2 hj2
  have hn : n=p := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh : (n:ℝ)+1≤p := by exact_mod_cast (show n+1≤p by omega)
      linarith [hx.2,hy.1,hi1,hj2]
    · have hh : (p:ℝ)+1≤n := by exact_mod_cast (show p+1≤n by omega)
      linarith [hx.1,hy.2,hj1,hi2]
  subst p
  have hij : i=j := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hrj := phase_mono hr (i+1) j (by omega) j.isLt.le
      linarith [hx.1,hy.2,hrj]
    · have hri := phase_mono hr (j+1) i (by omega) i.isLt.le
      linarith [hy.1,hx.2,hri]
  subst j
  exact ⟨rfl,rfl⟩

/-- Actual ordinary side partition of radial cut labels, all deck phases
included. The intervals are precisely the low horizontal cells by
actual_AF_horizontal_radial_side. -/
noncomputable def actualRadialSidePartition {ι : Type*} (m : ι→ℕ)
    (r : ι→ℕ→ℝ) (hr : ∀ e i,i<m e → r e i<r e (i+1))
    (hm : ∀ e,r e (m e)=r e 0+1) : MarkedSidePartition ι where
  Side e := Fin (m e)
  lo e i := -r e (i+1)
  hi e i := -r e i
  pos e i := neg_lt_neg (hr e i i.isLt)
  overlap e i j n p he := actual_radial_overlap (hr e) (hm e) i j n p he

end GeneralMultibrot.CanonicalIdeal
