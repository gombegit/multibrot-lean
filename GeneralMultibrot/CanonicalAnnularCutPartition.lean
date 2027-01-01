/-
Private general-degree Multibrot. Exact simultaneous standard cuts on
a genuine complete cyclic annular cover. A finite increasing list of
ideal phases cuts the physical annulus into the corresponding actual
simply connected regions. This is the analytic/topological component
mechanism behind AL §3.3; no assumed disk-shaped pieces or local
connectivity of the inner physical hole.
-/
module
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Function Complex Metric
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open strip_convex)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularCollarCover (strip_period_int)
open GeneralMultibrot.AnnularMarking (strip_add_int_deck)

def cutStrip (h a : ℝ) : Set ℂ := {z|z∈verticalStrip h ∧ z.im=a}
def cutSector (h a b : ℝ) : Set ℂ := {z|z∈verticalStrip h ∧ z.im∈Ioo a b}

lemma cutSector_convex (h a b : ℝ) : Convex ℝ (cutSector h a b) :=
  (strip_convex h).inter ((convex_Ioo a b).linear_preimage Complex.imLm)
lemma cutSector_open (h a b : ℝ) : IsOpen (cutSector h a b) :=
  (strip_open h).inter (isOpen_Ioo.preimage continuous_im)
lemma cutSector_nonempty {h a b : ℝ} (hh : 0<h) (hab : a<b) : (cutSector h a b).Nonempty := by
  refine ⟨((h/2:ℝ):ℂ)+((a+b)/2:ℝ)*I,?_⟩
  change (0<(((h/2:ℝ):ℂ)+((a+b)/2:ℝ)*I).re ∧
    (((h/2:ℝ):ℂ)+((a+b)/2:ℝ)*I).re<h) ∧
    (((h/2:ℝ):ℂ)+((a+b)/2:ℝ)*I).im∈Ioo a b
  simp
  exact ⟨hh,by linarith,by linarith⟩

/-- Every true annular point has an actual representative in any one-turn
half-open fundamental strip. -/
theorem actual_one_turn_normalization {h : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (hs : ∀ y∈Y,∃ z∈verticalStrip h,P z=y)
    (a : ℝ) {y : ℂ} (hy : y∈Y) :
    ∃ z∈verticalStrip h,z.im∈Ico a (a+1)∧P z=y := by
  obtain ⟨w,hw,he⟩ := hs y hy
  let n : ℤ := ⌊w.im-a⌋
  let z := w+(-n:ℤ)*I
  have h1 := Int.floor_le (w.im-a)
  have h2 := Int.lt_floor_add_one (w.im-a)
  refine ⟨z,strip_add_int_deck hw (-n),?_,?_⟩
  · change a<=(w+(-n:ℤ)*I).im ∧ (w+(-n:ℤ)*I).im<a+1
    push_cast
    simp [n]
    exact ⟨by linarith,by linarith⟩
  · dsimp [z]
    rw [strip_period_int A.period hw,he]

/-- A marked radial cut sector of width at most one actual deck period
is genuinely univalent and simply connected in the physical annulus. -/
theorem actual_univalent_cut_sector {h a b : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (hab : a<b) (hb1 : b≤a+1)
    (fib : ∀ z∈verticalStrip h,∀ w∈verticalStrip h,P z=P w→∃ n : ℤ,w=z+(n:ℂ)*I) :
    InjOn P (cutSector h a b) ∧ IsOpen (P '' cutSector h a b) ∧
      IsSimplyConnected (P '' cutSector h a b) := by
  have hi : InjOn P (cutSector h a b) := by
    intro z hz w hw e
    obtain ⟨n,hn⟩ := fib z hz.1 w hw.1 e
    have he := congrArg Complex.im hn
    simp at he
    have hn' : (n:ℝ)=0 := by
      have hz' := hz.2
      have hw' := hw.2
      have hnlo : (-1:ℝ)<n := by linarith [hz'.1,hz'.2,hw'.1,hw'.2]
      have hnhi : (n:ℝ)<1 := by linarith [hz'.1,hz'.2,hw'.1,hw'.2]
      have hnZ : (-1:ℤ)<n ∧ n<1 := by exact_mod_cast And.intro hnlo hnhi
      have e : n=0 := by omega
      exact_mod_cast e
    have hn0 : n=0 := by exact_mod_cast hn'
    rw [hn0,Int.cast_zero,zero_mul,add_zero] at hn
    exact hn.symm
  have hD : DifferentiableOn ℂ P (cutSector h a b) := A.holo.mono (fun _ hz=>hz.1)
  have ho := TauCeti.isOpen_image_of_differentiableOn_of_injOn (cutSector_open h a b) hD hi
  have hsc : IsSimplyConnected (cutSector h a b) :=
    (cutSector_convex h a b).isSimplyConnected (cutSector_nonempty A.pos hab)
  exact ⟨hi,ho,TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    (cutSector_open h a b) hsc hD hi⟩

/-- Two distinct open phase sectors within one full turn do not physically
overlap, nor does a radial cut phase outside one sector meet that sector.
This uses the complete deck fiber statement. -/
lemma actual_cut_sector_disjoint {h a b c d : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d≤a+1)
    (fib : ∀ z∈verticalStrip h,∀ w∈verticalStrip h,P z=P w→∃ n : ℤ,w=z+(n:ℂ)*I) :
    Disjoint (P '' cutSector h a b) (P '' cutSector h c d) := by
  rw [disjoint_left]
  rintro y ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  obtain ⟨n,hn⟩ := fib z hz.1 w hw.1 e.symm
  have he := congrArg Complex.im hn
  simp at he
  have hn1 : 0<(n:ℝ) := by linarith [hz.2.2,hw.2.1]
  have hn2 : (n:ℝ)<1 := by linarith [hz.2.1,hw.2.2]
  have h1 : (0:ℤ)<n := by exact_mod_cast hn1
  have h2 : n<(1:ℤ) := by exact_mod_cast hn2
  omega

/-- Ordered finite true phases, including final endpoint one full turn
after the first. There is exactly one open interval between consecutive
cut phases containing each normalized non-cut phase. -/
lemma sorted_phase_interval {m : ℕ} (hm : 0<m) (r : ℕ→ℝ)
    (hr : ∀ i<m,r i<r (i+1)) (hrm : r m=r 0+1)
    {x : ℝ} (hx : x∈Ico (r 0) (r 0+1))
    (hCut : ∀ i<m,x≠r i) :
    ∃ i : Fin m,x∈Ioo (r i) (r (i+1)) := by
  have hex : ∃ j,x<r j := ⟨m,by rw [hrm];exact hx.2⟩
  let j := Nat.find hex
  have hj : x<r j := Nat.find_spec hex
  have hjm : j≤m := Nat.find_min' hex (by rw [hrm];exact hx.2)
  have hj0 : j≠0 := fun he=>by rw [he] at hj; exact (not_lt_of_ge hx.1) hj
  let i := j-1
  have hi : i<m := by dsimp [i];omega
  have hij : i+1=j := by dsimp [i];omega
  have hl : r i≤x := le_of_not_gt (fun he=>Nat.find_min hex (show i<j by omega) he)
  exact ⟨⟨i,hi⟩,⟨lt_of_le_of_ne hl (Ne.symm (hCut i hi)),by change x<r (i+1);rw [hij];exact hj⟩⟩

/-- Exact physical annular partition by any finite ordered list of
actual radial standard cuts. Every open sector is simply connected,
different sectors are disjoint, and their union is exactly the physical
annulus with the full cuts removed. -/
theorem actual_annular_standard_cut_partition {h : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (hs : ∀ y∈Y,∃ z∈verticalStrip h,P z=y)
    (fib : ∀ z∈verticalStrip h,∀ w∈verticalStrip h,P z=P w→∃ n : ℤ,w=z+(n:ℂ)*I)
    {m : ℕ} (hm : 0<m) (r : ℕ→ℝ)
    (hr : ∀ i<m,r i<r (i+1)) (hrm : r m=r 0+1) :
    (∀ i : Fin m,IsOpen (P '' cutSector h (r i) (r (i+1))) ∧
        IsSimplyConnected (P '' cutSector h (r i) (r (i+1)))) ∧
    Pairwise (fun i j : Fin m=>Disjoint (P '' cutSector h (r i) (r (i+1)))
      (P '' cutSector h (r j) (r (j+1)))) ∧
    (⋃ i : Fin m,P '' cutSector h (r i) (r (i+1)))=
      Y\⋃ i : Fin m,P '' cutStrip h (r i) := by
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ m → r i ≤ r j := by
    intro i j
    induction j with
    | zero =>
      intro hij _
      have he : i=0 := by omega
      rw [he]
    | succ j ih =>
      intro hij hjm
      rcases hij.eq_or_lt with he|hlt
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (hr j (by omega)).le
  have hlo (i : Fin m) : r 0≤r i := hmono 0 i (Nat.zero_le _) i.isLt.le
  have hhi (i : Fin m) : r (i+1)≤r 0+1 := by
    rw [←hrm]
    exact hmono _ _ (by omega) le_rfl
  have hDis : Pairwise (fun i j : Fin m=>Disjoint (P '' cutSector h (r i) (r (i+1)))
      (P '' cutSector h (r j) (r (j+1)))) := by
    intro i j hn
    have hDir : ∀ i j : Fin m,i<j→Disjoint (P '' cutSector h (r i) (r (i+1)))
        (P '' cutSector h (r j) (r (j+1))) := by
      intro i j hij
      apply actual_cut_sector_disjoint A (hr i i.isLt) ?_ (hr j j.isLt) ?_ fib
      · exact hmono _ _ (by omega) j.isLt.le
      · linarith [hhi j,hlo i]
    rcases lt_or_gt_of_ne hn with he|he
    · exact hDir i j he
    · exact (hDir j i he).symm
  refine ⟨fun i=>?_,hDis,?_⟩
  · exact (actual_univalent_cut_sector A (hr i i.isLt)
    (by linarith [hhi i,hlo i]) fib).2
  · ext y
    constructor
    · rintro hy
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
      refine ⟨A.maps hz.1,?_⟩
      intro he
      obtain ⟨j,w,hw,he⟩ := mem_iUnion.mp he
      obtain ⟨n,hn⟩ := fib z hz.1 w hw.1 he.symm
      have hN := congrArg Complex.im hn
      simp at hN
      have hzlo : r 0<z.im := (hlo i).trans_lt hz.2.1
      have hzhi : z.im<r 0+1 := hz.2.2.trans_le (hhi i)
      have hwlo : r 0≤w.im := hw.2.symm ▸ hlo j
      have hwhi : w.im<r 0+1 := by
        rw [hw.2]
        exact (hr j j.isLt).trans_le (hhi j)
      have hnlo : (-1:ℝ)<n := by linarith
      have hnhi : (n:ℝ)<1 := by linarith
      have hNZ : (-1:ℤ)<n ∧ n<1 := by exact_mod_cast And.intro hnlo hnhi
      have hn0 : n=0 := by omega
      rw [hn0,Int.cast_zero,add_zero] at hN
      have hzIm : z.im=r j := hN.symm.trans hw.2
      have hzi := hz.2
      rw [hzIm] at hzi
      rcases le_or_gt j i with hj|hj
      · have hh := hmono j i (by exact hj) i.isLt.le
        exact (not_lt_of_ge hh) hzi.1
      · have hh := hmono ((i:ℕ)+1) j (by omega) j.isLt.le
        exact (not_lt_of_ge hh) hzi.2
    · intro hy
      obtain ⟨z,hz,hzi,hez⟩ := actual_one_turn_normalization A hs (r 0) hy.1
      have hCut : ∀ i<m,z.im≠r i := by
        intro i hi he
        exact hy.2 (mem_iUnion.mpr ⟨⟨i,hi⟩,z,⟨hz,he⟩,hez⟩)
      obtain ⟨i,hi⟩ := sorted_phase_interval hm r hr hrm hzi hCut
      exact mem_iUnion.mpr ⟨i,z,⟨hz,hi⟩,hez⟩

end GeneralMultibrot.CanonicalFullContinuum
