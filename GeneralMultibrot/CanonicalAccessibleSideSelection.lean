/-
Private general-degree Multibrot. Choose genuine accessible ordinary
points coherently in all lifted ordinary sides. Relative integer turns
are preserved exactly. This replaces the arbitrary midpoint convention
when physical landing is needed (AL 6.3).
-/
module
public import GeneralMultibrot.CanonicalAccessibleOrdinaryMarks
public import GeneralMultibrot.CanonicalWideSimultaneous

@[expose] public section
open Set Filter Topology Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

structure OrdinarySidePick {ι : Type*} (Q : MarkedSidePartition ι) where
  pick : ∀ e,Q.Side e→ℝ
  mem : ∀ e s,pick e s∈Ioo (Q.lo e s) (Q.hi e s)
  coherent : ∀ e (s t : Q.Side e) (n m : ℤ),
    ((Ioo (Q.lo e s+n) (Q.hi e s+n))∩(Ioo (Q.lo e t+m) (Q.hi e t+m))).Nonempty→
    pick e s+n=pick e t+m

/-- For actual distinct consecutive radial cuts the interval labels
themselves are unique, including the full integer turn. -/
theorem actual_radial_overlap_unique {m : ℕ} {r : ℕ→ℝ}
    (hr : ∀ i<m,r i<r (i+1)) (hm : r m=r 0+1)
    (i j : Fin m) (n p : ℤ)
    (he : ((Ioo (-(r ((i:ℕ)+1))+n) (-r i+n))∩
      (Ioo (-(r ((j:ℕ)+1))+p) (-r j+p))).Nonempty) :
    i=j∧n=p := by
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
  exact ⟨hij,rfl⟩

/-- Choose an actual accessible point in every actual radial side,
coherent under all full integer turns and avoiding finite prescribed
extra exceptional coordinates on every end. -/
theorem actual_accessible_radial_selection {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (hY : IsBounded Y)
    (m : ι→ℕ) (r : ι→ℕ→ℝ) (hr : ∀ e i,i<m e→ r e i<r e (i+1))
    (hm : ∀ e,r e (m e)=r e 0+1)
    {Bad : ι→Set ℝ} (hBad : ∀ e,(Bad e).Finite) :
    ∃ Q : OrdinarySidePick (actualRadialSidePartition m r hr hm),
      (∀ e s,Q.pick e s∉Bad e) ∧ ∀ e s,∃ l : ℂ,
        Tendsto (fun y : ℝ=>P e ((Q.pick e s:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  have hex : ∀ e (s : Fin (m e)),∃ x∈Ioo (-r e (s+1)) (-r e s),x∉Bad e∧∃ l : ℂ,
      Tendsto (fun y : ℝ=>P e ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
    intro e s
    have hlo := phase_mono (hr e) 0 s (Nat.zero_le _) s.isLt.le
    have hhi := phase_mono (hr e) (s+1) (m e) (Nat.succ_le_of_lt s.isLt) le_rfl
    rw [hm e] at hhi
    exact actual_accessible_ordinary_mark (H.af e) hY (neg_lt_neg (hr e s s.isLt))
      (by linarith) (hBad e)
  choose x hx hbad hLand using hex
  let Q : OrdinarySidePick (actualRadialSidePartition m r hr hm) :=
    ⟨x,hx,fun e s t n p he=>by
      obtain ⟨he₁,he₂⟩ := actual_radial_overlap_unique (hr e) (hm e) s t n p he
      subst t
      rw [he₂]⟩
  exact ⟨Q,hbad,hLand⟩

namespace LiftedHPSide
variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h} {Q : MarkedSidePartition ι} {base : ι}
  (A : LiftedHPSide H Q base) (K : OrdinarySidePick Q)

def pickedCoordinate : ℝ := K.pick A.e A.side+A.turn
noncomputable def picked : ℝ := hpEndMark H A.L (A.pickedCoordinate K)
noncomputable def pickedPoint : HPOrdinaryPoint H base (A.picked K) :=
  hpEndOrdinaryPoint H A.L (A.pickedCoordinate K)

lemma picked_mem : A.picked K∈A.ideal := by
  refine ⟨A.pickedCoordinate K,?_,rfl⟩
  change _<K.pick A.e A.side+(A.turn:ℝ) ∧ K.pick A.e A.side+(A.turn:ℝ)<_
  change Q.lo A.e A.side+(A.turn:ℝ)<K.pick A.e A.side+(A.turn:ℝ)∧
    K.pick A.e A.side+(A.turn:ℝ)<Q.hi A.e A.side+(A.turn:ℝ)
  exact ⟨by linarith [(K.mem A.e A.side).1],by linarith [(K.mem A.e A.side).2]⟩

lemma picked_transport {T T' : ℂ→ℂ} (D : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    (A.transport D).picked K=(a*A.picked K+b)/(c*A.picked K+d) :=
  (hpEndMark_deck_eq H A.L D M (A.pickedCoordinate K)).2

/-- Full actual ordinary radial landing persists when the chosen base
mark is represented at a different integer turn. -/
theorem picked_radial_landing
    (hLanding : ∀ e s,∃ l : ℂ,Tendsto (fun y : ℝ=>P e ((K.pick e s:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l)) :
    ∃ l : ℂ,Tendsto (fun y : ℝ=>P (A.pickedPoint K).e (((A.pickedPoint K).mark:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨l,hl⟩ := hLanding A.e A.side
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (H.pos A.e)] with y hy
  change P A.e ((K.pick A.e A.side:ℂ)+y*I)
    =P A.e ((A.pickedCoordinate K:ℂ)+y*I)
  have he : (K.pick A.e A.side:ℂ)+y*I∈S (h A.e) := by simpa [S] using hy
  have hperiod := (H.af A.e).per he A.turn
  dsimp [pickedCoordinate]
  push_cast at hperiod ⊢
  rw [show (K.pick A.e A.side:ℂ)+A.turn+y*I=((K.pick A.e A.side:ℂ)+y*I)+A.turn by ring]
  exact hperiod.symm

end LiftedHPSide

/-- Equality of actual lifted side intervals forces equality of ANY
coherently selected ordinary marker, in particular the accessible
choices above. Exact side and deck shifts are retained. -/
theorem actual_picked_overlap_eq {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h} {Q : MarkedSidePartition ι}
    {base : ι} (K : OrdinarySidePick Q) (A B : LiftedHPSide H Q base)
    (hAB : (A.ideal∩B.ideal).Nonempty) : A.picked K=B.picked K := by
  obtain ⟨u,⟨x,hx,hxu⟩,⟨y,hy,hyu⟩⟩ := hAB
  let m₁ : HPOrdinaryPoint H base u := ⟨A.e,A.T,A.T',A.L,x,
    by rw [←hxu];exact (hpEndOrdinaryPoint H A.L x).nz,
    by rw [←hxu];exact (hpEndOrdinaryPoint H A.L x).lim⟩
  let m₂ : HPOrdinaryPoint H base u := ⟨B.e,B.T,B.T',B.L,y,
    by rw [←hyu];exact (hpEndOrdinaryPoint H B.L y).nz,
    by rw [←hyu];exact (hpEndOrdinaryPoint H B.L y).lim⟩
  obtain ⟨he,n,hn,hTrans⟩ := actual_shared_HP_ordinary_point H m₁ m₂
  have he' : A.e=B.e := by simpa [m₁,m₂] using he
  have hn' : y=x+n := by simpa [m₁,m₂] using hn
  have hTrans' : ∀ z∈S (h A.e),A.T z=B.T (z+n) := by simpa [m₁,m₂] using hTrans
  rcases A with ⟨e,s,k,T,T',L⟩
  rcases B with ⟨f,t,j,U,U',R⟩
  change e=f at he'
  subst f
  have hx' : x∈Ioo (Q.lo e s+k) (Q.hi e s+k) := hx
  have hy' : y∈Ioo (Q.lo e t+j) (Q.hi e t+j) := hy
  have hxy : ((Ioo (Q.lo e s+(k+n:ℤ)) (Q.hi e s+(k+n:ℤ)))∩
      (Ioo (Q.lo e t+j) (Q.hi e t+j))).Nonempty := by
    refine ⟨y,⟨?_,hy'⟩⟩
    rw [hn']
    push_cast
    exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  have hPick := K.coherent e s t (k+n) j hxy
  push_cast at hPick
  change hpEndMark H L (K.pick e s+k)=hpEndMark H R (K.pick e t+j)
  rw [hpEndMark_shift_eq H L R n hTrans']
  congr 1
  linarith

/-- The strict order of two coherently chosen actual marks orders all
points of their complete sides, not just the chosen points. -/
theorem actual_picked_order_intervals {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h} {Q : MarkedSidePartition ι}
    {base : ι} (K : OrdinarySidePick Q) (A B : LiftedHPSide H Q base)
    (hAB : A.picked K<B.picked K) :
    ∀ x∈A.ideal,∀ y∈B.ideal,x<y := by
  have hDis : Disjoint A.ideal B.ideal := by
    rw [disjoint_left]
    intro x hx hy
    exact hAB.ne (actual_picked_overlap_eq K A B ⟨x,hx,hy⟩)
  have hA := A.picked_mem K
  have hB := B.picked_mem K
  rw [A.interval] at hA
  rw [B.interval] at hB
  rw [A.interval,B.interval] at hDis
  have hEnds : A.right≤B.left := by
    by_contra! hn
    have h1 : max A.left B.left<min A.right B.right := by
      exact max_lt (lt_min A.left_lt_right (by linarith [hA.1,hB.2]))
        (lt_min hn B.left_lt_right)
    obtain ⟨z,hz₁,hz₂⟩ := exists_between h1
    exact disjoint_left.mp hDis ⟨(le_max_left _ _).trans_lt hz₁,hz₂.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hz₁,hz₂.trans_le (min_le_right _ _)⟩
  intro x hx y hy
  rw [A.interval] at hx
  rw [B.interval] at hy
  exact hx.2.trans (hEnds.trans_lt hy.1)

end GeneralMultibrot.CanonicalIdeal
