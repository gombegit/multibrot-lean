/-
Private general-degree Multibrot. Canonical ordinary side intervals with
a full marked periodic partition on each physical end, lifted into a
common universal HP. Any two actual lifted side intervals are disjoint
or equal. In the equal case their interior ordinary midpoint markers
coincide exactly. This verifies the deck-coherent marker choice required
by simultaneous AL side-class representatives.
-/
module
public import GeneralMultibrot.CanonicalOrdinarySideClass

@[expose] public section
open Set Filter Topology Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

structure MarkedSidePartition (ι : Type*) where
  Side : ι→Type*
  lo : ∀ e,Side e→ℝ
  hi : ∀ e,Side e→ℝ
  pos : ∀ e s,lo e s<hi e s
  overlap : ∀ e (s t : Side e) (n m : ℤ),
    ((Ioo (lo e s+n) (hi e s+n))∩(Ioo (lo e t+m) (hi e t+m))).Nonempty→
    lo e s+n=lo e t+m ∧ hi e s+n=hi e t+m

structure LiftedHPSide {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (S : MarkedSidePartition ι) (base : ι) where
  e : ι
  side : S.Side e
  turn : ℤ
  T : ℂ→ℂ
  T' : ℂ→ℂ
  L : Lift (P e) (P base) (h e) (h base) T T'

namespace LiftedHPSide
variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
  {H : Sys Y N P h} {S₀ : MarkedSidePartition ι} {base : ι}
  (A : LiftedHPSide H S₀ base)

def lo : ℝ := S₀.lo A.e A.side+A.turn
def hi : ℝ := S₀.hi A.e A.side+A.turn
def mid : ℝ := (A.lo+A.hi)/2
noncomputable def chosen : ℝ := hpEndMark H A.L A.mid
noncomputable def ideal : Set ℝ := hpEndMark H A.L '' Ioo A.lo A.hi
noncomputable def left : ℝ := hpEndMark H A.L A.lo
noncomputable def right : ℝ := hpEndMark H A.L A.hi

lemma pos : A.lo<A.hi := by
  change S₀.lo A.e A.side+(A.turn:ℝ)<S₀.hi A.e A.side+(A.turn:ℝ)
  linarith [S₀.pos A.e A.side]
lemma mid_mem : A.mid∈Ioo A.lo A.hi := by
  dsimp [mid]
  constructor <;> linarith [A.pos]
lemma chosen_mem : A.chosen∈A.ideal := ⟨A.mid,A.mid_mem,rfl⟩
lemma interval : A.ideal=Ioo A.left A.right :=
  (hpEndMark_order H A.L).1.image_Ioo_of_strictMono (hpEndMark_order H A.L).2
lemma left_lt_right : A.left<A.right := (hpEndMark_order H A.L).2 A.pos

noncomputable def chosenPoint : HPOrdinaryPoint H base A.chosen := hpEndOrdinaryPoint H A.L A.mid

def transport {T T' : ℂ→ℂ} (D : Lift (P base) (P base) (h base) (h base) T T') :
    LiftedHPSide H S₀ base :=
  ⟨A.e,A.side,A.turn,T∘A.T,A.T'∘T',A.L.trans D⟩

lemma transported_chosen {T T' : ℂ→ℂ} (D : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    c*A.chosen+d≠0 ∧ (A.transport D).chosen=(a*A.chosen+b)/(c*A.chosen+d) :=
  hpEndMark_deck_eq H A.L D M A.mid

lemma transported_ideal {T T' : ℂ→ℂ} (D : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    (A.transport D).ideal=(fun x : ℝ=>(a*x+b)/(c*x+d)) '' A.ideal := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hpEndMark H A.L x,⟨x,hx,rfl⟩,(hpEndMark_deck_eq H A.L D M x).2.symm⟩
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(hpEndMark_deck_eq H A.L D M x).2⟩

end LiftedHPSide

lemma hpEndMark_shift_eq {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) {e base : ι}
    {T T' U U' : ℂ→ℂ} (L : Lift (P e) (P base) (h e) (h base) T T')
    (R : Lift (P e) (P base) (h e) (h base) U U') (n : ℤ)
    (he : ∀ z∈S (h e),T z=U (z+n)) (x : ℝ) :
    hpEndMark H L x=hpEndMark H R (x+n) := by
  apply hpEndMark_unique
  have hShift : Tendsto (fun z : ℂ=>z+n) (𝓝[S (h e)] (x:ℂ))
      (𝓝[S (h e)] ((x+(n:ℝ)):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ hz=>CanonicalIdeal.add_mem hz n⟩
    have h : Tendsto (fun z : ℂ=>z+n) (𝓝[S (h e)] (x:ℂ)) (𝓝 ((x:ℂ)+n)) :=
      ((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    push_cast
    exact h
  have hLim : Tendsto (se (h base)∘U) (𝓝[S (h e)] (Complex.ofReal (x+(n:ℝ))))
      (𝓝 (hpEndMark H R (x+n):ℂ)) := (hpEndOrdinaryPoint H R (x+n)).lim
  push_cast at hLim
  have hLComp := hLim.comp hShift
  refine hLComp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change se (h base) (U (z+n))=se (h base) (T z)
  rw [he _ hz]

/-- Actual ordinary lifted ideal intervals either miss one another or
coincide exactly, with the same picked midpoint. This is where the
one-turn physical side partition is used, not a claim of arbitrary
universal boundary circle regularity. -/
theorem actual_lifted_sides_overlap {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h} {S₀ : MarkedSidePartition ι}
    {base : ι} (A B : LiftedHPSide H S₀ base) (hAB : (A.ideal∩B.ideal).Nonempty) :
    A.ideal=B.ideal ∧ A.chosen=B.chosen := by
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
  have hx' : x∈Ioo (S₀.lo e s+k) (S₀.hi e s+k) := hx
  have hy' : y∈Ioo (S₀.lo e t+j) (S₀.hi e t+j) := hy
  have hxy : ((Ioo (S₀.lo e s+(k+n:ℤ)) (S₀.hi e s+(k+n:ℤ)))∩
      (Ioo (S₀.lo e t+j) (S₀.hi e t+j))).Nonempty := by
    refine ⟨y,⟨?_,hy'⟩⟩
    rw [hn']
    push_cast
    exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  obtain ⟨hl,hu⟩ := S₀.overlap e s t (k+n) j hxy
  push_cast at hl hu
  have hmark : ∀ x : ℝ,hpEndMark H L x=hpEndMark H R (x+n) :=
    hpEndMark_shift_eq H L R n hTrans'
  change hpEndMark H L '' Ioo (S₀.lo e s+k) (S₀.hi e s+k)=
      hpEndMark H R '' Ioo (S₀.lo e t+j) (S₀.hi e t+j) ∧
    hpEndMark H L ((S₀.lo e s+k+ (S₀.hi e s+k))/2)=
      hpEndMark H R ((S₀.lo e t+j+(S₀.hi e t+j))/2)
  constructor
  · ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w+n,⟨by linarith [hw.1,hl],by linarith [hw.2,hu]⟩,(hmark w).symm⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w-n,⟨by linarith [hw.1,hl],by linarith [hw.2,hu]⟩,?_⟩
      rw [hmark (w-n)]
      congr 1
      ring
  · rw [hmark]
    congr 1
    linarith

/-- In particular distinct chosen midpoint marks force disjoint lifted
ideal side intervals. The ordinary-coordinate choice is coherent under
all genuine deck transforms by transported_chosen. -/
theorem actual_lifted_sides_distinct_mark_disjoint {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {S₀ : MarkedSidePartition ι} {base : ι} (A B : LiftedHPSide H S₀ base)
    (hn : A.chosen≠B.chosen) : Disjoint A.ideal B.ideal := by
  rw [disjoint_left]
  intro x hx hy
  exact hn (actual_lifted_sides_overlap A B ⟨x,hx,hy⟩).2

end GeneralMultibrot.CanonicalIdeal
