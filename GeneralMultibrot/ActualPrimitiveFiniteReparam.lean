/-
Actual positive finite interval reparameterization for regrouping
physical Conc traces. All breakpoints are literal real times.
The expression is a finite sum of clamped affine ramps; the proof
does not assume a preexisting path-homotopy equivalence.
-/
module
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped BigOperators
namespace GeneralMultibrot.ActualPrimitiveFiniteReparam
set_option maxHeartbeats 2500000
abbrev I₀:=unitInterval
def clip(x:ℝ):ℝ:=max 0 (min 1 x)
lemma clip_cont:Continuous clip:=by unfold clip;fun_prop
lemma clip_nonneg(x:ℝ):0≤clip x:=le_max_left _ _
lemma clip_le(x:ℝ):clip x≤1:=max_le (by norm_num) (min_le_left _ _)
lemma clip_zero{x:ℝ}(hx:x≤0):clip x=0:=by unfold clip;exact max_eq_left ((min_le_right _ _).trans hx)
lemma clip_one{x:ℝ}(hx:1≤x):clip x=1:=by unfold clip;rw [min_eq_left hx,max_eq_right (by norm_num)]
lemma clip_eq{x:ℝ}(h0:0≤x)(h1:x≤1):clip x=x:=by unfold clip;rw [min_eq_right h1,max_eq_right h0]

variable (n:ℕ)(t s:ℕ→ℝ)
variable (ht:∀a b:ℕ,a<b→b≤n→t a<t b)(hs:∀a b:ℕ,a<b→b≤n→s a<s b)
variable (hT0:t 0=0)(hT1:t n=1)(hS0:s 0=0)(hS1:s n=1)

def weight(k:ℕ):ℝ:=s (k+1)-s k
def ramp(k:ℕ)(x:ℝ):ℝ:=clip ((x-t k)/(t (k+1)-t k))
def warp(x:ℝ):ℝ:=∑k∈Finset.range n,weight s k*ramp t k x
lemma warp_cont:Continuous (warp n t s):=by
  induction n with
  | zero=>
    rw [show warp 0 t s=(fun x:ℝ=>(0:ℝ)) by funext x;simp [warp]]
    exact continuous_const
  | succ n ih=>
    have hA:Continuous (fun x:ℝ=>weight s n*ramp t n x):=continuous_const.mul (clip_cont.comp ((continuous_id.sub continuous_const).div_const _))
    rw [show warp (n+1) t s=(fun x:ℝ=>warp n t s x+weight s n*ramp t n x) by funext x;simp [warp,Finset.sum_range_succ]]
    exact ih.add hA
lemma tel(k:ℕ):∑j∈Finset.range k,weight s j=s k-s 0:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Finset.sum_range_succ,ih];unfold weight;ring
include hs hS0 hS1 in
lemma warp_mem(x:ℝ):warp n t s x∈Icc (0:ℝ) 1:=by
  have hw(k:ℕ)(hk:k∈Finset.range n):0≤weight s k:=
    sub_nonneg.2 (hs k (k+1) (by omega) (by have:=Finset.mem_range.1 hk;omega)).le
  constructor
  · exact Finset.sum_nonneg (fun k hk=>mul_nonneg (hw k hk) (clip_nonneg _))
  · calc
      warp n t s x≤∑k∈Finset.range n,weight s k:=Finset.sum_le_sum (fun k hk=>mul_le_of_le_one_right (hw k hk) (clip_le _))
      _=1:=by rw [tel,hS0,hS1,sub_zero]

include ht in
lemma before_le {a b:ℕ}(h:a≤b)(hb:b≤n):t a≤t b:=by
  rcases h.lt_or_eq with h'|h'
  · exact (ht _ _ h' hb).le
  · rw [h']
include hs in
lemma target_le {a b:ℕ}(h:a≤b)(hb:b≤n):s a≤s b:=by
  rcases h.lt_or_eq with h'|h'
  · exact (hs _ _ h' hb).le
  · rw [h']

include ht hS0 in
/-- The exact affine piece is retained, not merely mapped into the
same interval by an arbitrary choice of parameter. -/
theorem warp_piece {i:ℕ}(hi:i<n)(u:I₀):
    warp n t s (t i+(t (i+1)-t i)*(u:ℝ))=
      s i+(s (i+1)-s i)*(u:ℝ):=by
  let x:=t i+(t (i+1)-t i)*(u:ℝ)
  have hd:0<t (i+1)-t i:=sub_pos.2 (ht i (i+1) (by omega) (by omega))
  have hx0:t i≤x:=by dsimp [x];nlinarith [mul_nonneg hd.le u.property.1]
  have hx1:x≤t (i+1):=by dsimp [x];nlinarith [mul_le_of_le_one_right hd.le u.property.2]
  have hBefore(k:ℕ)(hk:k<i):ramp t k x=1:=by
    apply clip_one
    have hd':0<t (k+1)-t k:=sub_pos.2 (ht k (k+1) (by omega) (by omega))
    apply (le_div_iff₀ hd').2
    have hh:=before_le n t ht (show k+1≤i by omega) (show i≤n by omega)
    linarith
  have hAfter(k:ℕ)(hk:i<k)(hkn:k<n):ramp t k x=0:=by
    apply clip_zero
    have hd':0<t (k+1)-t k:=sub_pos.2 (ht k (k+1) (by omega) (by omega))
    apply (div_le_iff₀ hd').2
    have hh:=before_le n t ht (show i+1≤k by omega) (show k≤n by omega)
    linarith
  have hHere:ramp t i x=(u:ℝ):=by
    unfold ramp
    have he:(x-t i)/(t (i+1)-t i)=(u:ℝ):=by dsimp [x];field_simp [hd.ne'];ring
    rw [he,clip_eq u.property.1 u.property.2]
  have hCut:warp n t s x=∑k∈Finset.range (i+1),weight s k*ramp t k x:=by
    unfold warp
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hkn hk
    have hkn':k<n:=Finset.mem_range.1 hkn
    have hki:i<k:=by have := not_lt.1 (mt Finset.mem_range.2 hk);omega
    rw [hAfter k hki hkn',mul_zero]
  have hsBefore:∑k∈Finset.range i,weight s k*ramp t k x=∑k∈Finset.range i,weight s k:=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hBefore k (Finset.mem_range.1 hk),mul_one]
  change warp n t s x=_
  rw [hCut,Finset.sum_range_succ,hsBefore,tel,hS0,sub_zero,hHere]
  rfl

/-- Every point of the finite positive partition belongs to at
least one literal closed piece. -/
theorem interval_cover (m:ℕ)(hm:0<m)(q:ℕ→ℝ)(x:ℝ)(hx0:q 0≤x)(hx1:x≤q m):
    ∃i<m,q i≤x∧x≤q (i+1):=by
  induction m with
  | zero=>omega
  | succ m ih=>
    by_cases hm0:m=0
    · subst m
      exact ⟨0,by omega,hx0,hx1⟩
    by_cases hx:x≤q m
    · obtain ⟨i,hi,hA,hB⟩:=ih (Nat.pos_of_ne_zero hm0) hx
      exact ⟨i,by omega,hA,hB⟩
    · exact ⟨m,by omega,(lt_of_not_ge hx).le,hx1⟩
include ht hs hT0 hT1 hS0 hS1 in
theorem warp_end_strict (hn:0<n)(x:ℝ)(hx:0<x∧x<1):
    0<warp n t s x∧warp n t s x<1:=by
  obtain ⟨i,hi,h0,h1⟩:=interval_cover n hn t x (by rw [hT0];exact hx.1.le) (by rw [hT1];exact hx.2.le)
  have hd:0<t (i+1)-t i:=sub_pos.2 (ht i (i+1) (by omega) (by omega))
  let u:I₀:=⟨(x-t i)/(t (i+1)-t i),div_nonneg (sub_nonneg.2 h0) hd.le,
    (div_le_one hd).2 (by linarith)⟩
  have he:t i+(t (i+1)-t i)*(u:ℝ)=x:=by change t i+(t (i+1)-t i)*((x-t i)/(t (i+1)-t i))=x;field_simp [hd.ne'];ring
  rw [←he,warp_piece n t s ht hS0 hi]
  have hW:0<s (i+1)-s i:=sub_pos.2 (hs i (i+1) (by omega) (by omega))
  constructor
  · by_cases h:i=0
    · subst i
      have hu:0<(u:ℝ):=by change 0<(x-t 0)/(t 1-t 0);rw [hT0];exact div_pos (by linarith) (by simpa [hT0] using hd)
      rw [hS0]
      nlinarith [mul_pos hW hu]
    · have hStart:0<s i:=by rw [←hS0];exact hs 0 i (by omega) (by omega)
      nlinarith [mul_nonneg hW.le u.property.1]
  · by_cases h:i+1=n
    · have hu:(u:ℝ)<1:=by
        change (x-t i)/(t (i+1)-t i)<1
        apply (div_lt_one hd).2
        rw [h,hT1]
        linarith
      have hh:s (i+1)=1:=(congrArg s h).trans hS1
      nlinarith [mul_lt_mul_of_pos_left hu hW,hh]
    · have hLast:s (i+1)<1:=by rw [←hS1];exact hs _ _ (by omega) le_rfl
      nlinarith [mul_le_of_le_one_right hW.le u.property.2]
end GeneralMultibrot.ActualPrimitiveFiniteReparam
#print axioms GeneralMultibrot.ActualPrimitiveFiniteReparam.warp_piece
#print axioms GeneralMultibrot.ActualPrimitiveFiniteReparam.warp_end_strict
