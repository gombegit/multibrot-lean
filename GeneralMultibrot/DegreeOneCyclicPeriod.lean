/-
Arithmetic consequence of a genuinely increasing integer-equivariant lift.
All periodic points of the induced cyclic action have the same least period;
no finite-cardinality hypothesis is used.
-/
module
public import GeneralMultibrot.ActualArcOrderCore
public import Mathlib.Order.Iterate
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
open Set Function
namespace GeneralMultibrot.DegreeOneCyclicPeriod

variable {Θ : Set ℝ} {H : ℝ→ℝ}
set_option maxHeartbeats 800000

theorem iterate_shift (hMap : MapsTo H Θ Θ)
    (hAdd : ∀ x∈Θ,∀ n : ℤ,H (x+n)=H x+n)
    (n : ℕ) {x : ℝ} (hx : x∈Θ) (k : ℤ) :
    H^[n] (x+k)=H^[n] x+k := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate_succ_apply',iterate_succ_apply',ih,hAdd _ (hMap.iterate n hx)]

theorem iterate_strictMonoOn (hMap : MapsTo H Θ Θ) (hMono : StrictMonoOn H Θ) (n : ℕ) :
    StrictMonoOn H^[n] Θ := by
  induction n with
  | zero=>exact fun _ _ _ _ h=>h
  | succ n ih=>
    intro a ha b hb hab
    rw [iterate_succ_apply',iterate_succ_apply']
    exact hMono (hMap.iterate n ha) (hMap.iterate n hb) (ih ha hb hab)

theorem iterate_multiples_of_shift (hMap : MapsTo H Θ Θ)
    (hAdd : ∀ x∈Θ,∀ n : ℤ,H (x+n)=H x+n)
    {x : ℝ} (hx : x∈Θ) {r : ℕ} {a : ℤ} (hfix : H^[r] x=x+a) (m : ℕ) :
    H^[r*m] x=x+(a*(m:ℤ):ℤ) := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Nat.mul_succ,Nat.add_comm (r*m) r,iterate_add_apply,ih,iterate_shift hMap hAdd r hx,hfix]
    push_cast;ring

theorem periodic_lift_transfer (hMap : MapsTo H Θ Θ) (hMono : StrictMonoOn H Θ)
    (hShift : ∀ x∈Θ,∀ k : ℤ,x+k∈Θ)
    (hAdd : ∀ x∈Θ,∀ n : ℤ,H (x+n)=H x+n)
    {x y : ℝ} (hx : x∈Θ) (hy : y∈Θ)
    {r s : ℕ} (hs : 0<s) {a b : ℤ} (hfx : H^[r] x=x+a) (hfy : H^[s] y=y+b) :
    H^[r] y=y+a := by
  let k : ℤ := -⌊y-x⌋
  let y' : ℝ := y+k
  have hy' : y'∈Θ := hShift y hy k
  have hxy' : x≤y' := by
    have h := Int.floor_le (y-x)
    dsimp [y',k]
    push_cast;linarith
  have hy'x : y'<x+1 := by
    have h := Int.lt_floor_add_one (y-x)
    dsimp [y',k]
    push_cast;linarith
  let F : Θ→Θ := fun z=>⟨H^[r] (z:ℝ)+(-a:ℤ),hShift _ (hMap.iterate r z.2) (-a)⟩
  have hFs : StrictMono F := by
    intro z w hzw
    change H^[r] (z:ℝ)+(-a:ℤ)<H^[r] (w:ℝ)+(-a:ℤ)
    linarith [iterate_strictMonoOn hMap hMono r z.2 w.2 hzw]
  let X : Θ := ⟨x,hx⟩
  let Y : Θ := ⟨y',hy'⟩
  let X' : Θ := ⟨x+1,by simpa using hShift x hx (1:ℤ)⟩
  have hFX : F X=X := by
    apply Subtype.ext
    change H^[r] x+(-a:ℤ)=x
    rw [hfx]
    push_cast;ring
  have hFX' : F X'=X' := by
    apply Subtype.ext
    change H^[r] (x+1)+(-a:ℤ)=x+1
    have h := iterate_shift hMap hAdd r hx (1:ℤ)
    have he : H^[r] (x+1)=H^[r] x+1 := by simpa using h
    rw [he,hfx]
    push_cast;ring
  have hIterF (n : ℕ) : ((F^[n] Y:Θ):ℝ)=H^[r*n] y'+((-a)*(n:ℤ):ℤ) := by
    induction n with
    | zero=>simp [Y]
    | succ n ih=>
      rw [iterate_succ_apply']
      change H^[r] ((F^[n] Y:Θ):ℝ)+(-a:ℤ)=_
      rw [ih,iterate_shift hMap hAdd r (hMap.iterate (r*n) hy'),← iterate_add_apply]
      rw [show r+r*n=r*(n+1) by ring]
      push_cast;ring
  have hfy' : H^[s] y'=y'+b := by
    dsimp [y']
    rw [iterate_shift hMap hAdd s hy,hfy]
    ring
  have hM : ((F^[s] Y:Θ):ℝ)=y'+(b*(r:ℤ)-a*(s:ℤ):ℤ) := by
    rw [hIterF s,Nat.mul_comm r s,iterate_multiples_of_shift hMap hAdd hy' hfy' r]
    push_cast;ring
  have hlow : X≤F^[s] Y := by
    have h := (hFs.iterate s).monotone (show X≤Y from hxy')
    rwa [show F^[s] X=X from Function.iterate_fixed hFX s] at h
  have hhigh : F^[s] Y<X' := by
    have h := hFs.iterate s (show Y<X' from hy'x)
    rwa [show F^[s] X'=X' from Function.iterate_fixed hFX' s] at h
  change x≤((F^[s] Y:Θ):ℝ) at hlow
  change ((F^[s] Y:Θ):ℝ)<x+1 at hhigh
  rw [hM] at hlow hhigh
  have hInt0 : (b*(r:ℤ)-a*(s:ℤ):ℤ)=0 := by
    have hn : (-1:ℝ)<(b*(r:ℤ)-a*(s:ℤ):ℤ) := by linarith
    have hp : ((b*(r:ℤ)-a*(s:ℤ):ℤ):ℝ)<1 := by linarith
    have hnI : (-1:ℤ)<b*(r:ℤ)-a*(s:ℤ) := by exact_mod_cast hn
    have hpI : b*(r:ℤ)-a*(s:ℤ)<1 := by exact_mod_cast hp
    omega
  have hFY : F^[s] Y=Y := by
    apply Subtype.ext
    rw [hM,hInt0,Int.cast_zero,add_zero]
  have hF1 : F Y=Y := by
    rcases lt_trichotomy Y (F Y) with hlt|he|hgt
    · have h := hFs.strictMono_iterate_of_lt_map hlt hs
      exact False.elim ((lt_irrefl Y) (by simpa [hFY] using h))
    · exact he.symm
    · have h := hFs.strictAnti_iterate_of_map_lt hgt hs
      exact False.elim ((lt_irrefl Y) (by simpa [hFY] using h))
  have he : H^[r] y'+(-a:ℤ)=y' := congrArg Subtype.val hF1
  dsimp [y'] at he
  rw [iterate_shift hMap hAdd r hy] at he
  push_cast at he
  linarith

/-- Algebraic phase congruence persists under every iterate. -/
theorem iterate_phase_congruence {D : ℕ} (hMap : MapsTo H Θ Θ)
    (hCong : ∀ x∈Θ,∃ k : ℤ,H x=(D:ℝ)*x+k) (n : ℕ)
    {x : ℝ} (hx : x∈Θ) : ∃ k : ℤ,H^[n] x=(D:ℝ)^n*x+k := by
  induction n with
  | zero=>exact ⟨0,by simp⟩
  | succ n ih=>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hCong _ (hMap.iterate n hx)
    refine ⟨(D:ℤ)*k+l,?_⟩
    rw [iterate_succ_apply',hl,hk,pow_succ]
    push_cast;ring

end GeneralMultibrot.DegreeOneCyclicPeriod
