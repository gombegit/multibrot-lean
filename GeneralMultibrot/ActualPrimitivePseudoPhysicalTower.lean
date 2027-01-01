/- Genuine physical finite inverse tower for a corrected map. The
exact local fiber data are retained, while the actual visit bound
is the same checked cyclic Tower theorem independent of the map. -/
module
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.Base
@[expose] public section
noncomputable section
open Set Topology Metric Filter Function
open GeneralMultibrot.PrimitiveQuantitative
open scoped Classical BigOperators
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalTower
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
structure PseudoPhysicalTower (d p : ℕ) (c : ℂ) (F:ℂ→ℂ) where
  zeroValue:F 0=c
  finiteFiber:∀n:ℕ,∀y:ℂ,((F^[n])⁻¹'{y}).Finite
  tower : Tower p
  cell : ∀ n,tower.C n→ Set ℂ
  f_maps : ∀ n Y,MapsTo (F) (cell (n+1) Y) (cell n (tower.f n Y))
  local_card : ∀ n Y z,z∈cell n (tower.f n Y)→ z≠c→
    Nat.card {u:ℂ // u∈cell (n+1) Y∧F u=z} =
      if Y=tower.prim (n+1) 0 then d else 1

namespace PseudoPhysicalTower
variable {d p : ℕ} [NeZero p] {c : ℂ}{F:ℂ→ℂ} (T : PseudoPhysicalTower d p c F)
def bottom : ∀ n,T.tower.C n→ T.tower.C 0
  | 0,Y=>Y
  | n+1,Y=>bottom n (T.tower.f n Y)

abbrev fiber (n : ℕ) (Y : T.tower.C n) (y : ℂ) :=
  {z:ℂ // z∈T.cell n Y∧F^[n] z=y}

abbrev stepFiber (n : ℕ) (Y : T.tower.C (n+1)) (z : ℂ) :=
  {u:ℂ // u∈T.cell (n+1) Y∧F u=z}

def fiberSplit (n : ℕ) (Y : T.tower.C (n+1)) (y : ℂ) :
    T.fiber (n+1) Y y≃ Σ z : T.fiber n (T.tower.f n Y) y,T.stepFiber n Y z.val where
  toFun x := ⟨⟨F x.val,T.f_maps n Y x.property.1,by
    have h := x.property.2
    rwa [iterate_succ_apply] at h⟩,⟨x.val,x.property.1,rfl⟩⟩
  invFun z := ⟨z.2.val,z.2.property.1,by
    rw [iterate_succ_apply,z.2.property.2]
    exact z.1.property.2⟩
  left_inv x := Subtype.ext rfl
  right_inv z := by
    obtain ⟨z,u⟩ := z
    obtain ⟨z,hz,hz'⟩ := z
    obtain ⟨u,hu,hu'⟩ := u
    change F u=z at hu'
    subst z
    rfl

theorem actual_fiber_count (hd : 2≤d) : ∀ (n : ℕ) (Y : T.tower.C n) (y : ℂ),
    y∈T.cell 0 (T.bottom n Y)→
    (∀ k : ℕ,0 < k → k ≤ n → F^[k] 0≠y)→
    Nat.card (T.fiber n Y y)=T.tower.deg d n Y := by
  intro n
  induction n with
  | zero =>
    intro Y y hy _
    have he : T.fiber 0 Y y≃Unit := by
      refine ⟨fun _=>Unit.unit,fun _=>⟨y,hy,rfl⟩,fun z=>Subtype.ext ?_,fun z=>by cases z;rfl⟩
      exact z.property.2.symm
    exact (Nat.card_congr he).trans (by simp [Tower.deg])
  | succ n ih =>
    intro Y y hy hreg
    let V := T.tower.f n Y
    have hparent : Nat.card (T.fiber n V y)=T.tower.deg d n V :=
      ih V y hy (fun k hk hkn=>hreg k hk (by omega))
    have hFinite : {z:ℂ | z∈T.cell n V∧F^[n] z=y}.Finite :=
      (T.finiteFiber n y).subset fun _ hz=>hz.2
    letI : Finite (T.fiber n V y) := hFinite.to_subtype
    letI : Fintype (T.fiber n V y) := Fintype.ofFinite _
    have hStep (z : T.fiber n V y) : Nat.card (T.stepFiber n Y z.val)=
        (if Y=T.tower.prim (n+1) 0 then d else 1) := by
      have hne : z.val≠c := fun he=>by
        apply hreg (n+1) (by omega) le_rfl
        rw [iterate_succ_apply,T.zeroValue]
        calc F^[n] c=F^[n] z.val := congrArg (fun x=>F^[n] x) he.symm
          _=y := z.property.2
      exact T.local_card n Y z.val z.property.1 hne
    letI (z : T.fiber n V y) : Finite (T.stepFiber n Y z.val) := by
      apply Nat.finite_of_card_ne_zero
      rw [hStep]
      split_ifs <;> omega
    calc Nat.card (T.fiber (n+1) Y y)=Nat.card (Σ z : T.fiber n V y,T.stepFiber n Y z.val) :=
          Nat.card_congr (T.fiberSplit n Y y)
      _=∑ z : T.fiber n V y,Nat.card (T.stepFiber n Y z.val) := Nat.card_sigma
      _=∑ _z : T.fiber n V y,(if Y=T.tower.prim (n+1) 0 then d else 1) := by simp only [hStep]
      _=(if Y=T.tower.prim (n+1) 0 then d else 1)*T.tower.deg d n V := by
        rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hparent,nsmul_eq_mul,mul_comm]
        rfl
      _=T.tower.deg d (n+1) Y := rfl

theorem actual_fiber_uniform (hd : 2≤d) (hp : 0<p) (τ : ℕ)
    {n : ℕ} (hn : n≤τ*p) (Y : T.tower.C n) (y : ℂ)
    (hy : y∈T.cell 0 (T.bottom n Y)) (hreg : ∀ k : ℕ,0 < k → k ≤ n → F^[k] 0≠y) :
    Nat.card (T.fiber n Y y)≤d^τ :=
  (T.actual_fiber_count hd n Y y hy hreg).trans_le (T.tower.deg_le (by omega) hp hn Y)

end PseudoPhysicalTower
end GeneralMultibrot.ActualPrimitivePseudoPhysicalTower
