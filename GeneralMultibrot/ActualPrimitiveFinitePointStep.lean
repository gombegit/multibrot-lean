/- Genuine close finite configuration movement by disjoint compact
local point bumps, jointly continuous in the configurations. -/
module
public import GeneralMultibrot.ActualPrimitiveFinitePointBump
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.ActualPrimitiveFinitePointBump
namespace GeneralMultibrot.ActualPrimitiveFinitePointStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

def move (r:ℝ) : (n : ℕ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ → ℂ
  | 0, _, _ => id
  | n+1, x, y =>bump r (x 0) (y 0)∘move r n (x∘Fin.succ) (y∘Fin.succ)

theorem move_off {r:ℝ}(hr:0<r):
    ∀ (n : ℕ) (x y : Fin n → ℂ), ∀z:ℂ,(∀i,r≤dist z (x i))→move r n x y z=z:=by
  intro n
  induction n with
  |zero=>intro x y z hz;rfl
  |succ n ih=>
    intro x y z hz
    change bump r (x 0) (y 0) (move r n (x∘Fin.succ) (y∘Fin.succ) z)=z
    rw[ih (x∘Fin.succ) (y∘Fin.succ) z (fun i=>hz i.succ),bump_off hr _ _ _ (hz 0)]

theorem move_same(r:ℝ):∀ (n : ℕ) (x : Fin n → ℂ), move r n x x=id:=by
  intro n
  induction n with
  |zero=>intro x;rfl
  |succ n ih=>
    intro x
    change bump r (x 0) (x 0)∘move r n (x∘Fin.succ) (x∘Fin.succ)=id
    rw[ih]
    funext z
    simp[bump]

theorem move_homeomorph {r:ℝ}(hr:0<r):
    ∀ (n : ℕ) (x y : Fin n → ℂ), (∀i,dist (y i) (x i)≤r/2)→IsHomeomorph (move r n x y):=by
  intro n
  induction n with
  |zero=>intro x y _;exact (Homeomorph.refl ℂ).isHomeomorph
  |succ n ih=>
    intro x y hNear
    change IsHomeomorph (bump r (x 0) (y 0)∘move r n (x∘Fin.succ) (y∘Fin.succ))
    exact (actual_small_point_bump hr (hNear 0)).comp (ih _ _ (fun i=>hNear i.succ))

theorem move_points {r:ℝ}(hr:0<r):
    ∀ (n : ℕ) (x y : Fin n → ℂ), (∀i,dist (y i) (x i)≤r/2)→
      (∀i j,i≠j→2*r≤dist (x i) (x j))→∀i,move r n x y (x i)=y i:=by
  intro n
  induction n with
  |zero=>intro x y _ _ i;exact Fin.elim0 i
  |succ n ih=>
    intro x y hNear hSep i
    refine Fin.cases ?_ (fun j=>?_) i
    · change bump r (x 0) (y 0) (move r n (x∘Fin.succ) (y∘Fin.succ) (x 0))=y 0
      have hOff:∀j:Fin n,r≤dist (x 0) ((x∘Fin.succ) j):=fun j=>
        (by linarith: r≤2*r).trans (hSep 0 j.succ (Fin.succ_ne_zero j).symm)
      rw[move_off hr n _ _ _ hOff,bump_center]
    · change bump r (x 0) (y 0) (move r n (x∘Fin.succ) (y∘Fin.succ) (x j.succ))=y j.succ
      have h:=ih (x∘Fin.succ) (y∘Fin.succ) (fun i=>hNear i.succ) (fun i j h=>hSep i.succ j.succ (fun h'=>h (Fin.succ_injective _ h'))) j
      change move r n (x∘Fin.succ) (y∘Fin.succ) (x j.succ)=y j.succ at h
      rw[h]
      apply bump_off hr
      have hS:=hSep j.succ 0 (Fin.succ_ne_zero j)
      have hT:=dist_triangle (x j.succ) (y j.succ) (x 0)
      rw[dist_comm (x j.succ) (y j.succ)] at hT
      linarith[hNear j.succ]

theorem move_continuous {B:Type*}[TopologicalSpace B](r:ℝ):
    ∀ (n : ℕ) (x y:B→Fin n→ℂ), 
      (∀i,Continuous (fun b=>x b i))→(∀i,Continuous (fun b=>y b i))→
      Continuous (fun p:B × ℂ=>move r n (x p.1) (y p.1) p.2):=by
  intro n
  induction n with
  |zero=>intro x y _ _;exact continuous_snd
  |succ n ih=>
    intro x y hx hy
    have hC:=ih (fun b=>x b∘Fin.succ) (fun b=>y b∘Fin.succ) (fun i=>hx i.succ) (fun i=>hy i.succ)
    change Continuous (fun p:B × ℂ=>bump r (x p.1 0) (y p.1 0)
      (move r n (x p.1∘Fin.succ) (y p.1∘Fin.succ) p.2))
    exact (bump_continuous r).comp ((((hx 0).comp continuous_fst).prodMk ((hy 0).comp continuous_fst)).prodMk hC)

end GeneralMultibrot.ActualPrimitiveFinitePointStep
