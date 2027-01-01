/- Exact finite concatenation of genuine cap paths and their
relative classes. Every join uses its literal intermediate
lifted endpoint. This is not an abelian winding comparison;
the order of all raw cap channels is retained. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Function Topology Metric
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 1800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

def capChain (a:ℂ)(g:ℕ→ℝ→ℂ):ℕ→ℝ→ℂ
  | 0 =>fun _=>a
  | n + 1 =>join (capChain a g n) (g n)

theorem actual_cap_chain_full_path {O:Set ℂ}{n:ℕ}(x:ℕ→ℂ)
    (g:ℕ→ℝ→ℂ)(hx:x 0∈O)
    (hg:∀k<n,FullPath O (x k) (x (k+1)) (g k)):
    FullPath O (x 0) (x n) (capChain (x 0) g n):=by
  have H:∀k≤n,FullPath O (x 0) (x k) (capChain (x 0) g k):=by
    intro k
    induction k with
    | zero=>intro _;exact ⟨continuousOn_const,fun _ _=>hx,rfl,rfl⟩
    | succ k ih=>
      intro hk
      exact (ih (by omega)).cat (hg k (by omega))
  exact H n le_rfl

theorem capChain_comp (Φ:ℂ→ℂ)(a:ℂ)(g:ℕ→ℝ→ℂ)(n:ℕ):
    Φ∘capChain a g n=capChain (Φ a) (fun k=>Φ∘g k) n:=by
  induction n with
  | zero=>rfl
  | succ k ih=>
    change Φ∘join (capChain a g k) (g k)=join (capChain (Φ a) (fun k=>Φ∘g k) k) (Φ∘g k)
    rw[←ih]
    funext t
    by_cases e:t≤1/2
    · simp only[Function.comp_apply,join,if_pos e]
    · simp only[Function.comp_apply,join,if_neg e]

/-- Each exact constituent relative class is sufficient for the
whole nonabelian finite chain, with the genuine intermediate
physical endpoint retained. -/
theorem actual_finite_cap_chain_transport {O O':Set ℂ}{n:ℕ}
    (x y:ℕ→ℂ)(g h:ℕ→ℝ→ℂ)(Q:ℂ→ℂ)
    (hx:x 0∈O)(hy:y 0∈O')(hQ0:Q (x 0)=y 0)
    (hg:∀k<n,FullPath O (x k) (x (k+1)) (g k))
    (hh:∀k<n,FullPath O' (y k) (y (k+1)) (h k))
    (hClass:∀k<n,Lnd O' (Q∘g k) (h k)):
    Lnd O' (Q∘capChain (x 0) g n) (capChain (y 0) h n):=by
  rw[capChain_comp,hQ0]
  have hG(k:ℕ)(hk:k≤n):FullPath O (x 0) (x k) (capChain (x 0) g k):=
    actual_cap_chain_full_path x g hx (fun j hj=>hg j (hj.trans_le hk))
  have H:∀k≤n,Lnd O' (capChain (y 0) (fun k=>Q∘g k) k) (capChain (y 0) h k):=by
    intro k
    induction k with
    | zero=>intro _;exact Lnd.refl continuousOn_const (fun _ _=>hy)
    | succ k ih=>
      intro hk
      have he:capChain (y 0) (fun k=>Q∘g k) k 1=(Q∘g k) 0:=by
        rw[←hQ0,←capChain_comp]
        change Q (capChain (x 0) g k 1)=Q (g k 0)
        rw[(hG k (by omega)).2.2.2,(hg k (by omega)).2.2.1]
      exact (ih (by omega)).cat (hClass k (by omega)) he
  exact H n le_rfl

/-- Any finite sequence of raw caps in the same chosen B8
lifted disk connecting u to v gives the exact class of the two
physical arms to a common disk mark. The chain can surround
arbitrarily many genuine sectors; no degree-two reduction. -/
theorem actual_same_disk_arms_finite_cap_chain {O:Set ℂ}{Φ:ℂ→ℂ}
    {n:ℕ}(x:ℕ→ℂ)(g:ℕ→ℝ→ℂ){w:ℂ}{α β:ℝ→ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hMap:MapsTo Φ 𝔻 O)
    (hx:x 0∈𝔻)(hg:∀k<n,FullPath 𝔻 (x k) (x (k+1)) (g k))
    (hα:FullPath 𝔻 (x 0) w α)(hβ:FullPath 𝔻 (x n) w β):
    Lnd O (join (Φ∘α) (reversePath (Φ∘β)))
      (capChain (Φ (x 0)) (fun k=>Φ∘g k) n):=by
  rw[←capChain_comp]
  exact actual_same_disk_arms_cap_class hΦ hMap hα hβ (actual_cap_chain_full_path x g hx hg)

end GeneralMultibrot.ActualB13LandedPathClass
