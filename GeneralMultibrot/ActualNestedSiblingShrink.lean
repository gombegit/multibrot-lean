/- No long chain of genuine nested physical bushes can retain a
fixed fraction of the original diameter when each stage has a
separated sibling of uniformly comparable size. -/
module
public import GeneralMultibrot.ActualPhysicalCenterPacking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_nested_sibling_diameter_shrink {K B:ℕ→Set ℂ}{l:ℕ}
    (hK0:IsBounded (K 0))(hK0n:(K 0).Nontrivial)(hNest:Antitone K)
    {δ γ τ:ℝ}(hδ:0<δ)(hγ:0<γ)(hτ:0<τ)
    (hL:(1+3/(γ*δ*τ))^2<(l:ℝ))
    (hSib:∀j<l,(B j).Nonempty∧B j⊆K j∧δ*Metric.diam (K j)≤Metric.diam (B j)∧
      ∀x∈B j,∀y∈K (j+1),γ*Metric.diam (B j)≤dist x y):
    Metric.diam (K l)<τ*Metric.diam (K 0):=by
  let s:=Metric.diam (K 0)
  have hs:0<s:=Metric.diam_pos hK0n hK0
  by_contra! hLarge
  let t:=γ*δ*τ
  have ht:0<t:=by dsimp[t];positivity
  let r:=t*s/3
  have hr:0<r:=by dsimp[r];positivity
  obtain ⟨p,hp⟩:=hK0n.nonempty
  choose x hx using fun j:Fin l=>(hSib j.val j.isLt).1
  have hB:∀j:Fin l,dist (x j) p≤s:=by
    intro j
    have H:(x j)∈K 0:=hNest (Nat.zero_le j.val) ((hSib j.val j.isLt).2.1 (hx j))
    exact Metric.dist_le_diam_of_mem hK0 H hp
  have hOrdered:∀i j:Fin l,i.val<j.val→2*r≤dist (x i) (x j):=by
    intro i j hij
    have hKj:IsBounded (K i.val):=hK0.subset (hNest (Nat.zero_le i.val))
    have hDiam:Metric.diam (K l)≤Metric.diam (K i.val):=
      Metric.diam_mono (hNest i.isLt.le) hKj
    have hLower:δ*(τ*s)≤Metric.diam (B i.val):=
      (mul_le_mul_of_nonneg_left (hLarge.trans hDiam) hδ.le).trans (hSib i.val i.isLt).2.2.1
    have hxj:x j∈K (i.val+1):=hNest (by omega) ((hSib j.val j.isLt).2.1 (hx j))
    have hSep:γ*Metric.diam (B i.val)≤dist (x i) (x j):=
      (hSib i.val i.isLt).2.2.2 _ (hx i) _ hxj
    have hSep':t*s≤dist (x i) (x j):=by
      have hh:γ*(δ*(τ*s))≤dist (x i) (x j):=
        (mul_le_mul_of_nonneg_left hLower hγ.le).trans hSep
      convert hh using 1
      dsimp[t];ring
    exact (show 2*r≤t*s by dsimp[r]; nlinarith [mul_pos ht hs]).trans hSep'
  have hSep:∀i j:Fin l,i≠j→2*r≤dist (x i) (x j):=by
    intro i j hij
    rcases lt_or_gt_of_ne (fun he:i.val=j.val=>hij (Fin.ext he)) with h|h
    · exact hOrdered i j h
    · rw [dist_comm];exact hOrdered j i h
  have hPack:=actual_separated_center_packing hs.le hr x hB hSep
  have hLe:(l:ℝ)≤(s+r)^2/r^2:=(le_div_iff₀ (sq_pos_of_pos hr)).2 hPack
  have he:(s+r)^2/r^2=(1+3/t)^2:=by
    dsimp [r];field_simp [hs.ne',ht.ne'] <;>ring
  rw [he] at hLe
  exact (not_lt_of_ge hLe) hL

end GeneralMultibrot.ActualCircleEnergySeparation
