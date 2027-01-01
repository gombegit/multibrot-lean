/- Exact finite-depth physical descendants of the genuine marked
variable-period tower. All descendant indices are literal residues.
Use the checked separated sibling packing and actual nested ordinary
collar inclusion, without assuming abstract diameter shrink. -/
module
public import GeneralMultibrot.ActualPhaseABoundedMetricTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPhaseABoundedMetricTower
set_option maxHeartbeats 4200000

namespace Tower
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)

/-- The ancestor's physical index is its actual residue, not a
separately chosen label. The same formula gives a genuine continuation
after the prescribed finite depth (the zero relative child). -/
def residue (n l:ℕ)(a:Fin (T.p (n+l)))(j:ℕ):Fin (T.p (n+j)):=
  ⟨a.val%T.p (n+j),Nat.mod_lt _ (T.p_pos (n+j))⟩

lemma residue_last (n l:ℕ)(a:Fin (T.p (n+l))):T.residue n l a l=a:=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

lemma residue_child (n l:ℕ)(a:Fin (T.p (n+l)))(j:ℕ):
    ∃k:Fin (T.q (n+j)),T.child (n+j) (T.residue n l a j) k=T.residue n l a (j+1):=by
  let u:=T.residue n l a (j+1)
  obtain ⟨i,k,he⟩:=childPhase_surjective_pair (p:=T.p (n+j)) (q:=T.q (n+j)) u
  have hMod:(T.p (n+j))∣T.p (n+(j+1)):=dvd_mul_right _ _
  have hi:i=T.residue n l a j:=Fin.ext (by
    calc
      i.val=(childPhase i k).val%T.p (n+j):=(childPhase_mod_parent i k).symm
      _=u.val%T.p (n+j):=by rw[he]
      _=a.val%T.p (n+j):=Nat.mod_mod_of_dvd _ hMod
      _=(T.residue n l a j).val:=rfl)
  rw[hi] at he
  exact ⟨k,he⟩

end Tower

namespace Metrics
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}{T:Tower hd c b B}{δ R γ:ℝ}(M:Metrics T δ R γ)
include M

lemma positive_level_collars {n:ℕ}(hn:0<n):
    Pairwise (Disjoint on fun i:Fin (T.p n)=>roundInside (T.K n i) (T.θ n i) R):=by
  cases n with
  | zero=>omega
  | succ n=>exact M.allCollars n

lemma positive_level_separation {n:ℕ}(hn:0<n){i j:Fin (T.p n)}(hne:i≠j)
    {x y:ℂ}(hx:x∈T.K n i)(hy:y∈T.K n j):γ*Metric.diam (T.K n i)≤dist x y:=by
  cases n with
  | zero=>omega
  | succ n=>exact M.allSeparation n i j hne x hx y hy

/-- Along any literal residue descendant, true adjacent inclusions and
uniform lower relative diameters iterate exactly. -/
theorem actual_residue_descendant_nesting (hδ:0≤δ)(n l:ℕ)(a:Fin (T.p (n+l))):
    T.K (n+l) a⊆T.K n (T.residue n l a 0)∧
      δ^l*Metric.diam (T.K n (T.residue n l a 0))≤Metric.diam (T.K (n+l) a):=by
  let K:=fun j:ℕ=>T.K (n+j) (T.residue n l a j)
  have hStep(j:ℕ):K (j+1)⊆K j∧δ*Metric.diam (K j)≤Metric.diam (K (j+1)):=by
    obtain ⟨k,hk⟩:=T.residue_child n l a j
    change T.K (n+j+1) (T.residue n l a (j+1))⊆T.K (n+j) (T.residue n l a j)∧
      δ*Metric.diam (T.K (n+j) (T.residue n l a j))≤Metric.diam (T.K (n+j+1) (T.residue n l a (j+1)))
    rw[←hk]
    exact ⟨M.nest _ _ _,M.diamLower _ _ _⟩
  have hNest:Antitone K:=antitone_nat_of_succ_le (fun j=>(hStep j).1)
  have hLower(j:ℕ):δ^j*Metric.diam (K 0)≤Metric.diam (K j):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw[pow_succ,show δ^j*δ*Metric.diam (K 0)=δ*(δ^j*Metric.diam (K 0)) by ring]
      exact (mul_le_mul_of_nonneg_left ih hδ).trans (hStep j).2
  have hLast:K l=T.K (n+l) a:=by dsimp[K];rw[T.residue_last n l a]
  have hN:=hNest (Nat.zero_le l)
  have hL:=hLower l
  rw[hLast] at hN hL
  exact ⟨hN,hL⟩

/-- Uniform depth-l contraction of each genuine physical descendant,
using a uniformly comparable real sibling at EVERY step and the
already verified planar separated-center packing theorem. -/
theorem actual_residue_descendant_diameter_shrink (hc:c∈RepellingInfinite d)
    (hδ:0<δ)(hγ:0<γ){τ:ℝ}(hτ:0<τ){l:ℕ}(hLen:(1+3/(γ*δ*τ))^2<(l:ℝ))
    (n:ℕ)(a:Fin (T.p (n+l))):
    Metric.diam (T.K (n+l) a)<τ*Metric.diam (T.K n (T.residue n l a 0)):=by
  classical
  let K:=fun j:ℕ=>T.K (n+j) (T.residue n l a j)
  have hNest:Antitone K:=antitone_nat_of_succ_le (by
    intro j
    obtain ⟨k,hk⟩:=T.residue_child n l a j
    change T.K (n+j+1) (T.residue n l a (j+1))⊆T.K (n+j) (T.residue n l a j)
    rw[←hk]
    exact M.nest _ _ _)
  have hSib(j:ℕ):∃B:Set ℂ,B.Nonempty∧B⊆K j∧δ*Metric.diam (K j)≤Metric.diam B∧
      ∀x∈B,∀y∈K (j+1),γ*Metric.diam B≤dist x y:=by
    obtain ⟨k,hk⟩:=T.residue_child n l a j
    let q:=T.q (n+j)
    have hq:2≤q:=(T.qBound (n+j)).1
    let k₀:Fin q:=⟨0,by omega⟩
    let k₁:Fin q:=⟨1,by omega⟩
    let k':Fin q:=if k=k₀ then k₁ else k₀
    have hk':k'≠k:=by
      dsimp[k']
      split_ifs with he
      · rw[he];intro H;have:=congrArg Fin.val H;change 1=0 at this;omega
      · exact Ne.symm he
    let B:=T.K (n+j+1) (T.child (n+j) (T.residue n l a j) k')
    have hGeo:=T.flower_geometry hc (n+j+1) (T.child (n+j) (T.residue n l a j) k')
    refine ⟨B,hGeo.2.2.2.nonempty,M.nest _ _ _,M.diamLower _ _ _,?_⟩
    intro x hx y hy
    have hy':y∈T.K (n+j+1) (T.child (n+j) (T.residue n l a j) k):=by
      rw[hk];exact hy
    exact M.separation (n+j) _ k' k hk' x hx y hy'
  choose B hB using hSib
  have hGeo:=T.flower_geometry hc n (T.residue n l a 0)
  have H:=actual_nested_sibling_diameter_shrink (K:=K) (B:=B) hGeo.1.isBounded hGeo.2.2.2 hNest
    hδ hγ hτ hLen (fun j _=>hB j)
  change Metric.diam (T.K (n+l) (T.residue n l a l))<τ*Metric.diam (T.K n (T.residue n l a 0)) at H
  rwa[T.residue_last n l a] at H

/-- Distinct genuine physical descendants are separated in absolute
physical distance by γ times their diameter. The lower diameter
comparison also supplies an explicit ancestor-relative lower bound. -/
theorem actual_residue_descendants_separated (hδ:0≤δ)(hγ:0≤γ){l:ℕ}(hl:0<l)
    (n:ℕ){a a':Fin (T.p (n+l))}(hne:a≠a') {x y:ℂ}(hx:x∈T.K (n+l) a)(hy:y∈T.K (n+l) a'):
    γ*(δ^l*Metric.diam (T.K n (T.residue n l a 0)))≤dist x y:=by
  exact (mul_le_mul_of_nonneg_left (M.actual_residue_descendant_nesting hδ n l a).2 hγ).trans
    (M.positive_level_separation (by omega:0<n+l) hne hx hy)

/-- At every sufficiently large fixed depth, the entire ACTUAL
ordinary collar of each descendant is inside the chosen smaller
ordinary collar of its actual residue ancestor. -/
theorem actual_residue_deep_ordinary_inclusion (hc:c∈RepellingInfinite d)
    (hδ:0<δ)(hγ:0<γ){R₁ S₁ L:ℝ}(hR₁:1<R₁)(hS₁:1<S₁)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃k:ℕ,0<k∧∀l≥k,∀n (a:Fin (T.p (n+l))),
      roundInside (T.K (n+l) a) (T.θ (n+l) a) S₁⊆
      roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) R₁:=by
  let ε:=Real.exp (-(2*π*roundEnergyBound R₁ L+1))
  let τ:=ε/(4*S₁)
  have hε:0<ε:=Real.exp_pos _
  have hτ:0<τ:=by dsimp[τ];positivity
  obtain ⟨k,hk⟩:=exists_nat_gt ((1+3/(γ*δ*τ))^2)
  refine ⟨k,?_,?_⟩
  · by_contra! h0
    have hk0:k=0:=by omega
    rw[hk0,Nat.cast_zero] at hk
    exact (not_lt_of_ge (sq_nonneg _)) hk
  intro l hl n a
  have hLen:(1+3/(γ*δ*τ))^2<(l:ℝ):=hk.trans_le (by exact_mod_cast hl)
  have hShrink:=M.actual_residue_descendant_diameter_shrink hc hδ hγ hτ hLen n a
  have hA:=T.flower_geometry hc n (T.residue n l a 0)
  have hD:=T.flower_geometry hc (n+l) a
  have hAD:0<Metric.diam (T.K n (T.residue n l a 0)):=Metric.diam_pos hA.2.2.2 hA.1.isBounded
  have hSmall:Metric.diam (T.K (n+l) a)*S₁<Metric.diam (T.K n (T.residue n l a 0))*ε/2:=by
    have H:=mul_lt_mul_of_pos_right hShrink (zero_lt_one.trans hS₁)
    have he:τ*Metric.diam (T.K n (T.residue n l a 0))*S₁=Metric.diam (T.K n (T.residue n l a 0))*ε/4:=by
      dsimp[τ];field_simp [ne_of_gt (zero_lt_one.trans hS₁)] <;>ring
    rw[he] at H
    nlinarith [mul_pos hAD hε]
  exact actual_round_nested_disk_inclusion hA.1 hA.2.1 hA.2.2.2 hD.1 hD.2.2.2
    (M.actual_residue_descendant_nesting hδ.le n l a).1 (T.exterior n (T.residue n l a 0)) (T.exterior (n+l) a)
    hR₁ hS₁ hL0 hL hSmall

end Metrics
end GeneralMultibrot.ActualPhaseABoundedMetricTower
