/-  Literal residue-sharing of a physical metric block. The chosen
τ at each genuine descendant is reused, with exactly the same
universal cover and bound, by every access ending at that descendant.
This is a construction, not an equality inferred from arbitrary paths. -/
module
public import GeneralMultibrot.ActualB14SidePhysicalChildCardBound
public import GeneralMultibrot.ActualB14UniformSewnMetricConsumer
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2400000

variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l bound:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l bound δ)(M:ActualSideMetrics hd c p l r Λ R C δ)

/-- Keep the actual geometric χ,ρ and σ and regularize only τ's
indexing at the genuine terminal bush, before choosing outer ω. -/
def actualResidueSideMetrics:ActualSideMetrics hd c p l r Λ R C δ:={
  M with
  τ:=fun j k=>M.τ j (k%p (l*(j+1)))
  τ_pth:=by
    intro j k hk
    let v:=k%p (l*(j+1))
    have hv:v<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos B _)
    have hV:v<p (l*(j+1)+1):=hv.trans_le (B.mono.monotone (Nat.le_succ _))
    have hD:p (l*j)∣p (l*(j+1)):=actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.le_succ j))
    have h:=M.τ_pth j v hV
    have he:v%p (l*j)=k%p (l*j):=Nat.mod_mod_of_dvd k hD
    rw[he,Nat.mod_eq_of_lt hv] at h
    exact h
  τ_bdd:=by
    intro j i hi
    obtain ⟨P,hP,h0,hU⟩:=M.τ_bdd j i hi
    refine ⟨P,hP,h0,?_⟩
    intro k hk
    let v:=k%p (l*(j+1))
    have hv:v<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos B _)
    have hV:v<p (l*(j+1)+1):=hv.trans_le (B.mono.monotone (Nat.le_succ _))
    have hD:p (l*j)∣p (l*(j+1)):=actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.le_succ j))
    have he:v%p (l*j)=k%p (l*j):=Nat.mod_mod_of_dvd k hD
    exact hU v ⟨hV,he.trans hk.2⟩
}

theorem actual_residue_side_tau_literal (j k:ℕ):
    (actualResidueSideMetrics B M).τ j k =
      (actualResidueSideMetrics B M).τ j (k%p (l*(j+1))) :=by
  change M.τ j (k%p (l*(j+1)))=M.τ j ((k%p (l*(j+1)))%p (l*(j+1)))
  rw[Nat.mod_mod]

/-- For each representative the actual path is retained unchanged. -/
theorem actual_residue_side_tau_representative {j k:ℕ}(hk:k<p (l*(j+1))):
    (actualResidueSideMetrics B M).τ j k=M.τ j k:=by
  change M.τ j (k%p (l*(j+1)))=M.τ j k
  rw[Nat.mod_eq_of_lt hk]

theorem actual_side_shared_tau_from_constructed_metric
    (U:ActualGeneralSide hd c p l r Λ R C δ)
    (hM:U.toActualSideMetrics=actualResidueSideMetrics B M):ActualSharedTau U:=by
  intro j k hk
  change U.toActualSideMetrics.τ j k=U.toActualSideMetrics.τ j (k%p (l*(j+1)))
  rw[hM]
  exact actual_residue_side_tau_literal B M j k

end GeneralMultibrot.ActualB14PieceQc
