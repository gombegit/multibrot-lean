/-
The exponential KL travel-time lower bound in an actual fixed
base-return clock, not just in absolute polynomial time.
-/
module
public import GeneralMultibrot.ActualKLRelativeTravelTimes

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLRelativeTravelTimes
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLRelativeGrowth
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable

/-- If a positive endpoint really returns to B then the induced
return clock has at least one event. -/
theorem visits_pos_of_endpoint {d:ℕ} {c:ℂ} {B:Set ℂ} {z:ℂ} {i:ℕ}
    (hi:0 < i) (hHit:(criticalIter d c)^[i] z∈B):1≤visits d c B z i:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [visits,if_pos hHit]
  omega

theorem actual_kl_relative_growth {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    {l:ℕ} (hl:l≤(V 0).1+1):
    let count:=visits d C.Ca.a (centralPiece hd C.Ca.a (C.Ca.J C.x) R l) 0
    ∃s:ℕ→ℕ,s 0=count (r 0)∧
      (∀i:ℕ,s (i+1)=count (r (i+1))+count (t i))∧
      (∀i:ℕ,s i≤count (t i))∧(∀i:ℕ,count (t i)≤count (r (i+1)))∧
      (∀i:ℕ,2*s i≤s (i+1))∧(∀i:ℕ,2^i≤s i)∧(∀i:ℕ,2^i≤count (r (i+1))):=by
  let count:=visits d C.Ca.a (centralPiece hd C.Ca.a (C.Ca.J C.x) R l) 0
  have hVD(i:ℕ):(V (i+1)).1=(V i).1+r i+t i:=by
    have hW:=(h i).2.2.2.2.1.1
    have hA:=(h i).2.2.2.2.2.1.1
    omega
  have hVmono:Monotone (fun i=>(V i).1):=monotone_nat_of_le_succ (fun i=>by rw [hVD];omega)
  have hWL(i:ℕ):l≤(W i).1+1:=by
    have hW:=(h i).2.2.2.2.1.1
    have hMono:(V 0).1≤(V i).1:=hVmono (show 0 ≤ i by omega)
    omega
  have hT(i:ℕ):count (t i)≤count (r (i+1))∧count (r (i+1))+count (t i)≤count (t (i+1)):=
    actual_paired_kl_relative_time_inequalities hd (h i) (h (i+1)) (hWL i)
  let s:ℕ→ℕ:=fun i=>match i with | 0=>count (r 0) | i+1=>count (r (i+1))+count (t i)
  have hS(i:ℕ):s i≤count (t i):=by
    cases i with
    | zero =>
      have hK:0 < k 0:=(h 0).2.1
      have hP:r 0*k 0 < t 0:=(h 0).2.2.1
      have hh:=Nat.le_mul_of_pos_right (r 0) hK
      exact visits_mono _ _ _ _ (by omega : r 0 ≤ t 0)
    | succ j => exact (hT j).2
  have hGrow(i:ℕ):2*s i≤s (i+1):=by
    have h1:=hS i
    have h2:count (t i)≤count (r (i+1)):=(hT i).1
    change 2*s i≤count (r (i+1))+count (t i)
    omega
  have hR0:1≤count (r 0):=by
    have hRet:criticalOrbit d C.Ca.a (r 0)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1):=(h 0).2.2.2.1.1
    have hPos:0 < r 0:=by have:2≤r 0:=(h 0).1;omega
    exact visits_pos_of_endpoint hPos (actual_fixed_central_piece_antitone hd (V 0).2.ha.1 (V 0).2.hx (V 0).2.hR hl hRet)
  have hExp(i:ℕ):2^i≤s i:=by
    induction i with
    | zero => simpa [s] using hR0
    | succ i IH =>
      rw [pow_succ]
      have h2:=hGrow i
      omega
  exact ⟨s,rfl,fun _=>rfl,hS,fun i=>(hT i).1,hGrow,hExp,
    fun i=>(hExp i).trans ((hS i).trans (hT i).1)⟩

end GeneralMultibrot.ActualKLRelativeGrowth
