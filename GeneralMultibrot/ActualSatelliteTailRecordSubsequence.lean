/- Record selection on an actual satellite tail after an arbitrary fixed physical center. -/
module
public import GeneralMultibrot.ActualSatelliteRecordSubsequence
public import GeneralMultibrot.UnboundedActualTailDelay
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualSatelliteRecordSubsequence
open UnboundedActualDelayChain UnboundedActualTailDelay
set_option maxHeartbeats 1200000
theorem actual_tail_prefix {d:ℕ}
    (n q:ℕ→ℕ)(c:ℕ→ℂ)(hc:IsCenter d (c 0) (n 0))
    (hN:∀ j,n (j+1)=n j*q j)
    (hL:∀ j,Link d (n j) (q j) (c j) (c (j+1))):
    ∀ Q j:ℕ,(∀ i<j,q i≤Q)→Tail d Q (n 0) (c 0) (n j) (c j):=by
  intro Q j
  induction j with
  | zero=>
    intro _
    exact Tail.base hc
  | succ j ih=>
    intro h
    have hPrev:=ih (fun i hi=>h i (by omega))
    rw [hN j]
    exact Tail.sat hPrev (hL j) (h j (by omega))

theorem actual_unbounded_tail_record_links {d:ℕ}
    (n q:ℕ→ℕ)(c:ℕ→ℂ)(hc:IsCenter d (c 0) (n 0))
    (hN:∀ j,n (j+1)=n j*q j)
    (hL:∀ j,Link d (n j) (q j) (c j) (c (j+1)))
    (hU:∀ b:ℕ,∃ j:ℕ,b<q j)(Q₀ m:ℕ):
    ∃ j:ℕ,m≤j∧Q₀≤q (j+1)∧
      (∀ i<j+1,q i<q (j+1))∧
      Tail d (q (j+1)) (n 0) (c 0) (n j) (c j)∧
      Link d (n j) (q j) (c j) (c (j+1))∧
      Link d (n j*q j) (q (j+1)) (c (j+1)) (c (j+2)):=by
  obtain ⟨N,hNpos,hQ,hRec⟩:=actual_exists_late_record hU (m+1) Q₀
  let j:=N-1
  have hj:j+1=N:=by dsimp [j];omega
  have hjm:m≤j:=by dsimp [j];omega
  have hRec':∀ i<j+1,q i<q (j+1):=by rw [hj];exact hRec
  have hQ':Q₀≤q (j+1):=by rw [hj];exact hQ
  have hChain:=actual_tail_prefix n q c hc hN hL (q (j+1)) j
    (fun i hi=>(hRec' i (by omega)).le)
  have hNext:=hL (j+1)
  rw [hN j,show j+1+1=j+2 by omega] at hNext
  exact ⟨j,hjm,hQ',hRec',hChain,hL j,hNext⟩

end GeneralMultibrot.ActualSatelliteRecordSubsequence
