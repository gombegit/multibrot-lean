/- Actual satellite-chain records: arbitrarily late relative-period
records in a genuine sequence, with all earlier physical links bounded
by that record. No symbolic tuning sequence or artificial period. -/
module
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.ActualLimbRationalFiber
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualSatelliteRecordSubsequence
open UnboundedActualDelayChain
set_option maxHeartbeats 1200000

theorem actual_main_center {d:ℕ}(hd:2≤d):IsCenter d (0:ℂ) 1:=by
  have h:PeriodicPointOfPeriod d (0:ℂ) 0 1:=⟨by norm_num,by
    simp [orbitPoint,criticalIter,show d≠0 by omega]⟩
  have he:(minimalPeriod (criticalIter d (0:ℂ)) 0)=1:=
    Nat.dvd_one.mp (show IsPeriodicPt (criticalIter d (0:ℂ)) 1 0 from h.2).minimalPeriod_dvd
  exact he ▸ periodicPoint_minimalPeriod h

theorem actual_chain_prefix {d:ℕ}(hd:2≤d)
    (n q:ℕ→ℕ)(c:ℕ→ℂ)(hn:n 0=1)(hc:c 0=0)
    (hN:∀ j,n (j+1)=n j*q j)
    (hL:∀ j,Link d (n j) (q j) (c j) (c (j+1))):
    ∀ Q j:ℕ,(∀ i<j,q i≤Q)→Chain d Q (n j) (c j):=by
  intro Q j
  induction j with
  | zero=>
    intro _
    rw [hn,hc]
    exact Chain.main (actual_main_center hd)
  | succ j ih=>
    intro h
    have hPrev:=ih (fun i hi=>h i (by omega))
    rw [hN j]
    exact Chain.sat hPrev (hL j) (h j (by omega))

theorem actual_exists_late_record {q:ℕ→ℕ}(h:∀ b:ℕ,∃ n:ℕ,b<q n)
    (m Q₀:ℕ):∃ j:ℕ,m≤j∧Q₀≤q j∧∀ i<j,q i<q j:=by
  classical
  let b:=max Q₀ ((Finset.range m).sup q)
  have hb:=h b
  refine ⟨Nat.find hb,?_,(le_max_left _ _).trans (Nat.find_spec hb).le,fun i hi=>
    (not_lt.1 (Nat.find_min hb hi)).trans_lt (Nat.find_spec hb)⟩
  by_contra hlt
  have H:=Finset.le_sup (f:=q) (Finset.mem_range.2 (not_le.1 hlt))
  exact absurd (Nat.find_spec hb) (not_lt.2 (H.trans (le_max_right _ _)))

/-- At arbitrary large records, both the last parent attachment and
target next attachment are the actual links of the original sequence. -/
theorem actual_unbounded_record_links {d:ℕ}(hd:2≤d)
    (n q:ℕ→ℕ)(c:ℕ→ℂ)(hn:n 0=1)(hc:c 0=0)
    (hN:∀ j,n (j+1)=n j*q j)
    (hL:∀ j,Link d (n j) (q j) (c j) (c (j+1)))
    (hU:∀ b:ℕ,∃ j:ℕ,b<q j)(Q₀ m:ℕ):
    ∃ j:ℕ,m≤j∧Q₀≤q (j+1)∧
      (∀ i<j+1,q i<q (j+1))∧
      Chain d (q (j+1)) (n j) (c j)∧
      Link d (n j) (q j) (c j) (c (j+1))∧
      Link d (n j*q j) (q (j+1)) (c (j+1)) (c (j+2)):=by
  obtain ⟨N,hNpos,hQ,hRec⟩:=actual_exists_late_record hU (m+1) Q₀
  let j:=N-1
  have hj:j+1=N:=by dsimp [j];omega
  have hjm:m≤j:=by dsimp [j];omega
  have hRec':∀ i<j+1,q i<q (j+1):=by rw [hj];exact hRec
  have hQ':Q₀≤q (j+1):=by rw [hj];exact hQ
  have hChain:=actual_chain_prefix hd n q c hn hc hN hL (q (j+1)) j
    (fun i hi=>(hRec' i (by omega)).le)
  have hNext:=hL (j+1)
  rw [hN j,show j+1+1=j+2 by omega] at hNext
  exact ⟨j,hjm,hQ',hRec',hChain,hL j,hNext⟩

end GeneralMultibrot.ActualSatelliteRecordSubsequence
