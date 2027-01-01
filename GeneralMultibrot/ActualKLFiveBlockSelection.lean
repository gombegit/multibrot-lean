/-
The true m+1 consecutive W0 visits of a KL window meet at most
two adjacent of the five full segments when each full segment
has more than m visits. At least half the selected orbit lies
in ONE segment, with left endpoint excluded to ensure a
noncritical analytic push-forward tail.
-/
module
public import GeneralMultibrot.ActualKLConsecutiveVisits

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot GeneralMultibrot.ActualKLRelativeTravelTimes
namespace GeneralMultibrot.ActualKLFiveBlockSelection
set_option maxHeartbeats 6000000

/-- Relative clock counts are monotone under true inclusion of
absolute time windows along the same orbit. -/
theorem visits_interval_mono {d:ℕ} {c:ℂ} {B:Set ℂ} {a b c' e:ℕ}
    (hab:a ≤ b) (hbc:b ≤ c') (hce:c'≤e):
    visits d c B (criticalOrbit d c b) (c'-b) ≤ visits d c B (criticalOrbit d c a) (e-a):=by
  have h1:=visits_mono d c B (criticalOrbit d c a) (show c'-a ≤ e-a by omega)
  have he:(criticalIter d c)^[b-a] (criticalOrbit d c a)=criticalOrbit d c b:=by
    simp only [criticalOrbit,←iterate_add_apply,Nat.sub_add_cancel hab]
  have hSum:=visits_add d c B (criticalOrbit d c a) (b-a) (c'-b)
  rw [he,show b-a+(c'-b)=c'-a by omega] at hSum
  omega

theorem actual_five_block_majority {d:ℕ} {c:ℂ} {B:Set ℂ}
    (s ell:ℕ→ℕ) (m:ℕ)
    (hs:∀i < 5,s i < s (i+1))
    (hLarge:∀i < 5,m < visits d c B (criticalOrbit d c (s i)) (s (i+1)-s i))
    (hWindow:∀i ≤ m,s 0 < ell i∧ell i ≤ s 5)
    (hInc:∀i < m,ell i < ell (i+1))
    (hCount:∀i j:ℕ,i ≤ j→j ≤ m→ visits d c B (criticalOrbit d c (ell i)) (ell j-ell i)=j-i):
    ∃v:ℕ,v < 5∧
      2*((range (m+1)).filter (fun i=>s v < ell i∧ell i ≤ s (v+1))).card≥m+1:=by
  classical
  have hSMono(i j:ℕ)(hij:i ≤ j)(hj:j ≤ 5):s i ≤ s j:=by
    induction j,hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (ih (by omega)).trans ((hs j (by omega)).le)
  have hEMono(i j:ℕ)(hij:i ≤ j)(hj:j ≤ m):ell i ≤ ell j:=by
    induction j,hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (ih (by omega)).trans ((hInc j (by omega)).le)
  have hLabelEx(i:ℕ)(hi:i ≤ m):∃v:ℕ,v < 5∧s v < ell i∧ell i ≤ s (v+1):=by
    have hx:∃v:ℕ,v < 5∧ell i ≤ s (v+1):=⟨4,by omega,(hWindow i hi).2⟩
    let v:=Nat.find hx
    have hv:v < 5:=(Nat.find_spec hx).1
    have hV:ell i ≤ s (v+1):=(Nat.find_spec hx).2
    refine ⟨v,hv,?_,hV⟩
    by_cases h0:v=0
    · simpa [h0] using (hWindow i hi).1
    · by_contra! h
      have e:=Nat.find_min' hx ⟨show v-1 < 5 by omega,by simpa only [show v-1+1=v by omega] using h⟩
      omega
  let label(i:ℕ):ℕ:=if hi:i ≤ m then Classical.choose (hLabelEx i hi) else 0
  have hLabel(i:ℕ)(hi:i ≤ m):label i < 5∧s (label i) < ell i∧ell i ≤ s (label i+1):=by
    unfold label
    rw [dif_pos hi]
    exact Classical.choose_spec (hLabelEx i hi)
  let H:Finset ℕ:=(range (m+1)).image label
  have hH:H.Nonempty:=⟨label 0,mem_image.2 ⟨0,mem_range.2 (by omega),rfl⟩⟩
  let v:=H.min' hH
  have hvH:v∈H:=min'_mem _ _
  obtain ⟨i,hi,hiv⟩:=mem_image.1 hvH
  have hiM:i ≤ m:=by have:=mem_range.1 hi;omega
  have hv:v < 5:=hiv ▸ (hLabel i hiM).1
  have hMin(j:ℕ)(hj:j ≤ m):v ≤ label j:=min'_le H _ (mem_image.2 ⟨j,mem_range.2 (by omega),rfl⟩)
  have hClose(j:ℕ)(hj:j ≤ m):label j ≤ v+1:=by
    by_contra! hFar
    have hI:ell i ≤ s (v+1):=hiv ▸ (hLabel i hiM).2.2
    have hJ:s (v+2) ≤ ell j:=(hSMono _ _ (by omega) (hLabel j hj).1.le).trans (hLabel j hj).2.1.le
    have hStrict:s (v+1) < s (v+2):=hs _ (by have:=(hLabel j hj).1;omega)
    have hij:i ≤ j:=by
      by_contra! hlt
      have hM:=hEMono j i hlt.le hiM
      omega
    have hVisit:visits d c B (criticalOrbit d c (s (v+1))) (s (v+2)-s (v+1))≤
      visits d c B (criticalOrbit d c (ell i)) (ell j-ell i):=
      visits_interval_mono hI hStrict.le hJ
    have hToo:m<visits d c B (criticalOrbit d c (s (v+1))) (s (v+2)-s (v+1)):=
      hLarge (v+1) (by have:=(hLabel j hj).1;omega)
    have hW:visits d c B (criticalOrbit d c (ell i)) (ell j-ell i)=j-i:=hCount i j hij hj
    omega
  let A:Finset ℕ:=(range (m+1)).filter (fun j=>label j=v)
  let A':Finset ℕ:=(range (m+1)).filter (fun j=>label j≠v)
  have hSum:A.card+A'.card=m+1:=by
    dsimp [A,A']
    rw [card_filter_add_card_filter_not,card_range]
  by_cases hHalf:m+1 ≤ 2*A.card
  · refine ⟨v,hv,?_⟩
    have hSub:A⊆(range (m+1)).filter (fun j=>s v < ell j∧ell j ≤ s (v+1)):=by
      intro j hj
      obtain ⟨hjR,hjL⟩:=mem_filter.1 hj
      have hjM:j ≤ m:=by have:=mem_range.1 hjR;omega
      exact mem_filter.2 ⟨hjR,hjL ▸ (hLabel j hjM).2⟩
    have hCards:=Finset.card_le_card hSub
    omega
  · have hHalf':m+1 ≤ 2*A'.card:=by omega
    have hNon:A'.Nonempty:=card_pos.1 (by omega)
    obtain ⟨j,hj⟩:=hNon
    obtain ⟨hjR,hjL⟩:=mem_filter.1 hj
    have hjM:j ≤ m:=by have:=mem_range.1 hjR;omega
    have hjEq:label j=v+1:=by have:=hMin j hjM;have:=hClose j hjM;omega
    have hv':v+1 < 5:=hjEq ▸ (hLabel j hjM).1
    refine ⟨v+1,hv',?_⟩
    have hSub:A'⊆(range (m+1)).filter (fun j=>s (v+1) < ell j∧ell j ≤ s (v+1+1)):=by
      intro j hj
      obtain ⟨hjR,hjL⟩:=mem_filter.1 hj
      have hjM:j ≤ m:=by have:=mem_range.1 hjR;omega
      have hjEq:label j=v+1:=by have:=hMin j hjM;have:=hClose j hjM;omega
      exact mem_filter.2 ⟨hjR,hjEq ▸ (hLabel j hjM).2⟩
    have hCards:=Finset.card_le_card hSub
    omega

end GeneralMultibrot.ActualKLFiveBlockSelection
