/-
Exact finite itinerary through a physical finite island system.
Starting with all actual contact times in consecutive order,
retain the open exterior gaps, allowing arbitrarily many revisits
and tangential singleton contacts. Every intervening block is
in one true closed island. This constructs the literal Wk record
used by the checked KL first-hit rectangle/route count.
-/
module
public import GeneralMultibrot.RouteOrderC

@[expose] public section
noncomputable section
open Set Filter Topology Function Finset
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualFiniteIslandWalk
set_option maxHeartbeats 6000000

variable {X Isl:Type} [TopologicalSpace X]

def FreeGap (A:Arch X Isl) (γ:ℝ→X) (t:ℕ→ℝ) (i:ℕ):Prop:=
  ∀y∈Ioo (t i) (t (i+1)),∀J,γ y∉A.isle J

/-- Consecutive non-exterior gaps stay within one island, including
all their intermediate contact endpoints. -/
theorem nonfree_block {A:Arch X Isl} {γ:ℝ→X} {t:ℕ→ℝ} {l:ℕ→Isl} {N:ℕ}
    (hT:StrictMonoOn t (Set.Iic N))
    (hAt:∀i≤N,γ (t i)∈A.isle (l i))
    (hAlt:∀i<N,FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (l i)))
    {i j:ℕ} (hij:i≤j) (hj:j≤N)
    (hn:∀k,i≤k→k<j→¬FreeGap A γ t k):
    l j=l i∧MapsTo γ (Icc (t i) (t j)) (A.isle (l i)):=by
  induction j,hij using Nat.le_induction with
  | base=>
    refine ⟨rfl,?_⟩
    intro y hy
    rw [show y=t i from le_antisymm hy.2 hy.1]
    exact hAt i hj
  | succ j hij ih=>
    obtain ⟨hL,hPrev⟩:=ih (by omega) (fun k hk hk' =>hn k hk (by omega))
    have hJ:j<N:=by omega
    have hNew:MapsTo γ (Icc (t j) (t (j+1))) (A.isle (l j)):=(hAlt j hJ).resolve_left (hn j hij (by omega))
    have hLe:t j≤t (j+1):=(hT (show j≤N from by omega) (show j+1≤N from hj) (by omega)).le
    have hL':l (j+1)=l j:=A.disj _ _ _ (hAt _ hj) (hNew ⟨hLe,le_rfl⟩)
    refine ⟨hL'.trans hL,?_⟩
    intro y hy
    rcases le_or_gt y (t j) with h|h
    · exact hPrev ⟨hy.1,h⟩
    · rw [←hL]
      exact hNew ⟨h.le,hy.2⟩

/-- Actual finite walk, retaining all true exterior segments in
the original order. There is no bound on how often an island is
revisited. Both initial and terminal islands are only met at their
respective endpoints. -/
theorem finite_partition_walk {A:Arch X Isl} {γ:ℝ→X} {t:ℕ→ℝ} {l:ℕ→Isl} {N:ℕ}
    (hN:0<N) (hT:StrictMonoOn t (Set.Iic N))
    (hAt:∀i≤N,γ (t i)∈A.isle (l i))
    (hAlt:∀i<N,FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (l i)))
    (hCont:ContinuousOn γ (Icc (t 0) (t N)))
    (hW:MapsTo γ (Icc (t 0) (t N)) A.W)
    (hStart:∀y∈Ioo (t 0) (t N),γ y∉A.isle (l 0))
    (hEnd:∀y∈Ioo (t 0) (t N),γ y∉A.isle (l N)):
    ∃m:ℕ,∃v:ℕ→Option Isl,∃c d:ℕ→ℝ,Wk A v m γ c d∧
      c 0=t 0∧d (m-1)=t N∧v 0=some (l 0)∧v m=some (l N)∧
      (∀n<m,∃i<N,c n=t i∧d n=t (i+1)∧FreeGap A γ t i):=by
  classical
  have hMono:MonotoneOn t (Set.Iic N):=hT.monotoneOn
  have hFirst:FreeGap A γ t 0:=by
    rcases hAlt 0 hN with h|h
    · exact h
    · exfalso
      have h01:t 0<t 1:=hT (show 0≤N from by simp) (show 1≤N from by omega) (by omega)
      have h1N:t 1≤t N:=hMono (show 1≤N from by omega) (show N≤N from le_rfl) (by omega)
      let y:ℝ:=(t 0+t 1)/2
      exact hStart y ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩ (h ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩)
  have hLast:FreeGap A γ t (N-1):=by
    have hi:N-1<N:=by omega
    rcases hAlt (N-1) hi with h|h
    · exact h
    · exfalso
      have hI:N-1+1=N:=by omega
      rw [hI] at h
      have hlt:t (N-1)<t N:=hT (show N-1≤N from by omega) (show N≤N from le_rfl) hi
      have h0:t 0≤t (N-1):=hMono (show 0≤N from by simp) (show N-1≤N from by omega) (by omega)
      have hLabel:l N=l (N-1):=A.disj _ _ _ (hAt N le_rfl) (h ⟨hlt.le,le_rfl⟩)
      let y:ℝ:=(t (N-1)+t N)/2
      apply hEnd y ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩
      rw [hLabel]
      exact h ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩
  let G:Finset ℕ:=(range N).filter (fun i=>FreeGap A γ t i)
  let m:=G.card
  have hG0:0∈G:=mem_filter.2 ⟨mem_range.2 hN,hFirst⟩
  have hGN:N-1∈G:=mem_filter.2 ⟨mem_range.2 (by omega),hLast⟩
  have hm:0<m:=card_pos.2 ⟨0,hG0⟩
  let E:=G.orderEmbOfFin (rfl:G.card=m)
  let e:ℕ→ℕ:=fun n=>if hn:n<m then E ⟨n,hn⟩ else N
  have heG(n:ℕ)(hn:n<m):e n∈G:=by
    simp only [e,hn,dite_true];exact G.orderEmbOfFin_mem rfl _
  have heLt(n:ℕ)(hn:n<m):e n<N:=(mem_range.1 ((mem_filter.1 (heG n hn)).1))
  have heFree(n:ℕ)(hn:n<m):FreeGap A γ t (e n):=(mem_filter.1 (heG n hn)).2
  have heInc(i j:ℕ)(hi:i<m)(hj:j<m)(hij:i<j):e i<e j:=by
    simp only [e,hi,hj,dite_true]
    exact E.strictMono (show (⟨i,hi⟩:Fin m)<⟨j,hj⟩ from hij)
  have heSurj(k:ℕ)(hk:k∈G):∃n<m,e n=k:=by
    have hR:range E=(G:Set ℕ):=G.range_orderEmbOfFin rfl
    obtain ⟨i,hi⟩:=hR.symm ▸ (show k∈(G:Set ℕ) from hk)
    refine ⟨i,i.isLt,?_⟩
    change (if h:i.val<m then E ⟨i.val,h⟩ else N)=k
    rw [dif_pos i.isLt];exact hi
  have he0:e 0=0:=by
    obtain ⟨n,hn,he⟩:=heSurj 0 hG0
    by_cases hn0:n=0
    · simpa [hn0] using he
    · have hlt:=heInc 0 n hm hn (by omega)
      omega
  have heLast:e (m-1)=N-1:=by
    obtain ⟨n,hn,he⟩:=heSurj (N-1) hGN
    by_cases hnLast:n=m-1
    · simpa [hnLast] using he
    · have hlt:=heInc n (m-1) hn (by omega) (by omega)
      have hbound:=heLt (m-1) (by omega)
      omega
  have hBetween(n:ℕ)(hn:n+1<m):
      l (e (n+1))=l (e n+1)∧MapsTo γ (Icc (t (e n+1)) (t (e (n+1)))) (A.isle (l (e n+1))):=by
    have hInc:=heInc n (n+1) (by omega) hn (by omega)
    apply nonfree_block hT hAt hAlt (by omega) (heLt (n+1) hn).le
    intro k hk hk' hFree
    have hkN:k<N:=hk'.trans (heLt _ hn)
    obtain ⟨j,hj,he⟩:=heSurj k (mem_filter.2 ⟨mem_range.2 hkN,hFree⟩)
    have h1:n<j:=by
      by_contra! h1
      rcases eq_or_lt_of_le h1 with eq|lt
      · subst j;omega
      · have :=heInc j n hj (by omega) lt;omega
    have h2:j<n+1:=by
      by_contra! h2
      rcases eq_or_lt_of_le h2 with eq|lt
      · subst j;omega
      · have :=heInc (n+1) j hn hj lt;omega
    omega
  let c:ℕ→ℝ:=fun n=>t (e n)
  let d:ℕ→ℝ:=fun n=>t (e n+1)
  let v:ℕ→Option Isl:=fun n=>if n<m then some (l (e n)) else some (l N)
  have hc0:c 0=t 0:=by simp [c,he0]
  have hdN:d (m-1)=t N:=by dsimp [d];rw [heLast,show N-1+1=N by omega]
  have hv0:v 0=some (l 0):=by simp [v,hm,he0]
  have hvM:v m=some (l N):=by simp [v]
  refine ⟨m,v,c,d,?_,hc0,hdN,hv0,hvM,fun n hn=>⟨e n,heLt n hn,rfl,rfl,heFree n hn⟩⟩
  refine ⟨hm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    exact hT (show e n≤N from (heLt _ hn).le) (show e n+1≤N from by have:=heLt n hn;omega) (by omega)
  · intro n hn
    have hInc:=heInc n (n+1) (by omega) hn (by omega)
    exact hMono (show e n+1≤N from by have:=heLt n (by omega);omega)
      (show e (n+1)≤N from (heLt _ hn).le) (by omega)
  · intro n hn
    exact ⟨l (e n),by simp [v,hn],hAt _ (heLt _ hn).le⟩
  · intro n hn
    refine ⟨l (e n+1),?_,hAt _ (by have:=heLt n hn;omega)⟩
    by_cases h:n+1<m
    · simp [v,h,(hBetween n h).1]
    · have heq:n=m-1:=by omega
      rw [heq,heLast,show N-1+1=N by omega]
      simp [v,show ¬m-1+1<m by omega]
  · intro n hn;exact heFree n hn
  · intro n hn y hy J hJ
    have hmem:γ y∈A.isle (l (e n+1)):=(hBetween n hn).2 hy
    have heq:J=l (e n+1):=A.disj _ _ _ hJ hmem
    simp [v,hn,(hBetween n hn).1,heq]
  · rwa [hc0,hdN]
  · rw [hc0,hdN];exact hW
  · rw [hc0,hdN,hv0]
    intro y hy J hJ heq
    exact hStart y hy (Option.some.inj heq ▸ hJ)

/-- First-hit prefixes retain all genuine finite walk conditions. -/
theorem walk_prefix {A:Arch X Isl} {γ:ℝ→X} {v:ℕ→Option Isl} {c d:ℕ→ℝ} {m k:ℕ}
    (W:Wk A v m γ c d) (hk:0<k) (hkm:k≤m):Wk A v k γ c d:=by
  have hLast:d (k-1)≤d (m-1):=W.d_mono (by omega) (by have:=W.pos;omega)
  have hSub:Icc (c 0) (d (k-1))⊆Icc (c 0) (d (m-1)):=Icc_subset_Icc le_rfl hLast
  refine ⟨hk,fun n hn=>W.lt _ (hn.trans_le hkm),fun n hn=>W.le _ (hn.trans_le hkm),
    fun n hn=>W.mem_c _ (hn.trans_le hkm),fun n hn=>W.mem_d _ (hn.trans_le hkm),
    fun n hn=>W.free _ (hn.trans_le hkm),fun n hn=>W.pass _ (hn.trans_le hkm),
    W.cont.mono hSub,fun y hy=>W.mem_W _ (hSub hy),fun y hy=>W.noret _ ⟨hy.1,hy.2.trans_le hLast⟩⟩

end GeneralMultibrot.ActualFiniteIslandWalk
