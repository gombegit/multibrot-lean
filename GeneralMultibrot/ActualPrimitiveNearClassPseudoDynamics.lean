/- Reconstructed (not byte-exact; recheck required) actual pseudo-map orbit dynamics. -/
module
public import GeneralMultibrot.Base
public import Mathlib.Data.Finset.Card
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
set_option maxHeartbeats 3500000

structure AdmissibleSource (d p:ℕ)(c:ℂ) where
  E:Set ℂ
  V:Set ℂ
  openE:IsOpen E
  openV:IsOpen V
  inner:E⊆V
  zero:(0:ℂ)∈E
  phase:∀ i : ℕ,0 < i→i < p→Disjoint ((criticalIter d c)^[i] ''E) V
  ret:MapsTo ((criticalIter d c)^[p]) E V

theorem actual_compact_supported_homeo_maps {φ:ℂ≃ₜℂ}{C E:Set ℂ}
    (hCE:C⊆E)(hoff:∀w∉C,φ w=w):MapsTo φ E E:=by
  intro z hz
  by_contra h
  have he:φ (φ z)=φ z:=hoff _ (fun h'=>h (hCE h'))
  rw[φ.injective he] at h
  exact h hz

theorem actual_pseudo_source_iterate {d p:ℕ}{c:ℂ}(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{C:Set ℂ}(hCE:C⊆D.E)(hoff:∀w∉C,φ w=w):
    ∀z∈D.E,∀ i : ℕ,0 < i→i≤p→((criticalIter d c)∘φ)^[i] z=(criticalIter d c)^[i] (φ z):=by
  intro z hz i hi
  induction i,hi using Nat.le_induction with
  | base=>intro _;rfl
  | succ i hi ih=>
    intro hp
    rw[iterate_succ_apply',iterate_succ_apply',ih (by omega)]
    change criticalIter d c (φ ((criticalIter d c)^[i] (φ z)))=_
    apply congrArg (criticalIter d c)
    apply hoff
    intro hC
    exact disjoint_left.1 (D.phase i hi (by omega)) ⟨φ z,actual_compact_supported_homeo_maps hCE hoff hz,rfl⟩ (D.inner (hCE hC))

theorem actual_pseudo_phase_separated {d p:ℕ}{c:ℂ}(hp:0<p)(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{C K:Set ℂ}(hCE:C⊆D.E)(hoff:∀w∉C,φ w=w)(hKE:K⊆D.E)
    (hK:IsCompact K)(hConn:IsPreconnected K)(hReturn:((criticalIter d c)∘φ)^[p] ''K=K):
    let F:=criticalIter d c∘φ
    let P:=fun i:ℕ=>F^[i] ''K
    (∀i,IsCompact (P i)∧IsPreconnected (P i))∧(∀i,F ''P i=P (i+1))∧
    (∀i,P (p+i)=P i)∧∀i<p,∀j<p,i≠j→Disjoint (P i) (P j):=by
  let f:=criticalIter d c
  let F:ℂ→ℂ:=f∘φ
  let P:=fun i:ℕ=>F^[i] ''K
  have hFc:Continuous F:=(by unfold f criticalIter;fun_prop:Continuous f).comp φ.continuous
  have hStep:∀i,F ''P i=P (i+1):=by
    intro i
    change F '' (F^[i] '' K)=F^[Nat.succ i] '' K
    rw[←image_comp,iterate_succ']
  have hPer:∀i,P (p+i)=P i:=by
    intro i;dsimp[P];rw[Nat.add_comm,iterate_add, image_comp,hReturn]
  have h0:P 0=K:=by simp[P]
  have h0Dis:∀ i : ℕ, 0 < i → i < p → Disjoint (P i) K:=by
    intro i hi hip
    apply disjoint_left.2
    rintro z ⟨w,hw,rfl⟩ hz
    have hE:f^[i] (φ w)∈f^[i] ''D.E:=mem_image_of_mem _ (actual_compact_supported_homeo_maps hCE hoff (hKE hw))
    rw[actual_pseudo_source_iterate D hCE hoff w (hKE hw) i hi hip.le] at hz
    exact disjoint_left.1 (D.phase i hi hip) hE (D.inner (hKE hz))
  have hShift(i j:ℕ):F^[j] ''P i=P (i+j):=by dsimp[P];rw[←image_comp,←iterate_add,Nat.add_comm]
  have hLT:∀ i < p, ∀ j < p, i < j → Disjoint (P i) (P j):=by
    intro i hi j hj hij
    apply disjoint_left.2
    intro z hz hz'
    have hP:F^[p-j] z∈P (i+(p-j)):=by rw[←hShift];exact mem_image_of_mem _ hz
    have hQ:F^[p-j] z∈P (j+(p-j)):=by rw[←hShift];exact mem_image_of_mem _ hz'
    rw[show j+(p-j)=p by omega,show p=p+0 from (Nat.add_zero _).symm,hPer,h0] at hQ
    exact disjoint_left.1 (h0Dis _ (by omega) (by omega)) hP hQ
  exact ⟨fun i=>⟨hK.image (hFc.iterate i),hConn.image _ (hFc.iterate i).continuousOn⟩,hStep,hPer,
    fun i hi j hj hn=>if hij:i<j then hLT i hi j hj hij else (hLT j hj i hi (by omega)).symm⟩

/-- Each correction-support visit is at least p iterates after the
previous visit, even for an arbitrary escaping physical starting point. -/
lemma actual_pseudo_support_spacing {d p:ℕ}{c:ℂ}(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{C:Set ℂ}(hCE:C⊆D.E)(hoff:∀w∉C,φ w=w)(z:ℂ){i j:ℕ}(hij:i<j)
    (hi:((criticalIter d c∘φ)^[i]) z∈C)(hj:((criticalIter d c∘φ)^[j]) z∈C):p≤j-i:=by
  let F:=criticalIter d c∘φ
  by_contra! h
  have he:=actual_pseudo_source_iterate D hCE hoff (F^[i] z) (hCE hi) (j-i) (by omega) h.le
  rw[←iterate_add_apply,Nat.sub_add_cancel hij.le] at he
  exact disjoint_left.1 (D.phase (j-i) (by omega) h)
    ⟨φ (F^[i] z),actual_compact_supported_homeo_maps hCE hoff (hCE hi),he.symm⟩ (D.inner (hCE hj))

theorem actual_pseudo_support_visit_bound {d p:ℕ}{c:ℂ}(hp:0<p)(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{C:Set ℂ}(hCE:C⊆D.E)(hoff:∀w∉C,φ w=w)(z:ℂ)(L n:ℕ)(hn:n≤L*p):
    (open Classical in ((Finset.range n).filter (fun i=>((criticalIter d c∘φ)^[i]) z∈C)).card≤L):=by
  classical
  let F:=criticalIter d c∘φ
  let S:Finset ℕ:=(Finset.range n).filter (fun i=>F^[i] z∈C)
  have hM:∀i∈S,i/p∈Finset.range L:=by
    intro i hi
    have h1:i<n:=(Finset.mem_filter.1 hi).1 |> Finset.mem_range.1
    exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hp).2 (h1.trans_le hn))
  have hI:∀i∈S,∀j∈S,i/p=j/p→i=j:=by
    intro i hi j hj he
    by_contra hn'
    wlog h:i<j generalizing i j with hyp
    · exact hyp j hj i hi he.symm (Ne.symm hn') (by omega)
    have hSp:=actual_pseudo_support_spacing D hCE hoff z h (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h1:=Nat.div_add_mod i p
    have h2:=Nat.div_add_mod j p
    have h3:=Nat.mod_lt i hp
    have h4:=Nat.mod_lt j hp
    rw[he] at h1
    omega
  calc S.card≤(Finset.range L).card:=Finset.card_le_card_of_injOn (fun i=>i/p) hM hI
       _=L:=Finset.card_range _
end GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
