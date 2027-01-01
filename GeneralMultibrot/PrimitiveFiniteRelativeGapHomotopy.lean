/- Finite concatenation of genuine fixed-endpoint skipped-gap
homotopies into one enlarged island. The combined initial path is
the actual affine normalization of the full skipped interval, not
a different abstract concatenation class. -/
module
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.PrimitiveFiniteRelativeGapHomotopy
set_option maxHeartbeats 1700000
variable {X:Type}[TopologicalSpace X]
variable {S:Set X}

theorem actual_join_fixed_hom {p q r:X}{a a' b b':unitInterval→X}
    (ha:Hom S {p} {q} a a')(hb:Hom S {q} {r} b b'):
    Hom S {p} {r} (join a b) (join a' b'):=by
  obtain ⟨A,hAc,hAS,hA0,hA1,hAa,hAa'⟩:=ha.exists_map
  obtain ⟨B,hBc,hBS,hB0,hB1,hBb,hBb'⟩:=hb.exists_map
  let J:unitInterval×unitInterval→X:=fun st=>join (fun u=>A (st.1,u)) (fun u=>B (st.1,u)) st.2
  have hJ:Continuous J:=by
    unfold J RouteOrder.join
    refine Continuous.if_le
      (hAc.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))))
      (hBc.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))))
      (by fun_prop) continuous_const (fun st ht=>?_)
    rw [ht];norm_num
    exact (hA1 st.1).trans (hB0 st.1).symm
  have hJS(st:unitInterval×unitInterval):J st∈S:=
    join_mem (fun u=>hAS (st.1,u)) (fun u=>hBS (st.1,u)) st.2
  have hJ0(s:unitInterval):J (s,0)∈({p}:Set X):=by
    change join (fun u=>A (s,u)) (fun u=>B (s,u)) 0∈_
    rw [join_zero];exact hA0 s
  have hJ1(s:unitInterval):J (s,1)∈({r}:Set X):=by
    change join (fun u=>A (s,u)) (fun u=>B (s,u)) 1∈_
    rw [join_one];exact hB1 s
  have hJstart:(fun t=>J (0,t))=join a b:=by
    funext t;unfold J;rw [show (fun u=>A (0,u))=a from funext hAa,show (fun u=>B (0,u))=b from funext hBb]
  have hJfinish:(fun t=>J (1,t))=join a' b':=by
    funext t;unfold J;rw [show (fun u=>A (1,u))=a' from funext hAa',show (fun u=>B (1,u))=b' from funext hBb']
  rw [←hJstart,←hJfinish]
  exact Hom.of_map hJ hJS hJ0 hJ1

theorem actual_join_cut_hom {γ:ℝ→X}{p q r:ℝ}(hpq:p≤q)(hqr:q≤r)
    (hγ:ContinuousOn γ (Icc p r))(hS:MapsTo γ (Icc p r) S):
    Hom S {γ p} {γ r} (join (cut γ p q) (cut γ q r)) (cut γ p r):=by
  let P:ℝ→ℝ→unitInterval→ℝ:=fun p q u=>p+(u:ℝ)*(q-p)
  have hP:∀p q,Continuous (P p q):=by intro p q;unfold P;fun_prop
  have hJ:P p q 1=P q r 0:=by simp [P]
  have h:=hom_convex (convex_Icc p r) hγ hS (p:=join (P p q) (P q r)) (q:=P p r)
    (join_cont (hP _ _) (hP _ _) hJ) (hP _ _)
    (join_mem (fun u=>Icc_subset_Icc_right hqr (cut_mem hpq u))
      (fun u=>Icc_subset_Icc_left hpq (cut_mem hqr u))) (fun u=>cut_mem (hpq.trans hqr) u)
    (by rw [join_zero];simp [P]) (by rw [join_one];simp [P])
  have e : ∀ p q, RouteOrder.cut γ p q = γ ∘ P p q := fun p q => rfl
  rw [join_comp, ← e, ← e, ← e] at h
  simpa [join_zero,join_one,P] using h

variable {Q:Set X}
theorem actual_finite_gap_fixed {γ:ℝ→X}(t:ℕ→ℝ)(n:ℕ)
    (ht:MonotoneOn t (Iic n))(hγ:ContinuousOn γ (Icc (t 0) (t n)))
    (hS:MapsTo γ (Icc (t 0) (t n)) S)(hQ:∀i≤n,γ (t i)∈Q)(hQS:Q⊆S)
    (hLocal:∀i<n,∃b:unitInterval→X,Continuous b∧(∀u,b u∈Q)∧
      Hom S {γ (t i)} {γ (t (i+1))} b (cut γ (t i) (t (i+1)))):
    ∃b:unitInterval→X,Continuous b∧(∀u,b u∈Q)∧
      Hom S {γ (t 0)} {γ (t n)} b (cut γ (t 0) (t n)):=by
  induction n with
  | zero=>
    let b:unitInterval→X:=fun _=>γ (t 0)
    have he:b=cut γ (t 0) (t 0):=by funext u;simp [b,cut]
    refine ⟨b,continuous_const,fun _=>hQ 0 le_rfl,?_⟩
    rw [←he]
    exact Hom.refl continuous_const (fun _=>hQS (hQ 0 le_rfl)) rfl rfl
  | succ n ih=>
    have h0:t 0≤t n:=ht (show (0:ℕ)∈Iic (n+1) from Nat.zero_le _)
      (show n∈Iic (n+1) from Nat.le_succ _) (Nat.zero_le n)
    have h1:t n≤t (n+1):=ht (show n∈Iic (n+1) from Nat.le_succ _)
      (show n+1∈Iic (n+1) from Set.mem_Iic.2 (le_refl (n+1))) (Nat.le_succ n)
    have hSub:Icc (t 0) (t n)⊆Icc (t 0) (t (n+1)):=Icc_subset_Icc_right h1
    obtain ⟨a,ha,haQ,haH⟩:=ih (ht.mono (Iic_subset_Iic.2 (Nat.le_succ _))) (hγ.mono hSub)
      (hS.mono_left hSub) (fun i hi=>hQ i (hi.trans (Nat.le_succ _)))
      (fun i hi=>hLocal i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨b,hb,hbQ,hbH⟩:=hLocal n (Nat.lt_succ_self _)
    have hj:a 1=b 0:=by
      obtain ⟨A,_,_,_,hA1,hAa,_⟩:=haH.exists_map
      obtain ⟨B,_,_,hB0,_,hBb,_⟩:=hbH.exists_map
      have ha1 : a 1=γ (t n):=(hAa 1).symm.trans (Set.mem_singleton_iff.mp (hA1 0))
      have hb0 : b 0=γ (t n):=(hBb 0).symm.trans (Set.mem_singleton_iff.mp (hB0 0))
      exact ha1.trans hb0.symm
    exact ⟨join a b,join_cont ha hb hj,join_mem haQ hbQ,
      (actual_join_fixed_hom haH hbH).trans (actual_join_cut_hom h0 h1 hγ hS)⟩
end GeneralMultibrot.PrimitiveFiniteRelativeGapHomotopy
