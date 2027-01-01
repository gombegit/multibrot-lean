/- Exact scalar completion of a genuine marked q-child cycle:
strict contraction on every considered core segment, and a single
degree-d contraction of winding over one entire cycle. These
bounds are degree and combinatorics uniform, not period dependent. -/
module
public import GeneralMultibrot.ActualPhaseAChildSuccessor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_uniform_cyclic_core_bound {q:ℕ}(hq:2≤q)
    {k C:ℝ}(hk:0≤k)(hk1:k<1)(hC:0≤C)(x:Fin q→ℝ)
    (h:∀i,x i≤k*x (childSuccessor hq i)+C):
    ∀i,x i≤C/(1-k):=by
  classical
  obtain ⟨i,hi,hMax⟩:=Finset.exists_max_image Finset.univ x (by
    refine ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hM:x (childSuccessor hq i)≤x i:=hMax _ (Finset.mem_univ _)
  have hBound:x i≤C/(1-k):=(le_div_iff₀ (sub_pos.2 hk1)).2
    (by nlinarith [h i,mul_le_mul_of_nonneg_left hM hk])
  exact fun j=>(hMax j (Finset.mem_univ _)).trans hBound

theorem childSuccessor_val_mod {q:ℕ}(hq:2≤q)(i:Fin q):
    (childSuccessor hq i).val=(i.val+1)%q:=by
  unfold childSuccessor
  split
  · rw [Nat.mod_eq_of_lt ‹i.val+1<q›]
  · have he:i.val+1=q:=by have:=i.isLt;omega
    rw [he,Nat.mod_self]

theorem childSuccessor_iterate_val {q:ℕ}(hq:2≤q)(i:Fin q)(n:ℕ):
    ((childSuccessor hq)^[n] i).val=(i.val+n)%q:=by
  induction n with
  | zero=>simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih=>
    rw [Function.iterate_succ_apply',childSuccessor_val_mod,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem childSuccessor_reaches {q:ℕ}(hq:2≤q)(i j:Fin q):
    ∃n<q,((childSuccessor hq)^[n]) i=j:=by
  let n:ℕ:=(j.val+q-i.val)%q
  have hq0:0<q:=by omega
  refine ⟨n,Nat.mod_lt _ hq0,Fin.ext ?_⟩
  rw [childSuccessor_iterate_val]
  dsimp[n]
  rw [Nat.add_mod_mod]
  have H:i.val+(j.val+q-i.val)=j.val+q:=by have:=i.isLt;omega
  rw [H,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

theorem actual_uniform_degree_winding_cycle_bound {q d:ℕ}(hq:2≤q)(hd:2≤d)
    {C:ℝ}(hC:0≤C)(x:Fin q→ℝ)(hx:∀i,0≤x i)(j:Fin q)
    (h:∀i,x i≤(if i=j then (d:ℝ)⁻¹ else 1)*x (childSuccessor hq i)+C):
    ∀i,x i≤3*(q:ℝ)*C:=by
  classical
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hInv:0≤(d:ℝ)⁻¹:=inv_nonneg.2 (zero_le_one.trans hdR)
  have hInvHalf:(d:ℝ)⁻¹≤1/2:=by
    have H:2≤(d:ℝ):=by exact_mod_cast hd
    have hdPos:0<(d:ℝ):=by linarith
    simpa only [one_div] using (inv_le_inv₀ hdPos (by norm_num :0<(2:ℝ))).2 H
  have hWeak:∀i,x i≤x (childSuccessor hq i)+C:=by
    intro i
    by_cases he:i=j
    · have hi:=h i
      rw [if_pos he] at hi
      exact hi.trans (by nlinarith [mul_le_mul_of_nonneg_right (show (d:ℝ)⁻¹≤1 by linarith) (hx (childSuccessor hq i))])
    · exact (h i).trans_eq (by simp [he])
  have hStrong:x j≤(d:ℝ)⁻¹*x (childSuccessor hq j)+C:=by simpa using h j
  have hSum:∑i:Fin q,x (childSuccessor hq i)=∑i:Fin q,x i:=
    Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (childSuccessor_injective hq))) x
  have hAll:∀i,x i≤x (childSuccessor hq i)+C-(if i=j then (1-(d:ℝ)⁻¹)*x (childSuccessor hq i) else 0):=by
    intro i
    by_cases he:i=j
    · subst i
      rw [if_pos rfl]
      exact hStrong.trans_eq (by ring)
    · simpa [he] using hWeak i
  have hS:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hAll i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,hSum] at hS
  have hJ:x (childSuccessor hq j)≤2*(q:ℝ)*C:=by
    have H:=mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-(d:ℝ)⁻¹ by linarith) (hx (childSuccessor hq j))
    linarith
  have hIter:∀n:ℕ,∀i,x i≤x (((childSuccessor hq)^[n]) i)+(n:ℝ)*C:=by
    intro n
    induction n with
    | zero=>intro i;simp
    | succ n ih=>
      intro i
      rw [Function.iterate_succ_apply]
      calc
        _≤x (childSuccessor hq i)+C:=hWeak i
        _≤x (((childSuccessor hq)^[n]) (childSuccessor hq i))+(n:ℝ)*C+C:=by linarith [ih (childSuccessor hq i)]
        _=_:=by push_cast;ring
  intro i
  obtain ⟨n,hn,hE⟩:=childSuccessor_reaches hq i (childSuccessor hq j)
  have H:=hIter n i
  rw [hE] at H
  have hnr:(n:ℝ)≤q:=by exact_mod_cast hn.le
  linarith [mul_le_mul_of_nonneg_right hnr hC,hJ]

end GeneralMultibrot.ActualCircleEnergySeparation
