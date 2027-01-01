/- Exact unique shortest gap among literal one-digit sibling words. -/
module
public import GeneralMultibrot.UnboundedSiblingAnglesGeneral
@[expose] public section
noncomputable section
open Set
namespace GeneralMultibrot.UnboundedSiblingShortestPair
open UnboundedSiblingAnglesGeneral
set_option maxHeartbeats 1200000

theorem shortest_literal_pair {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    {A B:ℤ}(hAB:A<B){i j:ℕ}(hi:i∈Icc 1 q)(hj:j∈Icc 1 q)
    (hOrder:gam d p A B q i<gam d p A B q j)
    (hMin:gam d p A B q j-gam d p A B q i≤gam d p A B q (q-1)-gam d p A B q q):
    i=q∧j=q-1:=by
  have hi1 : 1 ≤ i :=hi.1
  have hi2 : i ≤ q :=hi.2
  have hj1 : 1 ≤ j :=hj.1
  have hj2 : j ≤ q :=hj.2
  let D:ℝ:=(d:ℝ)^p
  let C:ℝ:=((B:ℝ)-A)/((d:ℝ)^(p*q)-1)
  have hD:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hp.ne'
  have hC:0<C:=div_pos (sub_pos.2 (by exact_mod_cast hAB)) (den_pos hd hp (by omega))
  have hG(l:ℕ):gam d p A B q l=theta d p A+C*D^(q-l):=by unfold gam C D;rw [pow_mul];ring
  rw [hG,hG] at hOrder
  have hExp:D^(q-i)<D^(q-j):=(mul_lt_mul_iff_right₀ hC).1 (by linarith)
  have hji : j < i :=by
    by_contra! h
    have he:q-j≤q-i:=by omega
    exact not_lt_of_ge (pow_le_pow_right₀ hD.le he) hExp
  have hDiff:D^(q-j)-D^(q-i)≤D-1:=by
    rw [hG,hG,hG,hG,Nat.sub_self,pow_zero,show q-(q-1)=1 by omega,pow_one] at hMin
    have he:C*(D^(q-j)-D^(q-i))≤C*(D-1):=by linarith [hMin]
    exact (mul_le_mul_iff_right₀ hC).1 he
  have hFact:D^(q-j)-D^(q-i)=D^(q-i)*(D^(i-j)-1):=by
    rw [mul_sub,mul_one,←pow_add,show q-i+(i-j)=q-j by omega]
  rw [hFact] at hDiff
  have hD1:1≤D^(q-i):=one_le_pow₀ hD.le
  have hD2:D≤D^(i-j):=by simpa only [pow_one] using (pow_le_pow_right₀ hD.le (show 1 ≤ i-j by omega))
  have hIE:i=q:=by
    by_contra! he
    have hD1':1<D^(q-i):=one_lt_pow₀ hD (by omega)
    have hMul:D-1<D^(q-i)*(D-1):=by
      have h:=mul_lt_mul_of_pos_right hD1' (sub_pos.2 hD)
      simpa only [one_mul] using h
    have hMul2:D^(q-i)*(D-1)≤D^(q-i)*(D^(i-j)-1):=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hD2 _) (by positivity)
    linarith
  have hJE:j=q-1:=by
    by_contra! he
    have hPow:D<D^(i-j):=by
      simpa only [pow_one] using (pow_lt_pow_right₀ hD (show 1 < i-j by omega))
    rw [hIE,Nat.sub_self,pow_zero,one_mul] at hDiff
    rw [hIE] at hPow
    linarith
  exact ⟨hIE,hJE⟩

end GeneralMultibrot.UnboundedSiblingShortestPair
