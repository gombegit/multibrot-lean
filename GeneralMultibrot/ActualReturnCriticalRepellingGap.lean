/- A physical compact parent with true uniform return neighborhood
cannot contain an arbitrarily small child containing both a critical
and a repelling point of the bounded next return. Quantitative proof
uses actual holomorphic iterates and Cauchy, not a limiting model. -/
module
public import GeneralMultibrot.ActualReturnCauchyBounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_iterate_near_invariant_parent {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M C:ℝ}(hr:0<r)(hM:0≤M)(hC:1≤C)(hCM:M/r≤C)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M)(hInv:MapsTo F K K)
    {q:ℕ}{x z:ℂ}(hx:x∈K)(hz:dist z x≤r/C^q):
    ∀k≤q,dist (F^[k] z) (F^[k] x)≤C^k*dist z x:=by
  have hCp:0<C:=zero_lt_one.trans_le hC
  have hTot: C^q*dist z x≤r:=by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hCp q)).1 hz
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
    intro hk
    have hkq:k≤q:=by omega
    have hPrev:=ih hkq
    have hP:C^k*dist z x≤r:=(mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC hkq) dist_nonneg).trans hTot
    have hxk:F^[k] x∈K:=(hInv.iterate k) hx
    have hzB:F^[k] z∈closedBall (F^[k] x) r:=mem_closedBall.2 (hPrev.trans hP)
    have hLip:=actual_return_local_Lipschitz hF hr hBall hBound _ hxk _ hzB
    rw [iterate_succ_apply',iterate_succ_apply']
    calc
      _≤(M/r)*dist (F^[k] z) (F^[k] x):=hLip
      _≤C*dist (F^[k] z) (F^[k] x):=mul_le_mul_of_nonneg_right hCM dist_nonneg
      _≤C*(C^k*dist z x):=mul_le_mul_of_nonneg_left hPrev hCp.le
      _=C^(k+1)*dist z x:=by rw [pow_succ];ring

theorem actual_iterate_parent_ball_bound {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M C:ℝ}(hr:0<r)(hM:0≤M)(hC:1≤C)(hCM:M/r≤C)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M)(hInv:MapsTo F K K)
    {q:ℕ}(hq:0<q){x z:ℂ}(hx:x∈K)(hz:dist z x≤r/C^q):
    dist (F^[q] z) p≤M:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hCp:0<C:=zero_lt_one.trans_le hC
  have hDist:=actual_iterate_near_invariant_parent hF hr hM hC hCM hBall hBound hInv hx hz k (by omega)
  have hTot:C^(k+1)*dist z x≤r:=by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hCp _)).1 hz
  have hP:C^k*dist z x≤r:=(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (Nat.le_succ k)) dist_nonneg).trans hTot
  have hxk:F^[k] x∈K:=(hInv.iterate k) hx
  rw [iterate_succ_apply']
  exact hBound _ (hBall _ hxk (mem_closedBall.2 (by linarith [hDist.trans hP])))

theorem actual_critical_repelling_gap {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M C:ℝ}(hr:0<r)(hM:0<M)(hC:1≤C)(hCM:M/r≤C)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M)(hInv:MapsTo F K K)
    {q:ℕ}(hq:0<q){a b:ℂ}(ha:a∈K)(hb:b∈K)
    (hRep:1<‖deriv (F^[q]) a‖)(hCrit:deriv (F^[q]) b=0):
    let t:=r/(4*C^q)
    min t (t^2/M)≤dist a b:=by
  intro t
  have hCp:0<C:=zero_lt_one.trans_le hC
  have ht:0<t:=by dsimp [t];positivity
  by_cases hd:dist a b≤t
  · let G:=F^[q]
    let V:=⋃x:K,closedBall (x:ℂ) (4*t)
    have hVG:∀z∈V,dist (G z) p≤M:=by
      intro z hz
      obtain ⟨x,hx⟩:=mem_iUnion.1 hz
      have hz':dist z (x:ℂ)≤r/C^q:=by
        have H:=mem_closedBall.1 hx
        have he:4*t=r/C^q:=by dsimp [t];field_simp
        rwa [he] at H
      exact actual_iterate_parent_ball_bound hF hr hM.le hC hCM hBall hBound hInv hq x.2 hz'
    have hBallV:∀x∈K,closedBall x (4*t)⊆V:=by
      intro x hx z hz;exact mem_iUnion.2 ⟨⟨x,hx⟩,hz⟩
    have hG:Differentiable ℂ G:=hF.iterate q
    have hDer:=actual_return_local_deriv_Lipschitz hG ht hBallV hVG b hb a (mem_closedBall.2 hd)
    rw [show deriv G b=0 from hCrit,sub_zero] at hDer
    have hm:1<(M/t/t)*dist a b:=hRep.trans_le hDer
    have h2:t^2/M≤dist a b:=by
      apply (div_le_iff₀ hM).2
      have hm' := (lt_div_iff₀ (mul_pos ht ht)).1 (show (1:ℝ)<M*dist a b/(t*t) from by
        convert hm using 1;field_simp)
      nlinarith
    exact (min_le_right _ _).trans h2
  · exact (min_le_left _ _).trans (not_le.1 hd).le

end GeneralMultibrot.ActualCircleEnergySeparation
