/- Exact physical logarithms of the true finite scaled contour
labels. The shift is the specified integer multiple of the chosen
logarithm of the contracting transverse deck; no re-selection of
individual circle branches. -/
module
public import GeneralMultibrot.ActualAKLSContactQCContourChain

@[expose] public section
noncomputable section
open Set Topology Complex Function
open GeneralMultibrot.ActualAKLSContactContourNesting
namespace GeneralMultibrot.ActualAKLSContactContourLogChain
set_option maxHeartbeats 2000000

lemma actual_scaled_contour_log {a v:ℂ}(ha0:a≠0)(hv:exp v=a)(n:ℤ)
    {F:ℂ≃ₜℂ}{γ L:ℝ→ℂ}(hLE:∀t,exp (L t)=F (γ t)):
    ∀t:ℝ,exp (L t+(n:ℂ)*v)=scaledHomeo a ha0 n F (γ t):=by
  intro t
  change exp (L t+(n:ℂ)*v)=a^n*F (γ t)
  rw [exp_add,exp_int_mul,hv,hLE,mul_comm]

theorem actual_prescribed_scaled_chain_logs {a v:ℂ}(ha0:a≠0)(hv:exp v=a)
    {m:ℕ}{F:ℂ≃ₜℂ}{G:Fin m→ℂ≃ₜℂ}
    {k:Fin m→ℤ}{e:Fin m≃Fin m}{Q:ℕ→ℂ≃ₜℂ}
    (h0:Q 0=F)(hLast:Q (m+1)=scaledHomeo a ha0 1 F)
    (hQ:∀i:Fin m,Q (i.val+1)=scaledHomeo a ha0 (k (e i)) (G (e i)))
    {γ LF:ℝ→ℂ}{LG:Fin m→ℝ→ℂ}
    (hLF:Continuous LF)(hLG:∀i,Continuous (LG i))
    (hLE:∀t,exp (LF t)=F (γ t))(hLGE:∀i t,exp (LG i t)=G i (γ t)):
    ∃J:ℕ→ℝ→ℂ,J 0=LF∧J (m+1)=(fun t=>LF t+v)∧
      (∀i:Fin m, J (i.val+1)=(fun t=>LG (e i) t+(k (e i):ℂ)*v))∧
      (∀j≤m+1,Continuous (J j))∧
      ∀j≤m+1,∀t:ℝ,exp (J j t)=Q j (γ t):=by
  let J:ℕ→ℝ→ℂ:=fun j=>if j=0 then LF else if h:j-1<m then
    (fun t=>LG (e ⟨j-1,h⟩) t+(k (e ⟨j-1,h⟩):ℂ)*v) else fun t=>LF t+v
  have hJ0:J 0=LF:=by simp [J]
  have hJL:J (m+1)=(fun t=>LF t+v):=by simp [J]
  have hJi(i:Fin m):J (i.val+1)=(fun t=>LG (e i) t+(k (e i):ℂ)*v):=by
    simp only [J,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,i.isLt,dite_true]
  refine ⟨J,hJ0,hJL,hJi,?_,?_⟩
  · intro j hj
    by_cases h:j=0
    · rw [h,hJ0];exact hLF
    by_cases hl:j=m+1
    · rw [hl,hJL];exact hLF.add continuous_const
    have hjm:j-1<m:=by omega
    have he:(j-1)+1=j:=by omega
    rw [←he,hJi ⟨j-1,hjm⟩]
    exact (hLG _).add continuous_const
  · intro j hj t
    by_cases h:j=0
    · rw [h,hJ0,h0];exact hLE t
    by_cases hl:j=m+1
    · rw [hl,hJL,hLast]
      simpa only [Int.cast_one,one_mul] using actual_scaled_contour_log ha0 hv 1 hLE t
    have hjm:j-1<m:=by omega
    have he:(j-1)+1=j:=by omega
    rw [←he,hJi ⟨j-1,hjm⟩,hQ ⟨j-1,hjm⟩]
    exact actual_scaled_contour_log ha0 hv _ (hLGE _) t

end GeneralMultibrot.ActualAKLSContactContourLogChain
