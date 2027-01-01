/- Unique order-preserving labeling of the finite degree-d bins and
positive multiplier attachments. -/
module
public import GeneralMultibrot.UnboundedSiblingAnglesGeneral
public import Mathlib.Order.Hom.Set
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.UnboundedSiblingBinOrder
open UnboundedSiblingAnglesGeneral
set_option maxHeartbeats 1000000

theorem left_literal_between {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q){A B:ℤ}(hAB:A<B):
    gam d p A B q q∈Ioo (theta d p A) (theta d p B):=by
  have hD1:0<(d:ℝ)^p-1:=sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hp.ne')
  have hD2:(d:ℝ)^p-1<(d:ℝ)^(p*q)-1:=by
    have hh:(d:ℝ)^p<(d:ℝ)^(p*q):=pow_lt_pow_right₀ (by exact_mod_cast (show 1<d by omega)) (by nlinarith)
    linarith
  have hPQ:0<(d:ℝ)^(p*q)-1:=hD1.trans hD2
  have hBA:0<(B:ℝ)-A:=sub_pos.2 (by exact_mod_cast hAB)
  unfold gam theta
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul]
  refine ⟨by linarith [div_pos hBA hPQ],?_⟩
  have hh:=div_lt_div_of_pos_left hBA hD1 hD2
  simp only [sub_div] at hh ⊢
  linarith

theorem ordered_literal_bins {k p q:ℕ}(hk:0<k)(hp:0<p)(hq:2≤q)
    (a:Fin (k+1)→ℤ)(hA:StrictMono a):
    StrictMono (fun i:Fin k=>gam (k+1) p (a ⟨i.val,by omega⟩) (a ⟨i.val+1,by omega⟩) q q):=by
  have hd:2≤k+1:=by omega
  have hD:0<((k+1:ℕ):ℝ)^p-1:=sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<k+1 by omega)) hp.ne')
  intro i j hij
  have hIi:a ⟨i.val,by omega⟩<a ⟨i.val+1,by omega⟩:=hA (Nat.lt_succ_self _)
  have hJj:a ⟨j.val,by omega⟩<a ⟨j.val+1,by omega⟩:=hA (Nat.lt_succ_self _)
  have hI:=left_literal_between hd hp hq hIi
  have hJ:=left_literal_between hd hp hq hJj
  have hM:a ⟨i.val+1,by omega⟩≤a ⟨j.val,by omega⟩:=hA.monotone (show i.val+1≤j.val by exact hij)
  have hθ:theta (k+1) p (a ⟨i.val+1,by omega⟩)≤theta (k+1) p (a ⟨j.val,by omega⟩):=
    div_le_div_of_nonneg_right (by exact_mod_cast hM) hD.le
  exact hI.2.trans_le (hθ.trans hJ.1.le)

theorem strictMono_fin_self_eq {k:ℕ}(f:Fin k→Fin k)(hf:StrictMono f):f=id:=by
  have hS:Surjective f:=Finite.surjective_of_injective hf.injective
  let e:Fin k≃Fin k:=Equiv.ofBijective f ⟨hf.injective,hS⟩
  let E:Fin k≃o Fin k:={toEquiv:=e,map_rel_iff':=fun {_ _}=>hf.le_iff_le}
  have hE:E=OrderIso.refl _:=Subsingleton.elim _ _
  exact congrArg DFunLike.coe hE

end GeneralMultibrot.UnboundedSiblingBinOrder
