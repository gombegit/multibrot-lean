/- Exact factorization into every degree-d unit root, for actual
rotating unicritical Blaschke normalization. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingRootProduct
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 2300000

def ω {d:ℕ} (j:Fin d):ℂ:=phaseAngle ((j.val:ℝ)/d)

theorem ω_pow {d:ℕ} (hd:0<d) (j:Fin d):ω j^d=1:=by
  unfold ω
  rw [←phaseAngle_pow,mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
  simpa [phaseAngle] using phaseAngle_add_int 0 (j.val:ℤ)

theorem ω_inj {d:ℕ} (hd:0<d):Injective (ω (d:=d)):=by
  intro i j h
  have hi:(i.val:ℝ)<d:=by exact_mod_cast i.isLt
  have hj:(j.val:ℝ)<d:=by exact_mod_cast j.isLt
  have hdR:(0:ℝ)<d:=by exact_mod_cast hd
  have hi0:(0:ℝ) ≤ (i.val:ℝ):=Nat.cast_nonneg _
  have hj0:(0:ℝ) ≤ (j.val:ℝ):=Nat.cast_nonneg _
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 h
  have he₀:(-1:ℝ)<m:=by linarith [div_nonneg hi0 hdR.le,(div_lt_one hdR).2 hj]
  have he₁:(m:ℝ)<1:=by linarith [div_nonneg hj0 hdR.le,(div_lt_one hdR).2 hi]
  have he₀':(-1:ℤ)<m:=by exact_mod_cast he₀
  have he₁':m<1:=by exact_mod_cast he₁
  have hm0:m=0:=by omega
  rw [hm0,Int.cast_zero,add_zero] at hm
  have hEq:(i.val:ℝ)=j.val:=by field_simp [hdR.ne'] at hm;exact hm
  exact Fin.ext (by exact_mod_cast hEq)

/-- All unit roots occur exactly once in the monic literal
polynomial factorization. -/
theorem root_product_polynomial {d:ℕ} (hd:0<d):
    (∏ j : Fin d, (X-C (ω j):Polynomial ℂ))=X^d-1:=by
  classical
  let S:=Finset.univ.image (ω (d:=d))
  have hCard:S.card=d:=by rw [Finset.card_image_of_injective _ (ω_inj hd),Finset.card_univ,Fintype.card_fin]
  let P:Polynomial ℂ:=X^d-C 1
  have hP: P≠0:=X_pow_sub_C_ne_zero hd _
  have hdP:P.natDegree=d:=natDegree_X_pow_sub_C _
  have hRoot (z:ℂ) (hz:z∈S):P.eval z=0:=by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.1 hz
    simp [P,ω_pow hd j]
  have hRoots:P.roots=S.val:=roots_eq_of_natDegree_le_card_of_ne_zero hRoot (by rw [hdP,hCard]) hP
  have hM:P.Monic:=monic_X_pow_sub_C _ hd.ne'
  have hProd:=prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM (by rw [hRoots,Finset.card_val,hCard,hdP])
  rw [hRoots] at hProd
  change (∏ a ∈ S, (X-C a : Polynomial ℂ))=P at hProd
  rw [show S=Finset.univ.image (ω (d:=d)) by rfl,Finset.prod_image (ω_inj hd).injOn] at hProd
  simpa [P] using hProd

/-- Pointwise homogeneous factorization, including the zero
second-coordinate case. -/
theorem root_product_homogeneous {d:ℕ} (hd:0<d) (x y:ℂ):
    (∏ j:Fin d,(x-ω j*y))=x^d-y^d:=by
  by_cases hy:y=0
  · simp [hy,zero_pow hd.ne']
  have h:=congrArg (Polynomial.eval (x/y)) (root_product_polynomial hd)
  simp only [eval_prod,eval_sub,eval_X,eval_C,eval_pow,eval_one] at h
  have he (j:Fin d): x-ω j*y=(x/y-ω j)*y:=by field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,h,div_pow]
  field_simp

end GeneralMultibrot.UnboundedSiblingRootProduct
