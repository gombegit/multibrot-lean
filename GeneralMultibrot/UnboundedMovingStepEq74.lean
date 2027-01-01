/- Source equation (7.4), now the ordinary and initial actual marked
physical steps, not only an abstract lifted circle estimate. -/
module
public import GeneralMultibrot.UnboundedMovingEq74
public import GeneralMultibrot.UnboundedMovingInitialRadialStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScalePhysicalStep GeneralMultibrot.UnboundedMovingStepData
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedMovingEq74 GeneralMultibrot.UnboundedMovingInitialRadialStep
open GeneralMultibrot.Slod
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedMovingStepEq74
set_option maxHeartbeats 1800000

lemma marked_image_eq {ι:Type*}{W:Finset ℂ}{w:ι→ℂ→ℂ}{s:ℂ}{M:Motion}
    (hW:(W:Set ℂ)=range fun i=>w i 0)(hM:∀i,M.H s (w i 0)=w i s):
    M.H s '' (W:Set ℂ)=range fun i=>w i s:=by
  rw [hW]
  ext z;constructor
  · rintro ⟨v,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hM i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨w i 0,⟨i,rfl⟩,hM i⟩

/-- The ordinary genuine marked step has both physical buffered radial
inclusions, with one uniform power and arbitrary larger exponent. -/
theorem actual_ordinary_eq74 {Cξ:ℝ}(hCξ:1≤Cξ)(m:ℕ):
    ∃K:ℝ,∃CE:ℕ,32≤K∧1≤CE∧∀CE':ℕ,CE≤CE' →
    ∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
    ∀(T:Track d k p c w a),FreePrefix d k p c w a →
    ∀{W:Finset ℂ},2≤W.card → (W:Set ℂ)=range (fun i=>w i 0) →
    (∀i,a (i+p)=a i) → ∀s:ℂ,‖s‖≤1/2 → ∀A L Bδ:ℝ,1≤A → 1≤L →
    Real.log (10*k)≤L → 2≤Bδ → L*A≤Bδ^m → K*(L*A)≤k →
    ∀ζ:ℂ,IsPrimitiveRoot ζ k → (∀i,‖(deriv (criticalIter d (c 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2) →
    ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) A →
    ∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i) → (∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i)) →
    (∀i,Q (i+p)=Q i) → (∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i)) →
    ∀M:Motion,(∀t∈ball (0:ℂ) 1,∀i,M.H t (w i 0)=w i t) →
    (∀t∈ball (0:ℂ) 1,∀i,M.H t (a i 0)=a i t) →
    ∀i x,1≤x →
      MapsTo (M.H s) (P i '' ball 0 (1-(Bδ*x)^CE'/k)) (Q i '' ball 0 (1-x/k))∧
      MapsTo (M.H s).symm (Q i '' ball 0 (1-(Bδ*x)^CE'/k)) (P i '' ball 0 (1-x/k)):=by
  obtain ⟨C,C',Q₀,B,hC,hC',hQ,hB,hOrd⟩:=actual_uniform_ordinary_scale_step hCξ
  obtain ⟨CE,hCE,hEq⟩:=actual_uniform_eq74 hB hQ m
  let K:=max C' (2*Q₀)
  have hKK:32≤K:=hC'.trans (le_max_left _ _)
  refine ⟨K,CE,hKK,hCE,?_⟩
  intro CE' hCE' ι d p k c w a T F W hCard hW hPer s hs A L Bδ hA hL hlog hBδ hBudget hk ζ hζ hOld hScale P Q hPP hBP hQP hBQ M hw ha i x hx
  have hLA:1≤L*A:=by nlinarith
  have hBudget':C'*(L*A)≤k:=(mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hk
  have hSmall:Q₀*L*A/k≤1/2:=by
    rw [div_le_iff₀ (show (0:ℝ)<k from by exact_mod_cast (show 0<k by have:=T.hk;omega))]
    have h:2*Q₀*(L*A)≤k:=(mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hk
    nlinarith
  have hs':s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have hSet:=marked_image_eq hW (hw s hs')
  have hBQ':Based (M.H s '' (W:Set ℂ))ᶜ (a i s) (Q i):=by rw [hSet];exact hBQ i
  have hCir:∀h,Lift (P i) (Q i) (M.H s) h → ∀u:ℂ,‖u‖=1-Q₀*L*A/k →
      |dD (h u) 0-Real.log (1/(Q₀*L*A/k))|≤B:=
    (hOrd T F hCard hW hPer s hs A L hA hlog ζ hζ hOld hBudget' hScale).2 P Q hPP hBP hQP hBQ M hw ha i
  exact hEq CE' hCE' M W s (a i 0) (a i s) (P i) (Q i) hs (hBP i) hBQ' (ha s hs' i) k Bδ L A x
    (by exact_mod_cast (show 0<k by have:=T.hk;omega)) hBδ hLA hBudget hx hSmall hCir

/-- The split-critical initial step retains exactly the same two
inclusions; its scale uses A/B₀ at the actual superattracting center. -/
theorem actual_initial_eq74 {Cξ:ℝ}(hCξ:1≤Cξ)(m:ℕ):
    ∃r B₀ K:ℝ,∃CE:ℕ,0<r∧r≤1/2∧1≤B₀∧32≤K∧1≤CE∧∀CE':ℕ,CE≤CE' →
    ∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
    ∀(T:Track d k p c w a),∀{W:Finset ℂ},2≤W.card → (W:Set ℂ)=range (fun i=>w i 0) →
    (∀i,a (i+p)=a i) → (∀l∈Icc 1 (k*p),criticalOrbit d (c 0) l∈(W:Set ℂ)) →
    (∀t∈ball (0:ℂ) 1,t≠0 → ∀l∈Icc 1 (k*p),∀i,criticalOrbit d (c t) l≠w i t) →
    ∀s:ℂ,‖s‖≤1/2 → ∀A L Bδ:ℝ,1≤A → 1≤L → Real.log (10*k)≤L → 2≤Bδ →
    L*A≤Bδ^m → K*(L*A)≤k → ∀ζ:ℂ,IsPrimitiveRoot ζ k →
    (∀i,‖(deriv (criticalIter d (c 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2) →
    ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) (A/B₀) →
    ∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i) → (∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i)) →
    (∀i,Q (i+p)=Q i) → (∀i,Based (range fun j=>w j ((r:ℂ)*s))ᶜ (a i ((r:ℂ)*s)) (Q i)) →
    ∀M:Motion,(∀t∈ball (0:ℂ) 1,∀i,M.H t (w i 0)=w i ((r:ℂ)*t)) →
    (∀t∈ball (0:ℂ) 1,∀i,M.H t (a i 0)=a i ((r:ℂ)*t)) →
    ∀i x,1≤x →
      MapsTo (M.H s) (P i '' ball 0 (1-(Bδ*x)^CE'/k)) (Q i '' ball 0 (1-x/k))∧
      MapsTo (M.H s).symm (Q i '' ball 0 (1-(Bδ*x)^CE'/k)) (P i '' ball 0 (1-x/k)):=by
  obtain ⟨r,B₀,C,C',Q₀,B,hr,hr1,hB₀,hC,hC',hQ,hB,hInit⟩:=actual_uniform_initial_scale_step_radial hCξ
  obtain ⟨CE,hCE,hEq⟩:=actual_uniform_eq74 hB hQ m
  let K:=max C' (2*Q₀)
  have hKK:32≤K:=hC'.trans (le_max_left _ _)
  refine ⟨r,B₀,K,CE,hr,hr1,hB₀,hKK,hCE,?_⟩
  intro CE' hCE' ι d p k c w a T W hCard hW hPer hz₀ hz s hs A L Bδ hA hL hlog hBδ hBudget hk ζ hζ hOld hScale P Q hPP hBP hQP hBQ M hw ha i x hx
  have hLA:1≤L*A:=by nlinarith
  have hBudget':C'*(L*A)≤k:=(mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hk
  have hSmall:Q₀*L*A/k≤1/2:=by
    rw [div_le_iff₀ (show (0:ℝ)<k from by exact_mod_cast (show 0<k by have:=T.hk;omega))]
    have h:2*Q₀*(L*A)≤k:=(mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hk
    nlinarith
  have hs':s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have hSet:=marked_image_eq (w:=fun j t=>w j ((r:ℂ)*t)) (W:=W)
    (by simpa only [mul_zero] using hW) (by simpa only [mul_zero] using hw s hs')
  have hBQ':Based (M.H s '' (W:Set ℂ))ᶜ (a i ((r:ℂ)*s)) (Q i):=by rw [hSet];exact hBQ i
  have hCir:∀h,Lift (P i) (Q i) (M.H s) h → ∀u:ℂ,‖u‖=1-Q₀*L*A/k →
      |dD (h u) 0-Real.log (1/(Q₀*L*A/k))|≤B:=
    (hInit T hCard hW hPer hz₀ hz s hs A L hA hlog ζ hζ hOld hBudget' hScale).2 P Q hPP hBP hQP hBQ M hw ha i
  exact hEq CE' hCE' M W s (a i 0) (a i ((r:ℂ)*s)) (P i) (Q i) hs (hBP i) hBQ' (ha s hs' i) k Bδ L A x
    (by exact_mod_cast (show 0<k by have:=T.hk;omega)) hBδ hLA hBudget hx hSmall hCir

end GeneralMultibrot.UnboundedMovingStepEq74
