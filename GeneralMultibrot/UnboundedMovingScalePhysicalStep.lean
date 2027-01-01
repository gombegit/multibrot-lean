/- Fully instantiated one-step scale transition for a genuine Track,
including the separately split center-critical initial motion. -/
module
public import GeneralMultibrot.UnboundedMovingScaleStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScaleStep GeneralMultibrot.UnboundedMovingStepData
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMovingInitialStep GeneralMultibrot.UnboundedMovingActualStep
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.Slod GeneralMultibrot.UnboundedMotionDisplaceAux
namespace GeneralMultibrot.UnboundedMovingScalePhysicalStep
set_option maxHeartbeats 1400000

lemma scale_mono {d p k:ℕ}{c:ℂ}{W:Set ℂ}{a:ℤ→ℂ}{A B:ℝ}(hA:ScaleAt d k p c W a A)(hAB:A≤B):ScaleAt d k p c W a B:=by
  have hR:1-B/(k:ℝ)≤1-A/(k:ℝ):=by linarith [div_le_div_of_nonneg_right hAB (Nat.cast_nonneg (α:=ℝ) k)]
  have hsub:ball (0:ℂ) (1-B/k)⊆ball 0 (1-A/k):=ball_subset_ball hR
  intro P hPer hBased
  obtain ⟨hI,hD,hAvoid,hNear⟩:=hA P hPer hBased
  refine ⟨fun i=>(hI i).mono hsub,fun i j h=>(hD i j h).mono (image_mono hsub) (image_mono hsub),
    fun i u hu l hl hln=>hAvoid i u (hsub hu) l hl hln,?_⟩
  intro i
  obtain ⟨I,hI,hE⟩:=hNear i
  exact ⟨I,hI.mono hR,fun u hu=>(hE u (hsub hu)).trans (div_le_div_of_nonneg_right hAB (Nat.cast_nonneg (α:=ℝ) k))⟩

lemma make_conf {ι:Type*}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ}
    (T:Track d k p c w a){W:Finset ℂ}(hW:(W:Set ℂ)=range fun i=>w i 0)
    {A:ℝ}(hA:1≤A)(hSmall:A/k≤1/32)(hScale:ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) A)
    {P:ℤ→ℂ→ℂ}(hPer:∀i,P (i+p)=P i)(hBased:∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i)):
    Conf d k p (c 0) (W:Set ℂ) (fun i=>a i 0) P (A/k):=by
  have h0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have hkp:0<(k:ℝ):=by exact_mod_cast (show 0<k from by have:=T.hk;omega)
  refine ⟨by have:=T.hd;omega,T.hk,T.hn,W.finite_toSet.isClosed.isOpen_compl,T.aP 0 h0,?_,hPer,hBased,by positivity,hSmall,
    (hScale P hPer hBased).2.2.1⟩
  intro z hz
  rw [hW] at hz ⊢
  exact T.wP 0 h0 hz

/-- Ordinary physical step, with the source scale and actual puncture
cardinality supplying every remaining `Conf` field. -/
theorem actual_uniform_ordinary_scale_step {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ C C' Q₀ B:ℝ,1≤C∧32≤C'∧1≤Q₀∧1≤B∧
    ∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
    ∀(T:Track d k p c w a),FreePrefix d k p c w a→
    ∀{W:Finset ℂ},2≤W.card→(W:Set ℂ)=range (fun i=>w i 0)→
    (∀i,a (i+p)=a i)→∀s:ℂ,‖s‖≤1/2→∀A L:ℝ,1≤A→Real.log (10*k)≤L→
    ∀ζ:ℂ,IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d (c 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2)→
    C'*(L*A)≤k→ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) A→
    ScaleAt d k p (c s) (range fun i=>w i s) (fun i=>a i s) (C*(L*A))∧
    ∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i)→(∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
    (∀i,Q (i+p)=Q i)→(∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i))→
    ∀M:Motion,(∀t∈ball (0:ℂ) 1,∀i,M.H t (w i 0)=w i t)→
    (∀t∈ball (0:ℂ) 1,∀i,M.H t (a i 0)=a i t)→
    ∀i h,Lift (P i) (Q i) (M.H s) h→∀u,‖u‖=1-Q₀*L*A/k→
    |dD (h u) 0-Real.log (1/(Q₀*L*A/k))|≤B:=by
  obtain ⟨C,C',Q₀,B,hC,hC',hQ,hB,hTrans⟩:=actual_uniform_scale_transition hCξ
  refine ⟨C,C',Q₀,B,hC,hC',hQ,hB,?_⟩
  intro ι d p k c w a T Z W hCard hW hPerA s hs A L hA hL ζ hζ hOld hk hScale
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k from by have:=T.hk;omega)
  have hL1:1≤L:=by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hk2:(2:ℝ)≤k:=by exact_mod_cast T.hk
    linarith [Real.exp_one_lt_d9]
  have hSmall:A/k≤1/32:=by
    rw [div_le_iff₀ hk0]
    have h1:A≤L*A:=le_mul_of_one_le_left (by linarith) hL1
    have h2:32*A≤C'*(L*A):=mul_le_mul hC' h1 (by positivity) (by linarith)
    linarith
  have hPexists:=actual_based_finite_family W hCard
    (a:=fun i=>a i 0) (fun i hi=>by rw [hW] at hi;obtain ⟨j,hj⟩:=hi;exact T.wa j i 0 (mem_ball_self one_pos) hj)
    (fun i=>congrFun (hPerA i) 0)
  apply hTrans A L ζ hA hL hζ hOld hk hScale hPexists
  intro P Q hPper hP hQper hQ
  exact actual_free_step T Z hW hs (make_conf T hW hA hSmall hScale hPper hP) hQ hQper

/-- Initial physical step with the same transition constants. The
smaller `A/B` center scale controls the split critical orbit. -/
theorem actual_uniform_initial_scale_step {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ r B₀ C C' Q₀ B:ℝ,0<r∧r≤1/2∧1≤B₀∧1≤C∧32≤C'∧1≤Q₀∧1≤B∧
    ∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
    ∀(T:Track d k p c w a),∀{W:Finset ℂ},2≤W.card→(W:Set ℂ)=range (fun i=>w i 0)→
    (∀i,a (i+p)=a i)→(∀l∈Icc 1 (k*p),criticalOrbit d (c 0) l∈(W:Set ℂ))→
    (∀t∈ball (0:ℂ) 1,t≠0→∀l∈Icc 1 (k*p),∀i,criticalOrbit d (c t) l≠w i t)→
    ∀s:ℂ,‖s‖≤1/2→∀A L:ℝ,1≤A→Real.log (10*k)≤L→
    ∀ζ:ℂ,IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d (c 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2)→
    C'*(L*A)≤k→ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) (A/B₀)→
    ScaleAt d k p (c ((r:ℂ)*s)) (range fun i=>w i ((r:ℂ)*s)) (fun i=>a i ((r:ℂ)*s)) (C*(L*A)):=by
  obtain ⟨C,C',Q₀,B,hC,hC',hQ,hB,hTrans⟩:=actual_uniform_scale_transition hCξ
  obtain ⟨r,B₀,hr,hr1,hB₀,hInit⟩:=actual_initial_step
  refine ⟨r,B₀,C,C',Q₀,B,hr,hr1,hB₀,hC,hC',hQ,hB,?_⟩
  intro ι d p k c w a T W hCard hW hPerA hz₀ hz s hs A L hA hL ζ hζ hOld hk hS
  have hScale:=scale_mono hS (div_le_self (by linarith:A≥0) hB₀)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k from by have:=T.hk;omega)
  have hL1:1≤L:=by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hk2:(2:ℝ)≤k:=by exact_mod_cast T.hk
    linarith [Real.exp_one_lt_d9]
  have hSmall:A/k≤1/32:=by
    rw [div_le_iff₀ hk0]
    have h1:A≤L*A:=le_mul_of_one_le_left (by linarith) hL1
    have h2:32*A≤C'*(L*A):=mul_le_mul hC' h1 (by positivity) (by linarith)
    linarith
  have hPexists:=actual_based_finite_family W hCard
    (a:=fun i=>a i 0) (fun i hi=>by rw [hW] at hi;obtain ⟨j,hj⟩:=hi;exact T.wa j i 0 (mem_ball_self one_pos) hj)
    (fun i=>congrFun (hPerA i) 0)
  let c':ℂ→ℂ:=fun t=>c ((r:ℂ)*t)
  let w':ι→ℂ→ℂ:=fun i t=>w i ((r:ℂ)*t)
  let a':ℤ→ℂ→ℂ:=fun i t=>a i ((r:ℂ)*t)
  have hScale':ScaleAt d k p (c' 0) (W:Set ℂ) (fun i=>a' i 0) A:=by simpa [c',a'] using hScale
  have hPexists':∃P:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i)∧∀i,Based (W:Set ℂ)ᶜ (a' i 0) (P i):=by simpa [a'] using hPexists
  have hOld':∀i,‖(deriv (criticalIter d (c' 0))^[p] (a' i 0))⁻¹-ζ‖≤Cξ/k^2:=by simpa [c',a'] using hOld
  obtain ⟨hFinal,_⟩:=hTrans (ι:=ι) (d:=d) (k:=k) (nm:=p) (c:=c') (w:=w') (a:=a') (s:=s)
    A L ζ hA hL hζ hOld' hk hScale' hPexists' (fun P Q hp hP hq hQ=>by
      have hP0:∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i):=by simpa [a'] using hP
      have hδ:0<A/(B₀*k):=by positivity
      have hBδ:B₀*(A/(B₀*k))=A/k:=by field_simp
      have hCf:=make_conf T hW hA hSmall hScale hp hP0
      rw [←hBδ] at hCf
      have hInj:∀i,InjOn (P i) (ball 0 (1-A/(B₀*k))):=by
        have h:= (hS P hp hP0).1
        have hEq:A/B₀/(k:ℝ)=A/(B₀*k):=by field_simp
        simpa [hEq] using h
      obtain ⟨M,hM⟩:=hInit T hCard hW hz₀ hz hs hδ hCf hInj hQ hq
      exact ⟨M,by simpa only [hBδ,c',w',a'] using hM⟩)
  exact hFinal

end GeneralMultibrot.UnboundedMovingScalePhysicalStep
