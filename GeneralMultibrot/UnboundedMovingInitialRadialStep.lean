/- Initial split-critical actual scale motion with the full radius
PartA estimate for all compatible holomorphic motions retained. -/
module
public import GeneralMultibrot.UnboundedMovingScalePhysicalStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScalePhysicalStep GeneralMultibrot.UnboundedMovingScaleStep
open GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMovingActualConf GeneralMultibrot.UnboundedMovingInitialStep
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.Slod GeneralMultibrot.UnboundedMotionDisplaceAux
namespace GeneralMultibrot.UnboundedMovingInitialRadialStep
set_option maxHeartbeats 1600000
theorem actual_uniform_initial_scale_step_radial {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ r B₀ C C' Q₀ B:ℝ,0<r∧r≤1/2∧1≤B₀∧1≤C∧32≤C'∧1≤Q₀∧1≤B∧
    ∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ},
    ∀(T:Track d k p c w a),∀{W:Finset ℂ},2≤W.card→(W:Set ℂ)=range (fun i=>w i 0)→
    (∀i,a (i+p)=a i)→(∀l∈Icc 1 (k*p),criticalOrbit d (c 0) l∈(W:Set ℂ))→
    (∀t∈ball (0:ℂ) 1,t≠0→∀l∈Icc 1 (k*p),∀i,criticalOrbit d (c t) l≠w i t)→
    ∀s:ℂ,‖s‖≤1/2→∀A L:ℝ,1≤A→Real.log (10*k)≤L→
    ∀ζ:ℂ,IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d (c 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2)→
    C'*(L*A)≤k→ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>a i 0) (A/B₀)→
    ScaleAt d k p (c ((r:ℂ)*s)) (range fun i=>w i ((r:ℂ)*s)) (fun i=>a i ((r:ℂ)*s)) (C*(L*A))∧
    ∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i)→(∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
    (∀i,Q (i+p)=Q i)→(∀i,Based (range fun j=>w j ((r:ℂ)*s))ᶜ (a i ((r:ℂ)*s)) (Q i))→
    ∀M:Motion,(∀t∈ball (0:ℂ) 1,∀i,M.H t (w i 0)=w i ((r:ℂ)*t))→
    (∀t∈ball (0:ℂ) 1,∀i,M.H t (a i 0)=a i ((r:ℂ)*t))→
    ∀i h,Lift (P i) (Q i) (M.H s) h→∀u,‖u‖=1-Q₀*L*A/k→
    |dD (h u) 0-Real.log (1/(Q₀*L*A/k))|≤B:=by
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
  obtain ⟨hFinal,hRadius⟩:=hTrans (ι:=ι) (d:=d) (k:=k) (nm:=p) (c:=c') (w:=w') (a:=a') (s:=s)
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
  refine ⟨hFinal,?_⟩
  intro P Q hp hP hq hQ M hw ha i h hLift u hu
  have hP':∀i,Based (W:Set ℂ)ᶜ (a' i 0) (P i):=by simpa [a'] using hP
  have hw':∀t∈ball (0:ℂ) 1,∀i,M.H t (w' i 0)=w' i t:=by simpa [w'] using hw
  have ha':∀t∈ball (0:ℂ) 1,∀i,M.H t (a' i 0)=a' i t:=by simpa [a'] using ha
  exact hRadius P Q hp hP' hq hQ M hw' ha' i h hLift u hu

end GeneralMultibrot.UnboundedMovingInitialRadialStep
