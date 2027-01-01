/- Actual moving satellite scale: all analytic motion hypotheses now
derived from checked Bers–Royden and physical ring length–area.
The Step constructors supply true finite-orbit marking and prefix
avoidance, not an abstract scale transition. -/
module
public import GeneralMultibrot.UnboundedMovingActualPartA
public import GeneralMultibrot.UnboundedMovingInitialStep
public import GeneralMultibrot.UnboundedPlaneCover
public import GeneralMultibrot.ActualMotionCoarseQI
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMovingActualPartA
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedMovingInitialStep
open GeneralMultibrot.Slod GeneralMultibrot.ActualMotionCircularStrip
open GeneralMultibrot.UnboundedMotionDisplaceAux
namespace GeneralMultibrot.UnboundedMovingScaleStep
set_option maxHeartbeats 1800000

theorem actual_based_finite_family (W:Finset ℂ)(hW:2≤W.card) {p:ℕ}{a:ℤ→ℂ}
    (hA:∀i,a i∉(W:Set ℂ))(hPer:∀i,a (i+p)=a i):
    ∃P:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i)∧∀i,Based (W:Set ℂ)ᶜ (a i) (P i):=by
  have hNon:(W:Set ℂ).Nontrivial:=by rw [Finset.nontrivial_coe,←Finset.one_lt_card_iff_nontrivial];omega
  obtain ⟨u,hu,v,hv,huv⟩:=hNon
  have hOpen:IsOpen (W:Set ℂ)ᶜ:=W.finite_toSet.isClosed.isOpen_compl
  have hEx:∀i,∃P:ℂ→ℂ,Based (W:Set ℂ)ᶜ (a i) P:=fun i=>by
    obtain ⟨P,hP,h0⟩:=GeneralMultibrot.UnboundedPlaneCover.actual_plane_diskcover hOpen (by simpa using hu) (by simpa using hv) huv (hA i)
    exact ⟨P,⟨⟨hP.diff,hP.maps,hP.der,hP.lift⟩,h0⟩⟩
  choose P hP using hEx
  let Q:ℤ→ℂ→ℂ:=fun i=>P (i%(p:ℤ))
  have hAP:∀i,a (i%(p:ℤ))=a i:=fun i=>periodic_congr hPer
    (by rw [←dvd_neg,neg_sub];exact Int.dvd_self_sub_emod)
  refine ⟨Q,fun i=>by unfold Q;rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod],fun i=>?_⟩
  unfold Q
  rw [←hAP i]
  exact hP _

/-- Exact scale transfer for every genuine choice of source and
terminal covers for which an actual marked Step can be constructed. -/
theorem actual_uniform_scale_transition {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ C C' Q₀ B:ℝ,1≤C∧32≤C'∧1≤Q₀∧1≤B∧
    ∀ {ι:Type}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ}
      {W:Finset ℂ}{s:ℂ},∀(A L:ℝ)(ζ:ℂ),1≤A→Real.log (10*k)≤L→
      IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d (c 0))^[nm] (a i 0))⁻¹-ζ‖≤Cξ/k^2)→
      C'*(L*A)≤k→ScaleAt d k nm (c 0) (W:Set ℂ) (fun i=>a i 0) A→
      (∃P:ℤ→ℂ→ℂ,(∀i,P (i+nm)=P i)∧∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
      (∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+nm)=P i)→(∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
        (∀i,Q (i+nm)=Q i)→(∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i))→
        ∃M:Motion,Step d k nm c w a W s P Q (A/k) M)→
      ScaleAt d k nm (c s) (range fun j=>w j s) (fun i=>a i s) (C*(L*A))∧
      ∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+nm)=P i)→(∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
        (∀i,Q (i+nm)=Q i)→(∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i))→
        ∀ M':Motion,
        (∀t∈ball (0:ℂ) 1,∀i,M'.H t (w i 0)=w i t)→
        (∀t∈ball (0:ℂ) 1,∀i,M'.H t (a i 0)=a i t)→
        ∀i h',Lift (P i) (Q i) (M'.H s) h'→∀u,‖u‖=1-Q₀*L*A/k→
          |dD (h' u) 0-Real.log (1/(Q₀*L*A/k))|≤B:=by
  obtain ⟨Cq,hCq,hQ⟩:=actual_motion_QI
  obtain ⟨Q₀,C',C₂,hQ₀,hC',_,hC₂,hMoved⟩:=actual_exists_moved hCq hCξ hQ actual_motion_modulus
  let C:ℝ:=1+(4+8*Real.exp (relativeBound hCq+Cq*2))*C₂*Q₀
  let B:ℝ:=1+relativeBound hCq+Real.log (2*C₂^2)
  have hC:1≤C:=by unfold C;linarith [mul_nonneg (mul_nonneg (by positivity : 0≤4+8*Real.exp (relativeBound hCq+Cq*2)) (by linarith:0≤C₂)) (by linarith:0≤Q₀)]
  have hB:1≤B:=by unfold B;linarith [relativeBound_nonneg hCq,Real.log_nonneg (show 1≤2*C₂^2 by nlinarith)]
  refine ⟨C,C',Q₀,B,hC,hC',by linarith,hB,?_⟩
  intro ι d k nm c w a W s A L ζ hA hL hζ hOld hk hScale hPexists hConstruct
  have key:∀P Q:ℤ→ℂ→ℂ,(∀i,P (i+nm)=P i)→(∀i,Based (W:Set ℂ)ᶜ (a i 0) (P i))→
        (∀i,Q (i+nm)=Q i)→(∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i))→
        ∃(M:Motion)(h g:ℤ→ℂ→ℂ)(R:ℝ),Step d k nm c w a W s P Q (A/k) M∧
          Moved Cq (relativeBound hCq) C₂ (A/k) (Q₀*L*A/k) R nm s P Q M h g:=by
    intro P Q hPer hBased hQPer hQBased
    obtain ⟨M,D⟩:=hConstruct P Q hPer hBased hQPer hQBased
    obtain ⟨h,g,R,T⟩:=hMoved ι d k nm c w a W s P Q (A/k) M D A L ζ hA rfl hL hζ hOld
      (hScale P hPer hBased).2.2.2 hk
    exact ⟨M,h,g,R,D,T⟩
  constructor
  · intro Q hQPer hQBased
    obtain ⟨P,hPer,hBased⟩:=hPexists
    obtain ⟨M,h,g,R,D,T⟩:=key P Q hPer hBased hQPer hQBased
    obtain ⟨hI,hD,_,hNear⟩:=hScale P hPer hBased
    have hk0:(0:ℝ)<k:=by exact_mod_cast (by have :=D.cf.two_le;omega:0<k)
    have hL0:0<L:=by
      have hh:(2:ℝ)≤k:=by exact_mod_cast D.cf.two_le
      exact (Real.log_pos (by linarith:1<10*(k:ℝ))).trans_le hL
    refine actual_partB hCq hQ hC₂ D T hNear hI hD ?_
    rw [show (4+8*Real.exp (relativeBound hCq+Cq*2))*C₂*(Q₀*L*A/k)=
      ((C-1)*(L*A))/k by unfold C;ring]
    gcongr
    unfold C
    linarith
  · intro P Q hPer hBased hQPer hQBased M' hw ha i h' hh' u hu
    obtain ⟨M,h,g,R,D,T⟩:=key P Q hPer hBased hQPer hQBased
    have hW:∀t∈ball (0:ℂ) 1,∀x∈W,M.H t x=M'.H t x:=by
      intro t ht x hx
      obtain ⟨j,rfl⟩:=D.W0 ▸ (show x∈(W:Set ℂ) from hx)
      rw [D.wM j t ht,hw t ht j]
    have hA':∀t∈ball (0:ℂ) 1,M.H t (a i 0)=M'.H t (a i 0):=fun t ht=>by rw [D.aM i t ht,ha t ht i]
    exact (actual_partA hCq hQ hC₂ D T hW hA' hh' hu).trans (by unfold B;linarith)

end GeneralMultibrot.UnboundedMovingScaleStep
