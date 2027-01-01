/- True small-denominator round capture seed at the physical satellite center. Uniform injectivity from the actual base-wire theorem gives Koebe growth against the true nearest critical mark. The round inverse and the literal Frame return agree on a common disk by genuine local lift uniqueness. -/
module
public import GeneralMultibrot.ActualContainCenterCaptureSeed
public import GeneralMultibrot.UnboundedActualRoundCaptureSteps
public import GeneralMultibrot.UnboundedActualBaseWireInj
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualRoundCapture GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualFrameReturnPhysical
open GeneralMultibrot.UnboundedActualBaseWireInj GeneralMultibrot.ActualBasedRayTransfer
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.CanonicalIdeal (local_lift_eq)
open GeneralMultibrot.UnboundedPLYNetLoop (S₀)
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualRayPairEnd
namespace GeneralMultibrot.ActualContainCenterCaptureSeed
set_option maxHeartbeats 1800000

/-- Physical Koebe growth in a uniform embedded based disk, with
actual nearest excluded point q (not a normalized center proxy). -/
theorem based_round_growth {P:ℂ → ℂ}{α q:ℂ}{R r:ℝ}(hR:0 < R)(hR1:R≤1)(hr:0 < r)
    (hP:DifferentiableOn ℂ P (ball (0:ℂ) 1))(hInj:InjOn P (ball 0 R))
    (hP0:P 0=α)(hOmit:∀u∈ball (0:ℂ) R,P u≠q)(hq:‖q-α‖=r):
    ∀u:ℂ,‖u‖≤R/2 → ‖P u-α‖≤16*r*(‖u‖/R):=by
  let Q:ℂ → ℂ:=fun z=>P ((R:ℂ)*z)
  have hRm:MapsTo (fun z:ℂ=>(R:ℂ)*z) (ball 0 1) (ball 0 R):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)
  have hQ:DifferentiableOn ℂ Q (ball 0 1):=hP.comp (by fun_prop) (hRm.mono_right (ball_subset_ball hR1))
  have hQi:InjOn Q (ball 0 1):=fun z hz w hw he=>mul_left_cancel₀ (by exact_mod_cast hR.ne') (hInj (hRm hz) (hRm hw) he)
  have hQ0:Q 0=α:=by simp [Q,hP0]
  have hD:‖deriv Q 0‖≤4*r:=by
    by_contra! h
    obtain ⟨z,hz,he⟩:=KoebeQuarter.quarter hQ hQi
      (show q∈ball (Q 0) (‖deriv Q 0‖/4) by rw [mem_ball,dist_eq_norm,hQ0,hq];linarith)
    exact hOmit _ (hRm hz) he
  intro u hu
  let z:ℂ:=u/(R:ℂ)
  have hz:‖z‖=‖u‖/R:=by dsimp [z];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le]
  have hz1:‖z‖≤1/2:=by rw [hz,div_le_iff₀ hR];linarith
  have hz2:‖z‖<1:=hz1.trans_lt (by norm_num)
  have hG:=UnboundedKoebeGrowth.growth hQ hQi hz2
  have hQu:Q z=P u:=by dsimp [Q,z];rw [mul_div_cancel₀ _ (by exact_mod_cast hR.ne')]
  rw [hQu,hQ0] at hG
  have hd:1/4≤(1-‖z‖)^2:=by nlinarith
  have hd0:0<(1-‖z‖)^2:=by linarith
  calc _≤‖deriv Q 0‖*‖z‖/(1-‖z‖)^2:=hG
    _≤(4*r*‖z‖)/(1-‖z‖)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hd0.le
    _≤(4*r*‖z‖)/(1/4):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _=16*r*(‖u‖/R):=by rw [hz];ring

/-- Local equality of actual round inverse and actual normalized
based lift. Exact F^n equation and omission of the real postcritical
set provide the local inverse uniqueness. -/
theorem actual_round_capture_from_based {d n M j:ℕ}(hd:2≤d){c α:ℂ}{P I g:ℂ → ℂ}{R r v x:ℝ}
    (hR:0 < R)(hR1:R≤1)(hP:Univ (centerMarks d c)ᶜ P)(hInj:InjOn P (ball 0 R))(hP0:P 0=α)
    (hI:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hF:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (P (I u))=P u)
    (A:RoundAt d c α n M r g v)(hv0:0 < v)(hv1:v≤1/2)(hx0:0 < x)(hx:x≤v/4)
    {Y:Bool → ℝ → ℂ}{V:Bool → ℝ → ℂ}(hLift:∀σ t,P (V σ t)=Y σ t)
    (hStep:∀σ t,I (V σ t)=V σ (t+n))
    (hTiny:∀σ t,t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ) → ‖V σ t‖≤R*x/32):
    Captures (criticalIter d c)^[n] n α Y (ball α (x*r)) j g:=by
  obtain ⟨i,hi,hiM,he⟩:=A.eq
  have hOmit:∀u∈ball (0:ℂ) R,P u≠criticalOrbit d c i:=by
    intro u hu h
    have hPnot:=hP.maps (ball_subset_ball hR1 hu)
    exact hPnot ⟨i,h.symm⟩
  have hG:=based_round_growth hR hR1 A.pos hP.diff hInj hP0 hOmit he.symm
  let δ:=R*x/16
  have hδ:0<δ:=by dsimp [δ];positivity
  have hδ1:δ≤1:=by dsimp [δ];have hh:0 < x∧x≤1/8:=⟨hx0,by linarith⟩;nlinarith
  have hδR:δ≤R/2:=by dsimp [δ];nlinarith [mul_nonneg hR.le (show 0≤1/8-x by linarith)]
  have hPmap:MapsTo P (ball 0 δ) (ball α (x*r)):=by
    intro u hu
    have hu':‖u‖<δ:=mem_ball_zero_iff.1 hu
    have h:=hG u (hu'.le.trans hδR)
    have hlt:16*(‖u‖/R)<x:=by
      change ‖u‖<R*x/16 at hu'
      rw [show 16*(‖u‖/R)=16*‖u‖/R by ring,div_lt_iff₀ hR]
      linarith
    rw [mem_ball_iff_norm]
    exact h.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hlt A.pos])
  obtain ⟨hm,hgc,hgm,hgi,hgfix,hgcontr⟩:=A.domain hv0 hv1 hx0 hx
  have hPi:ContinuousOn (fun u=>P (I u)) (ball 0 δ):=hP.diff.continuousOn.comp (hI.continuousOn.mono (ball_subset_ball hδ1))
    (fun u hu=>hIm (ball_subset_ball hδ1 hu))
  have hgP:ContinuousOn (fun u=>g (P u)) (ball 0 δ):=hgc.comp (hP.diff.continuousOn.mono (ball_subset_ball hδ1)) hPmap
  have hEq:∀u∈ball (0:ℂ) δ,P (I u)=g (P u):=by
    apply local_lift_eq (q:=(criticalIter d c)^[n]) isPreconnected_ball hPi hgP
    · intro u hu
      apply local_iterate_inj_of_avoids_marks hd c n
      rw [hF u (ball_subset_ball hδ1 hu)]
      exact hP.maps (ball_subset_ball hδ1 hu)
    · intro u hu;rw [hF u (ball_subset_ball hδ1 hu),hgi (P u) (hPmap hu)]
    · exact mem_ball_self hδ
    · simp [hI0,hP0,hgfix]
  refine ⟨hm,hgc,hgm,hgi,hgfix,hgcontr,?_,?_⟩
  · intro σ t ht
    have hV:V σ t∈ball (0:ℂ) δ:=mem_ball_zero_iff.2 ((hTiny σ t ht).trans_lt (by dsimp [δ];nlinarith [mul_pos hR hx0]))
    rw [←hLift σ t];exact hPmap hV
  · intro σ t ht
    have ht':t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=⟨ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right n (by omega:j+1≤j+2))⟩
    have hV:V σ t∈ball (0:ℂ) δ:=mem_ball_zero_iff.2 ((hTiny σ t ht').trans_lt (by dsimp [δ];nlinarith [mul_pos hR hx0]))
    rw [←hLift σ t,←hEq _ hV,hStep σ t,hLift σ (t+n)]

/-- Uniform actual small-denominator center round capture at the
appropriate integer depth. The center V comes from the exact same
selected pair and literal normalized Frame full return. -/
theorem actual_center_round_seed [Deg:CuspDegree] {C:ℝ}(hC:1≤C):
    ∃ R:ℝ,0 < R∧R≤1/4∧∀{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)
      {a b L C₁₇:ℝ}{V:Bool → ℝ → ℂ}(S:CenterRaySeed P a b L C₁₇ V)
      {M j:ℕ}{r v x:ℝ}{g:ℂ → ℂ}
      (A:RoundAt Deg.d c (P.G.H 1 1) P.F.n M r g v)
      (hv0:0 < v)(hv1:v≤1/2)(hx0:0 < x)(hx:x≤v/4)
      (hj:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*P.F.k*Real.log (2/(R*x/32)))≤(j*P.F.n:ℕ)),
      Captures (criticalIter Deg.d c)^[P.F.n] P.F.n (P.G.H 1 1)
        (fun σ t=>dynamicalDepthPoint Deg.d Deg.hd c (pairAngle a b σ) t) (ball (P.G.H 1 1) (x*r)) j g:=by
  obtain ⟨Cb,hCb,hWire⟩:=actual_frame_base_wire_inj (Deg:=Deg) hC
  let R:ℝ:=1/(4*Cb)
  have hR:0 < R:=by dsimp [R];positivity
  have hR1:R≤1/4:=by dsimp [R];rw [div_le_iff₀ (by positivity)];linarith
  refine ⟨R,hR,hR1,?_⟩
  intro Q p c P a b L C₁₇ V S M j r v x g A hv0 hv1 hx0 hx hj
  have hn:1 < P.F.n:=by change 1 < P.F.k*P.F.nm;have :=P.F.two_le;have :=P.F.nm_pos;nlinarith
  have hi:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hn)];norm_num
  have hP:=frame_cover P.F P.G P.T P.hS P.hT 1
  have hP0:P.F.P 1 0=P.G.H 1 1:=by
    have he:=(P.hT 1).A_eq 0 wire_zero
    rw [(P.hT 1).A_zero,neg_zero,exp_zero,hi] at he;exact he
  have hOne:(1:ℂ)∈S₀:=Or.inr ⟨1,by norm_num,by norm_num⟩
  have hInj:=hWire P.F c P.hc P.G P.T P.hS P.hPer P.hF P.hT P.hTau 1 1 hOne (P.F.P 1) hP (by rwa [hi])
  have hTiny:∀σ t,t∈Icc ((j*P.F.n:ℕ):ℝ) ((j+2)*P.F.n:ℕ) → ‖V σ t‖≤R*x/32:=by
    intro σ t ht
    exact (S.radial σ t).2.2 (R*x/32) (by positivity) (by nlinarith [mul_nonneg hR.le (show 0≤1/8-x by linarith)]) (hj.trans ht.1)
  exact actual_round_capture_from_based Deg.hd hR (hR1.trans (by norm_num)) hP hInj hP0
    (P.F.I_diff 1 P.F.n) (P.F.I_maps 1 P.F.n) (P.F.I_zero 1 P.F.n)
    (actual_frame_full_return P.F P.G P.T P.hT P.hTau 1) A hv0 hv1 hx0 hx
    (fun σ t=>(S.ends σ).lift t |>.2) (fun σ t=>by simpa using (S.shift σ 1 t).symm) hTiny

end GeneralMultibrot.ActualContainCenterCaptureSeed
