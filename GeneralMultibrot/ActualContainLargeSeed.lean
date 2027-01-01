/- Exact large-denominator center based capture. The chosen actual Frame universal cover and literal full-return lift yield a buffered true DiskAt, then the actual same-pair Prop11.3 radial bounds and exact shift give a physical capture at the chosen integer depth. -/
module
public import GeneralMultibrot.ActualContainCenterCaptureSeed
public import GeneralMultibrot.UnboundedActualBasedCaptureDomain
public import GeneralMultibrot.UnboundedActualFrameInjectivity
public import GeneralMultibrot.UnboundedActualFrameReturnControls
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualFrameReturnPhysical
open GeneralMultibrot.UnboundedActualFrameInjectivity GeneralMultibrot.UnboundedActualFrameReturnControls
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.UnboundedActualCenterNetLift
namespace GeneralMultibrot.ActualContainCenterCaptureSeed
set_option maxHeartbeats 1400000
variable [Deg:CuspDegree]

/-- The actual center's buffered based inverse comes from the literal
Frame, independently of all subsequent parameter motion. -/
theorem actual_center_based_disk {C:ℝ}(hC:1≤C):
    ∃ a₀ c₇:ℝ,∃k₀:ℕ,6≤a₀∧0 < c₇∧c₇≤1∧
    ∀{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c),k₀≤P.F.k → 
      DiskAt Deg.d P.F.n P.F.k c (P.G.H 1 1) (P.F.P 1) (P.F.I 1 P.F.n) a₀ (1-c₇/P.F.k):=by
  obtain ⟨a₀,k₀,ha₀,hInj⟩:=actual_uniform_frame_based_injectivity (Deg:=Deg) hC
  obtain ⟨C₅,c₇,hq,hC₅,hc₇,hc₇',hq0,hq1,hControls⟩:=actual_frame_return_controls (Deg:=Deg) hC
  refine ⟨a₀,c₇,k₀,ha₀,hc₇,hc₇',?_⟩
  intro Q p c P hk
  have hn:1 < P.F.n:=by change 1 < P.F.k*P.F.nm;have :=P.F.two_le;have :=P.F.nm_pos;nlinarith
  have hi:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hn)];norm_num
  have hQ:=frame_cover P.F P.G P.T P.hS P.hT 1
  have hMap:MapsTo (P.F.P 1) (Dk P.F.k a₀) (centerMarks Deg.d c)ᶜ:=
    hQ.maps.mono_left (DiskAt.sub1 (by linarith:0≤a₀) (le_rfl))
  have hSub:Dk P.F.k a₀⊆ball (0:ℂ) 1:=DiskAt.sub1 (by linarith:0≤a₀) le_rfl
  have hP0:P.F.P 1 0=P.G.H 1 1:=by
    have he:=(P.hT 1).A_eq 0 wire_zero
    rw [(P.hT 1).A_zero,neg_zero,exp_zero,hi] at he;exact he
  have hinj:InjOn (P.F.P 1) (Dk P.F.k a₀):=
    ((hInj P.F hk c P.hc P.hS P.hPer P.G P.T P.hT P.hTau a₀ le_rfl).1 1).mono
      (fun u hu=>(mem_ball_zero_iff.1 hu).le)
  have hAvoid:∀u∈Dk P.F.k a₀,∀j:ℕ,1≤j → j≤P.F.n → P.F.P 1 u≠criticalOrbit Deg.d c j:=by
    intro u hu j hj hjn he
    exact hMap hu ⟨j,he.symm⟩
  have hInv:InvLift Deg.d c (P.F.P 1) (P.F.P 1) P.F.n (1-a₀/P.F.k) (P.F.I 1 P.F.n):=
    ⟨(P.F.I_diff 1 P.F.n).mono hSub,(P.F.I_maps 1 P.F.n).mono_left hSub,P.F.I_zero 1 P.F.n,
      fun u hu=>actual_frame_full_return P.F P.G P.T P.hT P.hTau 1 u (hSub hu)⟩
  have hContr:∀u∈Dk P.F.k a₀,‖P.F.I 1 P.F.n u‖≤(1-c₇/P.F.k)*‖u‖:=by
    intro u hu
    apply (hControls P.F 1).1.contr
    have h1:(1:ℝ)≤a₀:=by linarith
    have hk0:0<(P.F.k:ℝ):=by have :=P.F.two_le;positivity
    exact (mem_ball_zero_iff.1 hu).le.trans (by have h:=div_le_div_of_nonneg_right h1 hk0.le;linarith)
  exact ⟨hQ.diff,hP0,hinj,hAvoid,hInv,hContr⟩

/-- Initial actual large center capture at any chosen buffer a≥a₀,
a<k/2 and the corresponding genuine Prop11.3 integer depth. -/
theorem actual_center_large_seed {C:ℝ}(hC:1≤C):
    ∃ a₀ c₇:ℝ,∃k₀:ℕ,6≤a₀∧0 < c₇∧c₇≤1∧
    ∀{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)(hk:k₀≤P.F.k)
      {a b L C₁₇:ℝ}{V:Bool → ℝ → ℂ}(S:CenterRaySeed P a b L C₁₇ V)
      {j:ℕ}{u:ℝ}(hu₀:a₀≤u)(huk:u < (P.F.k:ℝ)/2)
      (hj:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*u)≤(j*P.F.n:ℕ)),
      let g:=gOf P.F.k (P.F.P 1) (P.F.I 1 P.F.n) a₀
      DiskAt Deg.d P.F.n P.F.k c (P.G.H 1 1) (P.F.P 1) (P.F.I 1 P.F.n) a₀ (1-c₇/P.F.k)∧
      Captures (criticalIter Deg.d c)^[P.F.n] P.F.n (P.G.H 1 1)
        (fun σ t=>dynamicalDepthPoint Deg.d Deg.hd c (pairAngle a b σ) t)
        (P.F.P 1 '' Dk P.F.k u) j g:=by
  obtain ⟨a₀,c₇,k₀,ha₀,hc₇,hc₇',hDisk⟩:=actual_center_based_disk (Deg:=Deg) hC
  refine ⟨a₀,c₇,k₀,ha₀,hc₇,hc₇',?_⟩
  intro Q p c P hk a b L C₁₇ V S j u hu₀ huk hj
  dsimp only
  have D:=hDisk P hk
  have hkR:0<(P.F.k:ℝ):=by have :=P.F.two_le;positivity
  have hq0:0≤1-c₇/(P.F.k:ℝ):=by
    rw [sub_nonneg,div_le_one hkR]
    have hK:(2:ℝ)≤P.F.k:=by exact_mod_cast P.F.two_le
    linarith
  have hq1:1-c₇/(P.F.k:ℝ)<1:=by have h:=div_pos hc₇ hkR;linarith
  have huK:u < (P.F.k:ℝ):=by linarith
  have hu1:1≤u:=by linarith
  have hRad:∀σ t,t∈Icc ((j*P.F.n:ℕ):ℝ) ((j+2)*P.F.n:ℕ) → V σ t∈Dk P.F.k u:=by
    intro σ t ht
    exact mem_ball_zero_iff.2 ((S.radial σ t).2.1 u hu1 huk (hj.trans ht.1))
  exact ⟨D,D.capture_seed (by have :=P.F.two_le;omega) hq0 hq1 (by linarith) hu₀ huK
    (fun σ t _=>(S.ends σ).lift t |>.2) hRad
    (fun σ t _=>by simpa using (S.shift σ 1 t).symm)⟩

end GeneralMultibrot.ActualContainCenterCaptureSeed
