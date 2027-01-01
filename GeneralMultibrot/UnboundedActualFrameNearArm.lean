/- Actual normalized frame instantiation of Section 9.3 and the
degree-independent near-arm estimate in Section 11. The only
remaining quantitative input is the genuine shortened pair length
(radial hyperbolic distance), not sector topology or arm geometry. -/
module
public import GeneralMultibrot.UnboundedActualPairSector
public import GeneralMultibrot.UnboundedActualSectorBound
public import GeneralMultibrot.UnboundedNearArmMetric
public import GeneralMultibrot.UnboundedActualCenterFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedActualCenterNetLift (H)
open GeneralMultibrot.UnboundedActualPairSector GeneralMultibrot.UnboundedActualSectorBound
open GeneralMultibrot.UnboundedNearArmMetric GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.UnboundedActualFrameNearArm
set_option maxHeartbeats 2200000
variable [Deg:CuspDegree]

theorem actual_frame_pair_sector_near {C:ℝ} (hC:1≤C):
    ∃ C₉ B:ℝ,1≤C₉∧1≤B∧∀ F:Frame C,∀ c:ℂ,∀ hc:IsCenter Deg.d c F.n,
      (∀ i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      ∀ (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      (∀ i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀ i,(T i).η=F.η i ∧ (T i).y=F.y i ∧ (T i).τ=F.τ i)→
      ∀ i:ℤ,∀ y:ℂ,y.re=0→exp (-y)≠1→∀ (θ:ℝ) (L:ℝ→ℂ),Continuous L→Tendsto L atTop (𝓝 ((T i).A y))→
      (∀ s,L s∈ball (0:ℂ) 1∧F.P i (L s)=dynamicalDepthPoint Deg.d Deg.hd c θ s)→
      ∀ s:ℝ, ‖L s-F.η i‖≤C₉*(1/F.k+(1-‖L s‖)) ∧
      ∀ X:ℝ,0≤X→dd 0 (L s)≤Real.log F.k+X→
        ∃ t∈Icc (0:ℝ) (Real.log 2),dd (L s) ((T i).A t)≤X+B:=by
  obtain ⟨C',hCC',hData⟩:=data_of_frame hC
  have hC':1≤C':=hC.trans hCC'
  obtain ⟨A,hA,hSector⟩:=sector_bound hC'
  obtain ⟨K,hK,hCone⟩:=uniform_arm_cone hC'
  obtain ⟨V,hV,h69⟩:=lemma_6_9a hC'
  obtain ⟨B,hB,hNear⟩:=near_arm_metric hA hV hK
  refine ⟨A,B,hA,hB,?_⟩
  intro F c hc hCon G T hT hTau i y hy hyn θ L hLc hL0 hLe s
  obtain ⟨D,P,hk,hnm,hν,hν',hI,hη,hy',hτ,hx,hℓ⟩:=hData F
  have hh:D.h=F.h:=by simp [Data.h,Frame.h,hν',hnm]
  have hn:D.n=F.n:=by simp [Data.n,Frame.n,hk,hnm]
  have hFull:∀ (l:ℤ) t,0<t→D.R l (pt (D.η l) (D.y l) (P.τ l) t)=pt (D.η l) (D.y l) (P.τ l) (t/(Deg.d:ℝ)):=by
    intro l t ht
    rw [hη,hy',hτ]
    change D.I l D.n _=_
    rw [hI,hn]
    exact F.full_arm_shift l t ht
  let a:=i+(-1)*F.h
  let b:=i+1*F.h
  have ha:idx F.n i≠idx F.n a:=by
    have h:=F.ndvd_shift a 1 one_pos (by exact_mod_cast (show 1<F.k from F.two_le))
    apply idx_ne F.n_pos
    convert h using 1
    dsimp [a]
    ring
  have hb:idx F.n i≠idx F.n b:=by
    exact (idx_ne F.n_pos (F.ndvd_shift i 1 one_pos (by exact_mod_cast (show 1<F.k from F.two_le)))).symm
  have hTa:GoodCusp Deg.d F.n c G (idx F.n a) (F.P i) (T a):=by
    rw [←F.P_h i (-1)]
    exact hT a
  have hTb:GoodCusp Deg.d F.n c G (idx F.n b) (F.P i) (T b):=by
    rw [←F.P_h i 1]
    exact hT b
  have hCon':G.H (idx F.n i) 1∈phaseContacts Deg.d c F.n (idx F.n i):=by
    have he: F.P i 0=G.H (idx F.n i) 1:=by
      have h:=(hT i).A_eq 0 (by simp [H])
      rwa [(hT i).A_zero,neg_zero,exp_zero] at h
    rw [←he];exact hCon i
  have hηa:(T a).η=exp (D.t i (-1)*Complex.I):=by rw [(hTau a).1,←hη];simpa [a,hh] using D.t_eq i (-1)
  have hηi:(T i).η=exp (D.t i 0*Complex.I):=by rw [(hTau i).1,←hη];simpa using D.t_eq i 0
  have hηb:(T b).η=exp (D.t i 1*Complex.I):=by rw [(hTau b).1,←hη];simpa [b,hh] using D.t_eq i 1
  obtain ⟨r,hr,hR⟩:=actual_pair_radial_exit Deg.hd hc G (idx_lt F.n_pos i) (idx_lt F.n_pos a) (idx_lt F.n_pos b)
    ha hb (hT i) hTa hTb hCon' (D.t_mono i (show (-1:ℤ)<0 by norm_num)) (D.t_mono i (show (0:ℤ)<1 by norm_num))
    hηa hηi hηb hy hyn hLc hL0 hLe s
  have hNorm:‖L s‖<1:=mem_ball_zero_iff.1 (hLe s).1
  have hSec:InSector D P i (L s):=by
    refine ⟨r,hr,?_⟩
    rcases hR with ⟨v,hv,he⟩|⟨v,hv,he⟩|he
    · refine Or.inl ⟨a,Or.inr (Or.inr (by simp [a,hh])),v,hv,?_⟩
      rw [hη,hy',hτ]
      simpa [(hTau a).1,(hTau a).2.1,(hTau a).2.2] using he
    · refine Or.inl ⟨b,Or.inr (Or.inl (by simp [b,hh])),v,hv,?_⟩
      rw [hη,hy',hτ]
      simpa [(hTau b).1,(hTau b).2.1,(hTau b).2.2] using he
    · exact Or.inr he
  have hDist:=hSector D P hFull i (L s) hNorm hSec
  rw [hη,hk] at hDist
  refine ⟨hDist,?_⟩
  intro X hX hdd
  let A₀:ℝ→ℂ:=fun t=>(T i).A t
  have hAm:∀ t∈Icc (0:ℝ) (Real.log 2),(t:ℂ)∈H:=fun t ht=>by simpa [H] using ht.1
  have hAc:ContinuousOn A₀ (Icc 0 (Real.log 2)):=(hT i).A_cont.comp continuous_ofReal.continuousOn hAm
  have hA0:A₀ 0=0:=by simpa [A₀] using (hT i).A_zero
  have hAp:∀ t∈Icc (0:ℝ) (Real.log 2),‖A₀ t‖<1 ∧ ‖A₀ t-F.η i‖≤K*(1-‖A₀ t‖):=by
    intro t ht
    refine ⟨(hT i).A_maps _ (hAm _ ht),?_⟩
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,hA0,zero_sub,norm_neg,F.η_norm,norm_zero,sub_zero,mul_one]
      exact hK
    · have hpos:0<t/(2*π):=div_pos he (by positivity)
      have hAr: A₀ t=pt (F.η i) (F.y i) (F.τ i) (t/(2*π)):=by
        have hh' := (hT i).A_real _ hpos
        rw [(hTau i).1,(hTau i).2.1,(hTau i).2.2] at hh'
        have eqn:2*π*(t/(2*π))=t:=by field_simp
        simpa [A₀,eqn] using hh'
      rw [hAr,←hη,←hy',←hτ]
      exact hCone D P hFull i _ hpos
  have hAx:A₀ (Real.log 2)=D.x i:=by
    rw [hx]
    have he:2*π*GeneralMultibrot.UnboundedCenterAreaDegree.s₀=Real.log 2:=by
      unfold GeneralMultibrot.UnboundedCenterAreaDegree.s₀
      field_simp
    have hh:=(hT i).A_real _ GeneralMultibrot.UnboundedCenterAreaDegree.s₀_pos
    rw [(hTau i).1,(hTau i).2.1,(hTau i).2.2] at hh
    simpa [A₀,Frame.x,he] using hh
  obtain ⟨hVL,hVU,_,hVD⟩:=h69 D P i
  rw [←hAx,hk] at hVL hVU
  rw [←hAx,hk,hη] at hVD
  exact hNear (by exact_mod_cast F.two_le) (F.η_norm i) hNorm hX hdd hDist A₀ hAc hA0 hAp hVL hVU hVD

end GeneralMultibrot.UnboundedActualFrameNearArm
