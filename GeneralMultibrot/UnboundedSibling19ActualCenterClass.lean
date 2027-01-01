/- Actual physical center certificate for §19.1. The explicit radial
metric is precisely the degree-d Lemma 11.1 on genuinely nonfixed
periodic internal directions. No whole-copy or ray-localization premise. -/
module
public import GeneralMultibrot.UnboundedSibling19Final
public import GeneralMultibrot.UnboundedActualNormalizedCusp
public import GeneralMultibrot.ActualBasinRadialInvariant
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Disks InjDisks Entry sJ Sat)
open ParamRays (Full dp Par Wk dp_re)
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics CenterContactUniqueness
open ActualDynamicalRayOrder ActualRayReturnOrder
open UnboundedActualCenterCuspFamily UnboundedCenterIntegerIndex
open UnboundedActualRayPairEnd UnboundedDiskMetric
open UnboundedCenterGeometry UnboundedActualFrameUndo UnboundedActualCenterNetLift
open UnboundedActualCenterFrame UnboundedActualArmCusp UnboundedActualCenterWind
open ActualMovingDepthFamily ActualLogRayDepth ActualRayStripPullback
open ActualSiblingFam (k_le_n)
open UnboundedActualSiblingCenterSeed (φ actual_center_sibling_seed)
open ActualMotionQuasisymmetry UnboundedActualNormalizedCusp
open UnboundedSiblingAnglesGeneral
open ElementarySchottkyConsequences
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- Independent physical center and radial-metric data for an actual
Sat, with L² bounded by a uniform constant times the record height U. -/
structure CenterMetric (Z:Sat C Λ)(D:Disks Z)(C₁ R M:ℝ) where
  F:Frame C₁
  n_eq:F.n=Z.Z.n
  k_eq:F.k=Z.Z.k
  center:IsCenter Deg.d (D.W 1 0) F.n
  S_eq:(F.S:Set ℂ)=centerMarks Deg.d (D.W 1 0)
  marks_eq:(range fun i:ℤ=>D.W i 0)=centerMarks Deg.d (D.W 1 0)
  G:MarkedPhaseFamily Deg.d F.n (D.W 1 0)
  GMark:G.H 1 1∈phaseContacts Deg.d (D.W 1 0) F.n 1
  T:ℤ→CuspTuple
  good:∀ i,GoodCusp Deg.d F.n (D.W 1 0) G (idx F.n i) (F.P i) (T i)
  tau:∀ i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i
  L:ℝ
  Lge:1≤L
  Lbound:L^2≤M*Z.U
  radial:∀{f θ:ℝ}{V:ℝ→ℂ}{s:ℝ},f∈Ioo (-(1/2):ℝ) (1/2)→
    Pair Deg.d F.n Deg.hd (D.W 1 0) G (idx F.n 1) f θ→
    phaseAngle f^Deg.d≠phaseAngle f→
    End Deg.d Deg.hd (D.W 1 0) (F.P 1) (T 1).A f θ V→
    2*(F.n:ℝ)*L^2≤s→dd 0 (V s)≤Real.log F.k+R*Real.sqrt L

def CenterMetricClass {𝓒:Set (Sat C Λ)}(D:∀X∈𝓒,Disks X):Prop:=
  ∃ C₁ R M:ℝ,1≤C₁∧0≤R∧1≤M∧∀ Z hZ,Nonempty (CenterMetric Z (D Z hZ) C₁ R M)

lemma same_marked_phase {d n:ℕ}(hn:1≤n){c:ℂ}
    (G G':MarkedPhaseFamily d n c)(hMark:G.H 1 1=G'.H 1 1):
    EqOn (G.H 1) (G'.H 1) (closedBall (0:ℂ) 1):=by
  obtain ⟨B,hB⟩:=G.chart 1 hn
  obtain ⟨B',hB'⟩:=G'.chart 1 hn
  obtain ⟨ω,hω,hRot⟩:=actual_closed_chart_rotation
    (show JordanChart B.H from ⟨B.cont,B.bijClosed.injOn,B.holo⟩)
    (show JordanChart B'.H from ⟨B'.cont,B'.bijClosed.injOn,B'.holo⟩)
    B.bijInner B'.bijInner (B.base.trans B'.base.symm)
  have h1: (1:ℂ)∈closedBall 0 1:=by simp
  have hωC:ω∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hω.le
  have he:ω=1:=B'.bijClosed.injOn hωC h1 (by
    have h:=hRot 1 h1
    rw [mul_one,←hB,←hB',hMark] at h
    rw [hB'] at h
    exact h.symm)
  intro z hz
  rw [hB,hB',hRot z hz,he,one_mul]

lemma idx_one {n:ℕ}(hn:2≤n):idx n 1=1:=by
  have h:((1:ℤ)%(n:ℤ))=1:=Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1<n by omega))
  simp [idx,h]

def castFamily {d n m:ℕ}{c c':ℂ}(hn:n=m)(hc:c=c')(G:MarkedPhaseFamily d n c):MarkedPhaseFamily d m c':=hn ▸ hc ▸ G
lemma castFamily_H {d n m:ℕ}{c c':ℂ}(hn:n=m)(hc:c=c')(G:MarkedPhaseFamily d n c):
    (castFamily hn hc G).H=G.H:=by cases hn;cases hc;rfl

lemma physical_depth_eq {θ t:ℝ}{c:ℂ}:
    logRay Deg.d Deg.hd c (dp θ t)=dynamicalDepthPoint Deg.d Deg.hd c θ t:=by
  unfold dynamicalDepthPoint
  apply congrArg (logRay Deg.d Deg.hd c)
  apply Complex.ext <;> simp [dp,PrimitiveHullInversion.stripComplex] <;> ring

lemma based_seed_ball {Z:Sat C Λ}{D:Disks Z}{C₁ R M:ℝ}
    (Q:CenterMetric Z D C₁ R M)(hB:D.B 1 0=Q.G.H 1 1)
    {r:ℝ}(hr:r≤1):
    Q.F.P 1 '' ball 0 r⊆D.cov 1 '' ball 0 r:=by
  have hidx:=idx_one (show 2≤Q.F.n by rw [Q.n_eq];exact Z.Z.two_le.trans (k_le_n Z.Z))
  have hP1:Q.F.P 1 0=Q.G.H 1 1:=by
    have h:=(Q.good 1).A_eq 0 wire_zero
    rw [(Q.good 1).A_zero,neg_zero,Complex.exp_zero,hidx] at h
    exact h
  have hP:Univ (centerMarks Deg.d (D.W 1 0))ᶜ (Q.F.P 1):=Q.S_eq ▸ Q.F.P_univ 1
  have hD:Univ (centerMarks Deg.d (D.W 1 0))ᶜ (D.cov 1):=Q.marks_eq ▸ (D.based 1).1
  have hD0:D.cov 1 0=Q.F.P 1 0:=((D.based 1).2.trans hB).trans hP1.symm
  obtain ⟨η,hη,hRot⟩:=based_universal_covers_rotation hD hP hD0
  rintro z ⟨w,hw,rfl⟩
  refine ⟨η*w,?_,hRot w (ball_subset_ball hr hw)⟩
  rw [mem_ball_zero_iff,norm_mul,hη,one_mul]
  exact mem_ball_zero_iff.1 hw

/-- The true center-contact mark is the critical-value mark at phase 1.
The possible common shift in the based cover is irrelevant: the actual
cover differs by a rotation only. §17.12 and §17.9 provide the exact
index alignment independently of sibling estimates. -/
theorem actual_center_seed_of_metric {𝓒:Set (Sat C Λ)} {D:∀X∈𝓒,Disks X}
    (hC:0<C)(hE:Entry 𝓒)(hM:CenterMetricClass D):CenterSeed D:=by
  obtain ⟨C₁,R,M,hC₁,hR,hM₁,hMetric⟩:=hM
  obtain ⟨N₁,K₁,_,H1⟩:=Full.prop_17_12 (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky hE
  obtain ⟨N₂,K₂,H2⟩:=Cyc.prop_17_9 (C:=C) (Λ:=Λ) hC schottky hE (a := 1) (b := 1) (ε := 1) one_pos one_pos
  intro a ha
  obtain ⟨K,hK,H⟩:=actual_center_sibling_seed (Deg:=Deg) hC₁ hR ha
  refine ⟨K*M,max N₁ (max N₂ (⌈2*a⌉₊)),by nlinarith,?_⟩
  intro X hX W hk j hj hjq s hs
  have hk1:N₁≤X.k:=(le_max_left _ _).trans hk
  have hk2:N₂≤X.k:=(le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hka:2*a≤(X.k:ℝ):=(Nat.le_ceil (2*a)).trans (by exact_mod_cast (show ⌈2*a⌉₊≤X.k from (le_max_right _ _).trans ((le_max_right _ _).trans hk)))
  let D' := D X.sat hX
  obtain ⟨Q⟩:=hMetric X.sat hX
  have hn:Q.F.n=X.n:=Q.n_eq
  have hkk:Q.F.k=X.k:=Q.k_eq
  have hn2:2≤X.n:=X.Y.two_le.trans (k_le_n X.Y.toCyc)
  have hf2:2≤Q.F.n:=hn.symm ▸ hn2
  have hidx:=idx_one hf2
  let c:=D'.W 1 0
  have hcx:X.Y.ψ 0=c:=W.center_param
  let G':MarkedPhaseFamily Deg.d Q.F.n c := castFamily hn.symm hcx W.mark
  have hG':G'.H=W.mark.H:=castFamily_H _ _ _
  have hG'C:G'.H 1 1∈phaseContacts Deg.d c Q.F.n 1:=by
    rw [hG',hn,←hcx]; exact W.contact
  have hMark:Q.G.H 1 1=G'.H 1 1:=
    actual_center_phase_contacts_subsingleton Deg.hd Q.center 1 Q.GMark hG'C
  have hGCharts:=same_marked_phase (by omega:1≤Q.F.n) Q.G G' hMark
  have hα:theta Deg.d X.n W.A∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (G'.H 1 1):=by
    rw [hG'];exact W.alphaLand
  obtain ⟨Φ,u,β,ParW,WakeW⟩:=W.wake
  obtain ⟨_,_,_,⟨m,hm⟩,hEdge⟩:=H1 X hX hk1 Φ _ _ u ParW WakeW
  let i:=X.ix true+1
  have hJ:K₂*X.U≤K₂*X.U:=le_rfl
  have hSame :=(H2 X.sat hX hk2 (K₂*X.U) hJ 1 ⟨le_rfl,le_rfl⟩ i).1
  change X.Y.Same i (X.sat.edge+i) at hSame
  change X.sat.edge+i=1-X.Y.h at hEdge
  rw [hEdge] at hSame
  have hSame' : X.Y.Same i 1:=hSame.trans (Lim.same_edge X.Y.toCyc).symm
  have hBi:D'.B 1=D'.B i:= D'.B_same i 1 hSame'
  have hθland:=W.portraitLand i
  have hθland':X.θ i∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (G'.H 1 1):=by
    change X.θ i=theta Deg.d X.n W.A+m at hm
    rw [hm]
    exact landingAngles_add_int hα m
  have hB:D'.B 1 0=Q.G.H 1 1:=by
    rw [hBi,hMark]
    exact tendsto_nhds_unique hθland hθland'
  have hLand:∀ u∈Icc (1:ℕ) W.q,gam Deg.d Q.F.n W.A W.B W.q u∈
    landingAngles Deg.d Deg.hd c (Q.G.H 1 (phaseAngle (φ Deg.d W.q u))):=by
    intro u hu
    rw [hGCharts (show phaseAngle (φ Deg.d W.q u)∈closedBall (0:ℂ) 1 by rw [mem_closedBall_zero_iff,norm_phaseAngle]),hG',hn,←hcx]
    exact W.phiLand u hu
  have hjL:K*Q.L^2≤(j:ℝ):= (mul_le_mul_of_nonneg_left Q.Lbound (by linarith : 0≤K)).trans (by simpa [mul_assoc,Full.sat] using hj)
  have hka':2*a≤(Q.F.k:ℝ):=by rwa [hkk]
  have hh:=H Q.F c Q.center Q.G Q.T Q.S_eq Q.good Q.tau 1 hidx Q.L Q.Lge hka'
    (fun hα hP hN hV hs=>Q.radial hα hP hN hV hs) W.q W.q2 W.A W.B hLand j hjL hjq s hs
  have hRle:1-a/(Q.F.k:ℝ)≤1:=by
    have h0:0<(Q.F.k:ℝ):=by exact_mod_cast (show 0<Q.F.k by have:=Q.F.two_le;omega)
    linarith [div_nonneg (show 0≤a by linarith) h0.le]
  have hImage:=based_seed_ball Q hB hRle hh
  rw [hkk,hn,←hcx] at hImage
  rw [W.disk_center_actual _ (W.yz_re j s),Sb.yz,physical_depth_eq]
  exact hImage

end GeneralMultibrot.ActualSibling19
