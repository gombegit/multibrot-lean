/- Attach actual named center-frame metric to a Sat's physical disk marks.
No choice of index shift or equality of arbitrary based covers is made. -/
module
public import GeneralMultibrot.UnboundedSibling19ActualCenterClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Sat Disks)
open UnboundedActualCenterFrame UnboundedActualCenterWind UnboundedActualCenterCuspFamily
open UnboundedCenterIntegerIndex UnboundedActualCenterNetLift UnboundedActualRayPairEnd
open UnboundedDiskMetric CenterPhaseDynamics CenterContactDynamics
open ActualDynamicalRayOrder
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1700000

theorem center_metric_from_frame (Z:Sat C Λ)(D:Disks Z){C₁ R M L:ℝ}
    (F:Frame C₁)(hn:F.n=Z.Z.n)(hk:F.k=Z.Z.k)
    {c:ℂ}(hc:IsCenter Deg.d c F.n)
    (hW:∀ i:ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx F.n i))
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hP:∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))
    (G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ→CuspTuple)
    (hGood:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)
    (hL:1≤L)(hLM:L^2≤M*Z.U)
    (hRad:∀{f θ:ℝ}{V:ℝ→ℂ}{s:ℝ},f∈Ioo (-(1/2):ℝ) (1/2)→
      Pair Deg.d F.n Deg.hd c G (idx F.n 1) f θ→phaseAngle f^Deg.d≠phaseAngle f→
      End Deg.d Deg.hd c (F.P 1) (T 1).A f θ V→
      2*(F.n:ℝ)*L^2≤s→dd 0 (V s)≤Real.log F.k+R*Real.sqrt L):
    Nonempty (CenterMetric Z D C₁ R M):=by
  have hn2:2≤F.n:=by have h1:=F.two_le;have h2:=F.nm_pos;unfold Frame.n;nlinarith
  have hidx:=idx_one hn2
  have hD:D.W 1 0=c:=by
    have hd:Deg.d≠0:=by have:=Deg.hd;omega
    rw [hW,hidx]
    simp [orbitPoint,criticalIter,hd]
  subst c
  have hMarks:(range fun i:ℤ=>D.W i 0)=centerMarks Deg.d (D.W 1 0):=by
    ext z;constructor
    · rintro ⟨i,rfl⟩
      exact ⟨idx F.n i,(hW i).symm⟩
    · rintro ⟨m,rfl⟩
      refine ⟨(m:ℤ),?_⟩
      change D.W (m:ℤ) 0=orbitPoint Deg.d (D.W 1 0) 0 m
      rw [hW]
      have hi:idx F.n (m:ℤ)=m%F.n:=by exact_mod_cast (idx_cast F.n_pos (m:ℤ))
      rw [hi]
      exact (ActualShortestPortraitSector.orbitPoint_mod_period hc.periodic m).symm
  have hG:G.H 1 1∈phaseContacts Deg.d (D.W 1 0) F.n 1:=by
    have he: F.P 1 0=G.H 1 1:=by
      have h:=(hGood 1).A_eq 0 wire_zero
      rw [(hGood 1).A_zero,neg_zero,Complex.exp_zero,hidx] at h
      exact h
    rw [←he,←hidx]
    exact hP 1
  exact ⟨⟨F,hn,hk,hc,hS,hMarks,G,hG,T,hGood,hTau,L,hL,hLM,hRad⟩⟩
end GeneralMultibrot.ActualSibling19
