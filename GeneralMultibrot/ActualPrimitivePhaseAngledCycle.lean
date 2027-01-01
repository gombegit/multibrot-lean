/- Genuine eventually-periodic angle families of the physical cycle.
All single-step forward phase images are exact by literal ray lifting
to prescribed physical preimages. The critical step is the full
d-root preimage, using actual zero-fill rotation. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularRootCoverage
public import GeneralMultibrot.ActualPrimitiveCriticalFillRotation
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPrimitiveCriticalFillRotation GeneralMultibrot.ActualPrimitiveRegularRootCoverage
namespace GeneralMultibrot.ActualPrimitivePhaseAngledCycle
set_option maxHeartbeats 2000000

def actualEventualAnglesAt {d:ℕ}{c:ℂ}(hd:2≤d)(K:Set ℂ):Set ℂ:=
  {v| ‖v‖=1∧(∃m n:ℕ,0<n∧v^(d^(m+n))=v^(d^m))∧
    ∃z∈K,Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c v) (𝓝[>]0) (𝓝 z)}

lemma eventual_angle_power {d:ℕ}{u:ℂ}(h:∃m n:ℕ,0<n∧u^(d^(m+n))=u^(d^m)):
    ∃m n:ℕ,0<n∧(u^d)^(d^(m+n))=(u^d)^(d^m):=by
  obtain ⟨m,n,hn,he⟩:=h
  refine ⟨m,n,hn,?_⟩
  rw[←pow_mul,←pow_mul,Nat.mul_comm d (d^(m+n)),Nat.mul_comm d (d^m),pow_mul,pow_mul,he]

lemma eventual_angle_root {d:ℕ}{u v:ℂ}(he:v^d=u)
    (h:∃m n:ℕ,0<n∧u^(d^(m+n))=u^(d^m)):
    ∃m n:ℕ,0<n∧v^(d^(m+n))=v^(d^m):=by
  obtain ⟨m,n,hn,hp⟩:=h
  refine ⟨m+1,n,hn,?_⟩
  rw[show m+1+n=m+n+1 by omega,pow_succ (d:ℕ),pow_succ (d:ℕ),
    Nat.mul_comm (d^(m+n)) d,Nat.mul_comm (d^m) d,pow_mul,pow_mul,he,hp]

theorem actual_eventual_angle_single_step_image {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d)(K:Set ℂ):
    (fun u:ℂ=>u^d) '' actualEventualAnglesAt (c:=c) hd K=
      actualEventualAnglesAt (c:=c) hd ((criticalIter d c) ''K):=by
  ext v;constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨y,hy,hyL⟩:=hu.2.2
    refine ⟨by rw[norm_pow,hu.1,one_pow],eventual_angle_power hu.2.1,criticalIter d c y,⟨y,hy,rfl⟩,?_⟩
    simpa [orbitPoint] using image_ray_lands hd (globalChart d hd) hc hu.1 1 hyL
  · intro hv
    obtain ⟨y,⟨x,hx,hxy⟩,hyL⟩:=hv.2.2
    obtain ⟨A,hA⟩:=exists_real_angle hv.1
    have hAL:A∈landingAngles d hd c y:=by
      change Tendsto (rayPt _ c (phaseAngle A)) _ _
      rwa[hA]
    obtain ⟨B,hBL,hPow⟩:=preimage_of_landing_ray_exact_phase hd hc hAL hxy
    have hP:(phaseAngle B)^d=v:=hPow.trans hA
    exact ⟨phaseAngle B,⟨norm_phaseAngle B,eventual_angle_root hP hv.2.1,x,hx,hBL⟩,hP⟩

theorem actual_critical_angle_full_root_step {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(hc:c∈multibrotSet d)(T:TrackedReturn d hd c p):
    (fun u:ℂ=>u^d) ⁻¹'actualEventualAnglesAt (c:=c) hd ((criticalIter d c) ''littleFill T.L)=
      actualEventualAnglesAt (c:=c) hd (littleFill T.L):=by
  ext u;constructor
  · intro hu
    change u^d∈actualEventualAnglesAt (c:=c) hd ((criticalIter d c) ''littleFill T.L) at hu
    have huN:‖u‖=1:=by
      have hn:‖u‖^d=1:=by rw[←norm_pow];exact hu.1
      exact ((pow_left_inj₀ (norm_nonneg u) zero_le_one (by omega:d≠0)).1) (by simpa using hn)
    obtain ⟨y,hy,hyL⟩:=hu.2.2
    obtain ⟨x,hx,_,hxL⟩:=ray_landing_pullback hd (globalChart d hd) hc huN hyL
    have hxK:x∈littleFill T.L:=by
      rw[←actual_critical_value_preimage_little_fill hd hp T]
      change criticalIter d c x ∈ criticalIter d c '' littleFill T.L
      rw [hx]
      exact hy
    exact ⟨huN,eventual_angle_root rfl hu.2.1,x,hxK,hxL⟩
  · intro hu
    change u^d∈actualEventualAnglesAt (c:=c) hd ((criticalIter d c) ''littleFill T.L)
    rw[←actual_eventual_angle_single_step_image hd hc (littleFill T.L)]
    exact ⟨u,hu,rfl⟩

end GeneralMultibrot.ActualPrimitivePhaseAngledCycle
