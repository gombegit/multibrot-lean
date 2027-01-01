/- Exact dense intrinsic root family from one genuine fixed-return
access, using the already proven analytic relative ray preimage
bijection. Every returned physical antecedent has a literal landing
in the same little fill, and is eventually periodic as a global angle. -/
module
public import GeneralMultibrot.ActualHybridMarkedPreimagePhases
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualHybridMarkedPreimagePhases GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPrimitiveRegularRootCoverage
set_option maxHeartbeats 2000000

def actualLittleEventualAngles {d p:ℕ}{c:ℂ}(hd:2≤d)(L:LittleReturn d c p):Set ℂ:=
  {v| ‖v‖=1∧(∃m n:ℕ,0<n∧v^(d^(m+n))=v^(d^m))∧
    ∃z∈littleFill L,Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c v) (𝓝[>]0) (𝓝 z)}

theorem actual_regular_intrinsic_root_cover {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c p)(C:ModelChart T)
    {x u v:ℂ}(hx:x∈littleFill T.L)(hu:‖u‖=1)(hv:‖v‖=1)
    (huP:u^(d^p)=u)(hvP:v^d=v)
    (huL:Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c u) (𝓝[>]0) (𝓝 x))
    (hvL:Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) C.a v) (𝓝[>]0) (𝓝 (C.J x)))
    (hvLim:Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun q=>globalChi d hd q.1 q.2) c u t))) (𝓝[>]0) (𝓝 v)):
    ∀m:ℕ,∀z:ℂ,z^(d^m)=v→∃r∈actualLittleEventualAngles hd T.L,‖r‖=1∧
      Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun q=>globalChi d hd q.1 q.2) c r t))) (𝓝[>]0) (𝓝 z):=by
  intro m z hz
  have hxP:orbitPoint d c x p=x:=by
    have h:=image_ray_lands hd (globalChart d hd) hc.1 hu p huL
    rw[huP] at h
    exact tendsto_nhds_unique h huL
  have hJxP:orbitPoint d C.a (C.J x) 1=C.J x:=by
    have h:=image_ray_lands hd (globalChart d hd) C.ha.1 hv 1 hvL
    rw[pow_one,hvP] at h
    exact tendsto_nhds_unique h hvL
  have hRegC:∀y∈littleFill T.L,((criticalIter d c)^[p])^[m] y=x→
    cycleMultiplier d c y (p*m)≠0:=by
    intro y _ hy
    apply actual_preperiodic_multiplier_ne_zero hd hc hp (x:=x) ?_ hxP
    change (criticalIter d c)^[p*m] y=x
    rwa[iterate_mul]
  have hRegA:∀y:ℂ,(criticalIter d C.a)^[m] y=C.J x→cycleMultiplier d C.a y m≠0:=by
    intro y hy
    exact actual_preperiodic_multiplier_ne_zero hd C.ha one_pos hy hJxP
  obtain ⟨H,hBij,hProp⟩:=actual_hybrid_marked_preimage_phase_bijection (q:=1) hd hp one_pos
    hc.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hx hu
    (by simpa only[Nat.mul_one] using huP) hv huL hvL hvLim hRegC hRegA
  obtain ⟨r,hr,hHr⟩:=hBij.surjOn hz
  obtain ⟨y,hy,hyF,hyRay⟩:=hr.2.2
  have hrP:r^(d^(p*m))=u:=hr.2.1
  have he:r^(d^(p*m+p))=r^(d^(p*m)):=by rw[pow_add,pow_mul,hrP,huP]
  have hrA:r∈actualLittleEventualAngles hd T.L:=⟨hr.1,⟨p*m,p,hp,he⟩,y,hy,hyRay⟩
  exact ⟨r,hrA,hr.1,hHr ▸ (hProp r hr).1⟩

end GeneralMultibrot.ActualPrimitiveRegularRootCoverage
