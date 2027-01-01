/-
Exact regular preimage phase transfer of one actual marked periodic
access through a genuine old hybrid chart. Every true physical phase
lifting the prescribed ray into the true little filled set corresponds
to exactly one intrinsic d^m root of its actual transferred phase;
conversely every intrinsic preimage phase is obtained. Both actual
ray landing and full circular limit are retained.
-/
module
public import GeneralMultibrot.ActualHybridPreperiodicAccess
public import GeneralMultibrot.ActualExactPreimageRayPhase

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridPreperiodicAccess
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RayPullbackLanding
noncomputable section
namespace GeneralMultibrot.ActualHybridMarkedPreimagePhases
set_option maxHeartbeats 2200000

/-- Explicit physical phase set lifting the marked phase through the
nth-return m times, with genuine landing in the old true little fill. -/
def physicalMarkedLiftPhases {d n:ℕ} {c:ℂ} (L:LittleReturn d c n) (hd:2≤d)
    (m:ℕ) (b u:ℂ) : Set ℂ :=
  {w:ℂ|‖w‖=1 ∧ w^(d^(n*m))=u ∧ ∃z∈littleFill L,
    ((criticalIter d c)^[n])^[m] z=b ∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)}

/-- Mark-specific exact phase lift through actual hybrid conjugacy.
The known target circular limit is retained by uniqueness of limits. -/
theorem actual_hybrid_marked_preimage_phase {d n m q:ℕ} (hd:2≤d) (hn:0<n) (hq:0<q)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u v z w:ℂ} (hz:z∈littleFill L) (hZ:((criticalIter d c)^[n])^[m] z=b)
    (hw:‖w‖=1) (hwP:w^(d^(n*m))=u) (huP:u^(d^(n*q))=u)
    (hwRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v)) :
    ∃ p:ℂ,‖p‖=1 ∧ p^(d^m)=v ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 (J z)) := by
  have hPres:w^(d^(n*(m+q)))=w^(d^(n*m)) := by rw [Nat.mul_add,pow_add,pow_mul,hwP,huP]
  obtain ⟨p,v',hp,hv',hpPow,hvPer,hpL,hvL,hpRay,hvRay⟩ :=
    hybrid_preperiodic_ray_transfer hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hw hPres hwRay
  rw [hwP] at hvL
  have he:v'=v:=tendsto_nhds_unique hvL hvLim
  rw [he] at hpPow
  exact ⟨p,hp,hpPow,hpL,hpRay⟩

/-- Full exact regular marked preimage phase correspondence. The only
regularity hypotheses are genuine noncriticality of the corresponding
model/source finite preimages, as holds when the marked dividing
point avoids the relevant postcritical orbit. Full old-filling and
true hybrid conjugacy give every target preimage a source preimage.
-/
theorem actual_hybrid_marked_preimage_phase_bijection {d n m q:ℕ} (hd:2≤d) (hn:0<n) (hq:0<q)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u v:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1) (huP:u^(d^(n*q))=u) (hv:‖v‖=1)
    (huRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (hRegC:∀z∈littleFill L,((criticalIter d c)^[n])^[m] z=b→cycleMultiplier d c z (n*m)≠0)
    (hRegA:∀z:ℂ,(criticalIter d a)^[m] z=J b→cycleMultiplier d a z m≠0) :
    ∃ H:ℂ→ℂ,BijOn H (physicalMarkedLiftPhases L hd m b u) {p:ℂ|p^(d^m)=v} ∧
      ∀w∈physicalMarkedLiftPhases L hd m b u,
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w)) ∧
        ∀z∈littleFill L,((criticalIter d c)^[n])^[m] z=b→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H w)) (𝓝[>] 0) (𝓝 (J z)) := by
  classical
  let X:=physicalMarkedLiftPhases L hd m b u
  let Y:Set ℂ:={p:ℂ|p^(d^m)=v}
  let F:=(criticalIter d c)^[n]
  let g:=criticalIter d a
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hKVL:littleFill L⊆L.V := (littleFill_subset_U L).trans hUV
  have hKiter(z:ℂ) (hz:z∈littleFill L) (i:ℕ):F^[i] z∈littleFill L := by
    intro k
    change F^[k] (F^[i] z)∈L.U
    rw [←Function.iterate_add_apply]
    exact hz _
  have hConjIter(z:ℂ) (hz:z∈littleFill L) (i:ℕ):J (F^[i] z)=g^[i] (J z) := by
    induction i with
    | zero=>rfl
    | succ i ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hConj _ (hKV (hKiter z hz i)),ih]
  have hChoose (w:X):∃p∈Y,
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 p) ∧
      ∀z∈littleFill L,F^[m] z=b→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 (J z)) := by
    obtain ⟨z,hz,hZ,hRay⟩:=w.2.2.2
    obtain ⟨p,hp,hpP,hpLim,hpRay⟩:=actual_hybrid_marked_preimage_phase hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hZ w.2.1 w.2.2.1 huP hRay hvLim
    refine ⟨p,hpP,hpLim,?_⟩
    intro z' hz' hZ' hRay'
    exact (tendsto_nhds_unique hRay hRay') ▸ hpRay
  choose H' hH' using hChoose
  let H:ℂ→ℂ:=fun w=>if hw:w∈X then H' ⟨w,hw⟩ else 0
  have hH (w:ℂ) (hw:w∈X):H w=H' ⟨w,hw⟩ := by simp [H,hw]
  have hProps:∀w∈X,H w∈Y ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w)) ∧
      ∀z∈littleFill L,F^[m] z=b→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H w)) (𝓝[>] 0) (𝓝 (J z)) := by
    intro w hw
    rw [hH w hw]
    exact hH' ⟨w,hw⟩
  have hMap:MapsTo H X Y := fun w hw=>(hProps w hw).1
  have hInj:InjOn H X := by
    intro w hw t ht he
    obtain ⟨z,hz,hZ,hzRay⟩:=hw.2.2
    obtain ⟨z',hz',hZ',hz'Ray⟩:=ht.2.2
    have hpRay:=(hProps w hw).2.2 z hz hZ hzRay
    have hpRay':=(hProps t ht).2.2 z' hz' hZ' hz'Ray
    rw [he] at hpRay
    have heJ:=tendsto_nhds_unique hpRay hpRay'
    have heZ:=hJi (hKVL hz) (hKVL hz') heJ
    rw [←heZ] at hz'Ray
    exact landing_power_injective hd (globalChart d hd) hc (hRegC z hz hZ) hw.1 ht.1 hzRay hz'Ray (hw.2.1.trans ht.2.1.symm)
  have hSurj:SurjOn H X Y := by
    intro p hp
    have hpN:‖p‖=1 := by
      have he:=congrArg norm (show p^(d^m)=v from hp)
      rw [norm_pow,hv] at he
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (by omega:d≠0))).mp he
    have hpRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (p^(d^m))) (𝓝[>] 0) (𝓝 (J b)) := by
      rw [show p^(d^m)=v from hp];exact hvRay
    obtain ⟨z',hz',hzJ,hz'Ray⟩:=ray_landing_pullback_iterate hd (globalChart d hd) ha hpN m hpRay
    have hzK:z'∈filledJuliaSet d a := (isClosed_filledJuliaSet hd a).closure_eq ▸ hzJ.1
    rw [←hImg] at hzK
    obtain ⟨z,hz,hJz⟩:=hzK
    have hZ:F^[m] z=b := hJi (hKVL (hKiter z hz m)) (hKVL hb) (by rw [hConjIter z hz m,hJz];exact hz')
    have hFZ:orbitPoint d c z (n*m)=b := by change (criticalIter d c)^[n*m] z=b;rw [Function.iterate_mul];exact hZ
    obtain ⟨θ,hθ⟩:=exists_real_angle hu
    have hθRay:θ∈landingAngles d hd c b := by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>] 0) (𝓝 b)
      rw [hθ];exact huRay
    obtain ⟨α,hα,hαP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hθRay hFZ
    let w:=phaseAngle α
    have hw:w∈X := by
      change w∈X
      refine ⟨norm_phaseAngle α,?_,z,hz,hZ,hα⟩
      exact hαP.trans hθ
    refine ⟨w,hw,?_⟩
    have hPw:=hMap hw
    have hPwN:‖H w‖=1 := by
      have he:=congrArg norm (show (H w)^(d^m)=v from hPw)
      rw [norm_pow,hv] at he
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (by omega:d≠0))).mp he
    have hPwRay:=(hProps w hw).2.2 z hz hZ hα
    rw [hJz] at hPwRay
    exact landing_power_injective hd (globalChart d hd) ha (hRegA z' hz') hPwN hpN hPwRay hz'Ray
      ((show (H w)^(d^m)=v from hPw).trans (show p^(d^m)=v from hp).symm)
  exact ⟨H,⟨hMap,hInj,hSurj⟩,fun w hw=>(hProps w hw).2⟩

end GeneralMultibrot.ActualHybridMarkedPreimagePhases
