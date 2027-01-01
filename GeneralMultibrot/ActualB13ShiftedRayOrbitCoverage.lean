/- Common actual ray at any cyclic choice of two periodic
dividing orbits gives coverage of the ENTIRE forward ray
portrait labels. It does not assume equal arbitrary anchor
choices, and works for distinct orbit lengths as well. -/
module
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_direct_shifted_landing_ray {d k:ℕ}(hd:2≤d){c z:ℂ}
    (hc:c∈multibrotSet d){A:ℝ}(hA:A∈landingAngles d hd c z):
    (d:ℝ)^k*A∈landingAngles d hd c ((criticalIter d c)^[k] z):=by
  have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) k hA
  change Tendsto (rayPt _ c (phaseAngle ((d:ℝ)^k*A))) _ _
  rw[show (d:ℝ)^k=((d^k:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact e

theorem actual_shifted_shared_ray_coverage {d p q:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hp:0<p)(hq:0<q)
    (hx:(criticalIter d a)^[p] x=x)(hy:(criticalIter d b)^[q] y=y)
    {i j:ℕ}(hi:i<p)(hj:j<q){θ:ℝ}
    (hA:θ∈landingAngles d hd a ((criticalIter d a)^[i] x))
    (hB:θ∈landingAngles d hd b ((criticalIter d b)^[j] y)):
    ∀k<p,∃l<q,∃θ':ℝ,
      θ'∈landingAngles d hd a ((criticalIter d a)^[k] x)∧
      θ'∈landingAngles d hd b ((criticalIter d b)^[l] y):=by
  intro k hk
  let r:=k+p-i
  let l:ℕ:=(r+j)%q
  let f:=criticalIter d a
  let g:=criticalIter d b
  have hr:r+i=k+p:=by dsimp[r];omega
  have hX:f^[r] (f^[i] x)=f^[k] x:=by
    rw[←iterate_add_apply,hr,iterate_add_apply,hx]
  have hPer:IsPeriodicPt g q y:=hy
  have hY:g^[r] (g^[j] y)=g^[l] y:=by
    rw[←iterate_add_apply]
    exact (hPer.iterate_mod_apply (r+j)).symm
  have hA':((d:ℝ)^r*θ)∈landingAngles d hd a (f^[r] (f^[i] x)):=
    actual_direct_shifted_landing_ray (k:=r) hd ha hA
  have hB':((d:ℝ)^r*θ)∈landingAngles d hd b (g^[r] (g^[j] y)):=
    actual_direct_shifted_landing_ray (k:=r) hd hb hB
  exact ⟨l,Nat.mod_lt _ hq,_,hX ▸ hA',hY ▸ hB'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
