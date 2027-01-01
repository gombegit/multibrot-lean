/- Complete true ray correspondence at a PREPERIODIC chosen
original mark in a fixed old hybrid chart. Use the exact
original inverse ray through its real point and the exact
model local inverse uniqueness to recover EVERY target ray.
No selection of a whole preimage component, cardinality
guess, or two-degree co-landing shortcut is required. -/
module
public import GeneralMultibrot.ActualALHybridCompleteMarks
public import GeneralMultibrot.ActualHybridPreperiodicAccess
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualB13ModelRawAnchorOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualHybridPreperiodicAccess GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_relative_preperiodic_single_mark_full_match {d N m q p:ℕ}(hd:2≤d)
    (hN:0<N)(hq:0<q)(hp:0<p){c:ℂ}(hc:c∈RepellingInfinite d)
    (T:TrackedReturn d hd c N)(Ca:ModelChart T)
    {z w:ℂ}(hz:z∈littleFill T.L)(hw:w∈littleFill T.L)
    (hF:((criticalIter d c)^[N])^[m] z=w)
    (hPer:orbitPoint d c w (N*p)=w)
    (hPhase:∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun x=>globalChi d hd x.1 x.2) c u) (𝓝[>]0) (𝓝 w)→
      u^(d^(N*q))=u)
    (hMatch:TrueGlobalMarkMatch hd c Ca.a Ca.J {w} {Ca.J w}):
    TrueGlobalMarkMatch hd c Ca.a Ca.J {z} {Ca.J z}:=by
  let f:=criticalIter d c
  let g:=criticalIter d Ca.a
  have hIter:=actual_model_chart_iterate_on_littleFill T Ca hz
  have hG:g^[m] (Ca.J z)=Ca.J w:=by rw[←hIter,hF]
  have hWp:orbitPoint d Ca.a (Ca.J w) p=Ca.J w:=by
    change g^[p] (Ca.J w)=Ca.J w
    rw[←actual_model_chart_iterate_on_littleFill T Ca hw p,←Function.iterate_mul,show f^[N*p] w=w from hPer]
  have hμ:=actual_preperiodic_multiplier_ne_zero hd Ca.ha hp
    (show orbitPoint d Ca.a (Ca.J z) m=Ca.J w from hG) hWp
  have hTransfer(u:ℂ)(hu:‖u‖=1)
      (hLand:Tendsto (rayPt (fun x=>globalChi d hd x.1 x.2) c u) (𝓝[>]0) (𝓝 z)):
      ∃v v':ℂ,‖v‖=1∧‖v'‖=1∧v^(d^m)=v'∧
        Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun x=>globalChi d hd x.1 x.2) c u t))) (𝓝[>]0) (𝓝 v)∧
        Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun x=>globalChi d hd x.1 x.2) c (u^(d^(N*m))) t))) (𝓝[>]0) (𝓝 v')∧
        Tendsto (rayPt (fun x=>globalChi d hd x.1 x.2) Ca.a v) (𝓝[>]0) (𝓝 (Ca.J z)):=by
    have hUland:=image_ray_lands hd (globalChart d hd) hc.1 hu (N*m) hLand
    have hUeq:orbitPoint d c z (N*m)=w:=by
      change f^[N*m] z=w
      rw[Function.iterate_mul]
      exact hF
    rw[hUeq] at hUland
    have hpU:=hPhase (u^(d^(N*m))) (by simp[hu]) hUland
    have hPer':u^(d^(N*(m+q)))=u^(d^(N*m)):=by rw[Nat.mul_add,pow_add,pow_mul,hpU]
    obtain ⟨v,v',hv,hv',hPow,_,hVL,hV'L,hVland,_⟩:=hybrid_preperiodic_ray_transfer
      hd hN hq hc.1 Ca.ha.1 T.L Ca.Jc Ca.Ji Ca.Vo Ca.KV Ca.VU Ca.Conj Ca.Img hz hu hPer' hLand
    exact ⟨v,v',hv,hv',hPow,hVL,hV'L,hVland⟩
  constructor
  · rintro ⟨u,b⟩ ⟨hu,hb,hLand⟩
    have he:b=z:=mem_singleton_iff.1 hb
    subst b
    obtain ⟨v,v',hv,_,_,hVL,_,hVland⟩:=hTransfer u hu hLand
    exact ⟨(v,Ca.J z),⟨hv,mem_singleton _,hVland⟩,rfl,hVL⟩
  · rintro ⟨v,b⟩ ⟨hv,hb,hLand⟩
    have he:b=Ca.J z:=mem_singleton_iff.1 hb
    subst b
    have hVL:=image_ray_lands hd (globalChart d hd) Ca.ha.1 hv m hLand
    rw[show orbitPoint d Ca.a (Ca.J z) m=Ca.J w from hG] at hVL
    obtain ⟨⟨u,w'⟩,⟨hu,hw',hUland⟩,hMarkEq,hUL⟩:=
      hMatch.2 (v^(d^m),Ca.J w) ⟨by simp[hv],mem_singleton _,hVL⟩
    have he:w'=w:=mem_singleton_iff.1 hw'
    subst w'
    obtain ⟨U,hU⟩:=exists_real_angle hu
    have hU':U∈landingAngles d hd c w:=by
      change Tendsto (rayPt _ c (phaseAngle U)) _ _
      rw[hU];exact hUland
    have hF':orbitPoint d c z (N*m)=w:=by
      change f^[N*m] z=w
      rwa[Function.iterate_mul]
    obtain ⟨V,hV,hPow⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hU' hF'
    rw[hU] at hPow
    obtain ⟨s,s',hs,hs',hsPow,hsLim,hs'Lim,hsLand⟩:=hTransfer (phaseAngle V) (norm_phaseAngle V) hV
    rw[hPow] at hs'Lim
    have hsE:s'=v^(d^m):=tendsto_nhds_unique hs'Lim hUL
    have hsV:s=v:=landing_power_injective hd (globalChart d hd) Ca.ha.1 hμ hs hv hsLand hLand
      (hsPow.trans hsE)
    exact ⟨(phaseAngle V,z),⟨norm_phaseAngle V,mem_singleton _,hV⟩,rfl,hsV ▸ hsLim⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
