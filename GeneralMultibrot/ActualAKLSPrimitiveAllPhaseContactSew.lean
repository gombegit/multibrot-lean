/- The true primitive contact comparison produces one global QC
contact chart for every actual phase, with the same chosen ray
transported by the actual power map and fixed Green-height
parametrization. Each chart matches the supplied open phase comparison
on the punctured phase near its actual beta mark. -/
module
public import GeneralMultibrot.ActualAKLSPhaseContactTransport

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair GeneralMultibrot.ActualAKLSPrimitiveContactSew
open GeneralMultibrot.ActualAKLSPhaseContactTransport
namespace GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew
set_option maxHeartbeats 4500000

theorem actual_contact_height_to_real_time {d n:ℕ}(hd:2≤d)(hn:0<n){a b u:ℂ}
    {J:ℂ→ℂ}
    (h:∃ε>0,∀s>0,s<ε→
      J (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u s ∧
      J=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)]
        (fun z=>globalChi d hd b (globalPhi d hd a z))):
    ∃T:ℝ,∀t≤T,
      J (realRayTime d hd a u n t)=realRayTime d hd b u n t∧
      J=ᶠ[𝓝 (realRayTime d hd a u n t)](fun z=>globalChi d hd b (globalPhi d hd a z)):=by
  obtain ⟨ε,hε,hLow⟩:=h
  let D:=Real.log ((d:ℝ)^n)
  have hD:0<D:=Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne')
  refine ⟨Real.log ε/D-1,?_⟩
  intro t ht
  have hT:t<Real.log ε/D:=by linarith
  have hTD:t*D<Real.log ε:=(lt_div_iff₀ hD).1 hT
  let s:=Real.exp (t*D)
  have hs:0<s:=Real.exp_pos _
  have hsε:s<ε:=(Real.lt_log_iff_exp_lt hε).1 hTD
  have heA:realRayTime d hd a u n t=rayPt (fun p=>globalChi d hd p.1 p.2) a u s:=rfl
  have heB:realRayTime d hd b u n t=rayPt (fun p=>globalChi d hd p.1 p.2) b u s:=rfl
  simpa only [heA,heB] using hLow s hs hsε

theorem actual_primitive_all_phase_contact_sew {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(B:CommonPrimitiveBeta C)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hH₀:NoWanderingDomains.IsQCAnalytic H₀ β₀)(hXY:H₀ B.x=B.y)
    (hImg:H₀ '' littleFill S.base.left.L=littleFill S.base.right.L)
    (hConj:∀ᶠ z in 𝓝 B.x,(criticalIter d b)^[n] (H₀ z)=H₀ ((criticalIter d a)^[n] z))
    (P:Fin n→ℂ→ℂ)
    (hComp:∀i:Fin n,∀ᶠ z in 𝓝 B.x,
      P i ((criticalIter d a)^[i.val] z)=(criticalIter d b)^[i.val] (H₀ z)):
    ∃J:Fin n→ℂ→ℂ,∃β:Fin n→NoWanderingDomains.BeltramiCoeff,
      ∀i:Fin n,
        let xi:=(criticalIter d a)^[i.val] B.x
        let yi:=(criticalIter d b)^[i.val] B.y
        let u:=(phaseAngle B.A)^(d^i.val)
        NoWanderingDomains.IsQCAnalytic (J i) (β i)∧J i xi=yi∧
        (∃T:ℝ,∀t≤T,
          J i (realRayTime d hd a u n t)=realRayTime d hd b u n t∧
          J i=ᶠ[𝓝 (realRayTime d hd a u n t)](fun z=>globalChi d hd b (globalPhi d hd a z)))∧
        ∃δ>0,∀z∈(((criticalIter d a)^[i.val] '' littleFill S.base.left.L)\{xi})∩ball xi δ,
          J i=ᶠ[𝓝 z]P i:=by
  classical
  have hn:=S.base.hn
  obtain ⟨J₀,bJ₀,hJ₀,hJXY,hRay,hCanon,hLocal⟩:=
    actual_primitive_one_phase_contact_sew hd ha hb C B hH₀ hXY hImg hConj
  have hH:=actual_contact_real_time_to_height hd hn (hRay B.A B.hA) (hCanon B.A B.hA)
  have hPerA:(criticalIter d a)^[n] B.x=B.x:=B.hxP.periodic.2
  have hPerB:(criticalIter d b)^[n] B.y=B.y:=B.hyP.periodic.2
  have hEach(i:Fin n):∃J:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      let xi:=(criticalIter d a)^[i.val] B.x
      let yi:=(criticalIter d b)^[i.val] B.y
      let u:=(phaseAngle B.A)^(d^i.val)
      NoWanderingDomains.IsQCAnalytic J β∧J xi=yi∧
      (∃T:ℝ,∀t≤T,J (realRayTime d hd a u n t)=realRayTime d hd b u n t∧
        J=ᶠ[𝓝 (realRayTime d hd a u n t)](fun z=>globalChi d hd b (globalPhi d hd a z)))∧
      ∃δ>0,∀z∈(((criticalIter d a)^[i.val] '' littleFill S.base.left.L)\{xi})∩ball xi δ,
        J=ᶠ[𝓝 z]P i:=by
    obtain ⟨J,β,hJ,hXY',hR,hP⟩:=actual_phase_contact_transport hd hn i.isLt.le ha hb S.base.left.L B.hx
      hPerA hPerB (norm_phaseAngle B.A) B.hA hJ₀ hJXY hH hLocal (hComp i)
    exact ⟨J,β,hJ,hXY',actual_contact_height_to_real_time hd hn hR,hP⟩
  choose J β hJ using hEach
  exact ⟨J,β,hJ⟩

end GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew
