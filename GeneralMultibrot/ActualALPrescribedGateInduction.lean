/- Exact physical prescribed-gate induction. The deepest
remaining reference lift is carried along at every step,
so the selected final outer angle is the originally
prescribed partial inverse angle, not a reselected root.
All actual avoiding geometric representatives retain the
one fixed horizontal class family. Only true reference
paths are cut-free. Recovered source pending fresh checks. -/
module
public import GeneralMultibrot.ActualALPrescribedGateStep

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualRayStripPullback
noncomputable section
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3800000

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
variable {St:StageStep hd c H L a i₀}
variable {A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)}
variable {B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)}
variable {G:StagePhysicalRegistry St A B}{X Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}

def PrescribedGatePair.changePetal {j k:ℕ}(P:PrescribedGatePair St A B G X Bad δ j)
    (hPet:P.x∈(criticalIter d c)^[k] '' littleFill L):PrescribedGatePair St A B G X Bad δ k:=
  ⟨P.i,P.x,P.y,P.z,P.ref,P.geom,P.α,P.β,P.k,P.n,P.refSide,P.geomSide,P.sameHigh,P.refPhys,P.geomPhys,
    hPet,P.coarse,P.geomCoarse,P.refNo,P.geomSafe,P.cutFree,P.cap,P.simple,P.avoid⟩

/-- The genuine prescribed step contract. This is furnished
by actual_AL_prescribed_gate_step, not a topological or
analytic transfer axiom. -/
def PrescribedStep :Prop:=
  ∀j<p*q,∀P:PrescribedGatePair St A B G X Bad δ (j+1),∀θ:ℝ,∀x:ℂ,
    ∀α:Path x (physicalStrip hd c (H/(d:ℝ),θ)),
      x∈(criticalIter d c)^[j] '' littleFill L→
      (∀t:I,criticalIter d c (α t)=P.ref t)→
      ∀ρ:Path (physicalStrip hd c (H/(d:ℝ),θ)) (physicalStrip hd c (H,θ)),
      (∀t:I,ρ t=physicalStrip hd c (H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ),θ))→
      ∃Q:PrescribedGatePair St A B G X Bad δ j,Q.x=x∧Q.z=physicalStrip hd c (H,θ)∧
        ∀t:I,Q.ref t=(α.trans ρ) t

theorem actual_AL_prescribed_packet_induction (hc:c∈multibrotSet d)(hH:0<H)
    (hStep:PrescribedStep (St:=St) (A:=A) (B:=B) (G:=G) (X:=X) (Bad:=Bad) (δ:=δ))
    (k m:ℕ)(hm:k+m≤p*q)(θ:ℝ){x:ℂ}
    (hx:x∈(criticalIter d c)^[k] '' littleFill L)
    (P:PrescribedGatePair St A B G X Bad δ (k+m))
    (α:Path x (physicalStrip hd c (H/(d:ℝ)^m,θ)))
    (hα:∀t:I,(criticalIter d c)^[m] (α t)=P.ref t):
    ∃Q:PrescribedGatePair St A B G X Bad δ k,Q.x=x∧Q.z=physicalStrip hd c (H,θ):=by
  induction m with
  | zero=>
    have hx':P.x=x:=by simpa using (hα 0).symm
    have hz':P.z=physicalStrip hd c (H,θ):=by simpa using (hα 1).symm
    exact ⟨P,hx',hz'⟩
  | succ m ih=>
    obtain ⟨R,ρ,β,hR,hMap,hρ,hβ⟩:=actual_AL_prescribed_reference_packet_step hd hc hH m θ P.ref α hα
    have hPet:(criticalIter d c)^[m] x∈(criticalIter d c)^[k+m] '' littleFill L:=by
      obtain ⟨v,hv,rfl⟩:=hx
      refine ⟨v,hv,?_⟩
      rw [Nat.add_comm k m,iterate_add_apply]
    obtain ⟨Q,hQx,hQz,hQref⟩:=hStep (k+m) (by omega) P ((d:ℝ)^m*θ) _ R hPet hMap ρ hρ
    exact ih (by omega) Q β (fun t=>(hβ t).trans (hQref t).symm)

/-- The first backward step from phase 1 lands in the
actual critical-zero petal. Use exact whole-return phase
identity to continue the prescribed packet from phase pq
and end in the literal chosen old host precursor phase. -/
theorem actual_AL_prescribed_full_gate_packet (hc:c∈multibrotSet d)(hH:0<H)(R:ReturnGeom L)
    (hStep:PrescribedStep (St:=St) (A:=A) (B:=B) (G:=G) (X:=X) (Bad:=Bad) (δ:=δ))
    {m:ℕ}(hm:0<m)(hm':m≤p*q)(θ:ℝ){x:ℂ}
    (hx:x∈(criticalIter d c)^[p*q-m+1] '' littleFill L)
    (P:PrescribedGatePair St A B G X Bad δ 1)
    (α:Path x (physicalStrip hd c (H/(d:ℝ)^m,θ)))
    (hα:∀t:I,(criticalIter d c)^[m] (α t)=P.ref t):
    ∃Q:PrescribedGatePair St A B G X Bad δ (p*q-m+1),Q.x=x∧Q.z=physicalStrip hd c (H,θ):=by
  let k:=p*q-m+1
  have hCycle:(criticalIter d c)^[p*q] '' littleFill L=littleFill L:=by
    rw [actual_little_phase_image_mod hd L R.Ueq R.Vconn R.Vbounded R.zero,Nat.mod_self]
    simp
  let s:=m-1
  have hs:s+1=m:=by dsimp[s];omega
  have hks:k+s=p*q:=by dsimp[k,s];omega
  let α₀:Path x (physicalStrip hd c (H/(d:ℝ)^(s+1),θ)):=α.cast rfl (by rw [hs])
  have hα0:∀t:I,(criticalIter d c)^[s+1] (α₀ t)=P.ref t:=by intro t;simpa [α₀,hs] using hα t
  obtain ⟨β,ρ,β',hβ,hMap,hρ,hβ'⟩:=actual_AL_prescribed_reference_packet_step hd hc hH s θ P.ref α₀ hα0
  have hPet:(criticalIter d c)^[s] x∈(criticalIter d c)^[p*q] '' littleFill L:=by
    obtain ⟨z,hz,rfl⟩:=hx
    refine ⟨z,hz,?_⟩
    rw [←hks,Nat.add_comm k s,iterate_add_apply,show s+k-m+1=k by omega]
  have hZero:(criticalIter d c)^[s] x∈(criticalIter d c)^[0] '' littleFill L:=by
    rw [hCycle] at hPet
    simpa using hPet
  obtain ⟨Q,hQx,hQz,hQref⟩:=hStep 0 (by omega) P ((d:ℝ)^s*θ) _ β hZero hMap ρ hρ
  let Q':PrescribedGatePair St A B G X Bad δ (k+s):=Q.changePetal (by
    rw [hks,hCycle];simpa using Q.petal)
  have hQ':∀t:I,(criticalIter d c)^[s] (β' t)=Q'.ref t:=by
    intro t
    exact (hβ' t).trans (hQref t).symm
  exact actual_AL_prescribed_packet_induction hc hH hStep k s (by omega) θ hx Q' β' hQ'

end GeneralMultibrot.ActualALMeasuredSelection
