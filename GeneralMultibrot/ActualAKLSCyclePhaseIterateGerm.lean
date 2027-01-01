/- The true single-step physical phase germ relation implies the
literal i-fold comparison germ at any point in the critical little
fill. All intermediate source points belong the actual corresponding
phase by their definition. -/
module
public import GeneralMultibrot.ActualAKLSCyclePhaseGerms

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualAKLSCyclePhaseGerms
namespace GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
set_option maxHeartbeats 2500000

theorem actual_cycle_phase_iterate_germ {d n:ℕ}{hd:2≤d}{hn:0<n}{a b:ℂ}
    {A:TrackedReturn d hd a n}{B:TrackedReturn d hd b n}{H:ℂ→ℂ}
    (D:CyclePhaseGerms hd hn A B H){x:ℂ}(hx:x∈littleFill A.L)(i:Fin n):
    ∀ᶠ z in 𝓝 x,D.J i ((criticalIter d a)^[i.val] z)=(criticalIter d b)^[i.val] (H z):=by
  let f:=criticalIter d a
  let g:=criticalIter d b
  have hIter(k:ℕ)(hk:k<n):
      (fun z=>D.J ⟨k,hk⟩ (f^[k] z))=ᶠ[𝓝 x](fun z=>g^[k] (H z)):=by
    induction k with
    | zero=>
      simpa only [iterate_zero,id_eq,D.hJ0] using (Filter.EventuallyEq.rfl : H=ᶠ[𝓝 x]H)
    | succ k ih=>
      have hk':k<n:=by omega
      have hj:nextPhase hn (⟨k,hk'⟩:Fin n)=⟨k+1,hk⟩:=Fin.ext (Nat.mod_eq_of_lt hk)
      have hStep:=D.hStep ⟨k,hk'⟩ (f^[k] x) (mem_image_of_mem _ hx)
      rw [hj] at hStep
      have hT:Tendsto (f^[k]) (𝓝 x) (𝓝 (f^[k] x)):=(return_continuous d a k).continuousAt.tendsto
      have hLift:=hStep.comp_tendsto hT
      filter_upwards [ih hk',hLift] with z hz hStepZ
      change g (D.J ⟨k,hk'⟩ (f^[k] z))=D.J ⟨k+1,hk⟩ (f (f^[k] z)) at hStepZ
      change D.J ⟨k+1,hk⟩ (f^[k+1] z)=g^[k+1] (H z)
      rw [iterate_succ_apply',←hStepZ,hz,iterate_succ_apply']
  exact hIter i.val i.isLt

end GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
