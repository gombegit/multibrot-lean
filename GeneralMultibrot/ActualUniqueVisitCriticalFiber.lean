/- For an actual return component whose target contains just one
possible absolute critical orbit time, its ramified fiber is unique.
The actual phase map before that time is conformally injective. -/
module
public import GeneralMultibrot.ActualClosedOrdinaryDisk
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualUniqueVisitCriticalFiber

theorem actual_unique_visit_critical_fiber {d n J:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hJ:0<J)(hJn:J≤n)
    (hOnly:∀j:ℕ,0<j  →  j≤n  →  (criticalIter d c)^[j] 0∈V  →  j=J)
    {a:ℂ}(ha:(criticalIter d c)^[n] a∈V)
    {b:ℂ}(hb:b∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a)
    (hCrit:(criticalIter d c)^[n-J] b=0):
    ∀z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a,
      (criticalIter d c)^[n] z=(criticalIter d c)^[n] b  →  z=b:=by
  let f:=criticalIter d c
  let k:=n-J
  let U:=connectedComponentIn (f^[n]⁻¹' V) a
  let W:=connectedComponentIn (f^[J]⁻¹' V) (f^[k] a)
  have hk:k≤n:=by dsimp[k];omega
  have hkJ:k+J=n:=by dsimp[k];omega
  have hJk:J+k=n:=by omega
  have hFA:f^[J] (f^[k] a)∈V:=by rwa [←iterate_add_apply,hJk]
  have hW:f^[k] '' U=W:=by
    have H:=phase_image_component hd c (n:=n) (i:=k) hk hVo hVb ha
    have he:n-k=J:=by dsimp[k];omega
    rw [he] at H
    exact H
  have hU:U=connectedComponentIn (f^[k]⁻¹' W) a:=by
    have hUsub:U⊆f^[k]⁻¹' W:=fun z hz=>hW ▸ mem_image_of_mem _ hz
    have haU:a∈U:=mem_connectedComponentIn ha
    have hA:a∈f^[k]⁻¹' W:=hUsub haU
    refine ((isPreconnected_connectedComponentIn : IsPreconnected U).subset_connectedComponentIn haU hUsub).antisymm ?_
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hA)
    intro z hz
    have hzW:f^[k] z∈W:=(connectedComponentIn_subset (f^[k]⁻¹' W) a) hz
    have hZ:f^[J] (f^[k] z)∈V:=(connectedComponentIn_subset (f^[J]⁻¹' V) _) hzW
    rwa [←iterate_add_apply,hJk] at hZ
  have hWo:IsOpen W:=(hVo.preimage (return_continuous d c J)).connectedComponentIn
  have hWb:IsBounded W:=(iterate_preimage_bounded hd c J hVb).subset (connectedComponentIn_subset _ _)
  have hWf:IsPreconnected Wᶜ:=actual_return_source_full hd hVo hVb hVf
  have hz0:(0:ℂ)∈W:=by
    rw [←hCrit,←hW];exact mem_image_of_mem _ hb
  have hW0:W=connectedComponentIn (f^[J]⁻¹' V) 0:=connectedComponentIn_eq hz0
  have h0V:f^[J] 0∈V:=(connectedComponentIn_subset (f^[J]⁻¹' V) _) hz0
  have hBefore:InjOn (f^[k]) U:=by
    rw [hU]
    apply actual_full_noncritical_iterate_inj hd c hWo hWb hWf
      (show f^[k] a∈W from hW ▸ mem_image_of_mem _ (mem_connectedComponentIn ha))
    intro z hz i hi he
    have hzU:z∈U:=hU.symm ▸ hz
    have hzV:f^[n] z∈V:=(connectedComponentIn_subset (f^[n]⁻¹' V) a) hzU
    have hfV:f^[n-i] 0∈V:=by
      rw [←he,←iterate_add_apply,show n-i+i=n by omega];exact hzV
    have hh:=hOnly (n-i) (by omega) (by omega) hfV
    omega
  have hSkip:∀z∈connectedComponentIn (f^[J]⁻¹' V) 0,∀ i : ℕ, 0 < i → i < J →  f^[i] z≠0:=by
    intro z hz i hi hiJ he
    have hzV:f^[J] z∈V:=(connectedComponentIn_subset (f^[J]⁻¹' V) 0) hz
    have hfV:f^[J-i] 0∈V:=by
      rw [←he,←iterate_add_apply,show J-i+i=J by omega];exact hzV
    have hh:=hOnly (J-i) (by omega) (by omega) hfV
    omega
  intro z hz he
  have hzk:f^[k] z∈W:=hW ▸ mem_image_of_mem _ hz
  have he':f^[J] (f^[k] z)=f^[J] 0:=by
    rw [←hCrit,←iterate_add_apply,←iterate_add_apply,hJk]
    exact he
  have H:=critical_return_fiber_unique hd c hJ hVo hVb hVf h0V hSkip _ (hW0 ▸ hzk) he'
  exact hBefore hz hb (H.trans hCrit.symm)

end GeneralMultibrot.ActualUniqueVisitCriticalFiber
