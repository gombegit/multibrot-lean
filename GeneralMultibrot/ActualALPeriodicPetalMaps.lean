/-
Private general-degree Multibrot AL6.3. Each actual positive
little-return phase is genuinely a noncritical injective
one-step sheet onto the next actual phase. Every phase is
compact, connected, full and nontrivial, and the true
critical-zero petal is the ENTIRE inverse of the value petal.
This supplies the exact periodic petal data needed in the
d-way inverse fan exhaustion, independent of global MLC.
-/
module
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualPhaseARelativeAttachment

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualRawPhaseCapture
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicPetalMaps
set_option maxHeartbeats 1700000

theorem actual_positive_petal_step_inj {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:0 < i)(hiN:i < n)
    {c:ℂ}(L:LittleReturn d c n)(R:ReturnGeom L):
    InjOn (criticalIter d c) ((criticalIter d c)^[i] '' littleFill L):=by
  obtain ⟨e,he⟩:=actual_positive_little_phase_homeomorph hd hn hi hiN L
    R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero
  intro x hx y hy hf
  have hTail:(criticalIter d c)^[n-i] x=(criticalIter d c)^[n-i] y:=by
    rw [show n-i=(n-i-1)+1 by omega,iterate_succ_apply,iterate_succ_apply,hf]
  have hEq:e ⟨x,hx⟩=e ⟨y,hy⟩:=Subtype.ext (by rw [he,he];exact hTail)
  exact congrArg Subtype.val (e.injective hEq)

theorem actual_petal_step_image {d n i:ℕ}{c:ℂ}(L:LittleReturn d c n):
    criticalIter d c '' ((criticalIter d c)^[i] '' littleFill L)=
      (criticalIter d c)^[i+1] '' littleFill L:=by
  rw [image_image]
  congr 1
  funext z
  exact (iterate_succ_apply' _ _ _).symm

theorem actual_little_petal_all_geometry {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:i < n)
    {c:ℂ}(L:LittleReturn d c n)(R:ReturnGeom L):
    let Q:=(criticalIter d c)^[i] '' littleFill L
    IsCompact Q∧IsPreconnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial:=by
  let f:=criticalIter d c
  let Q:=f^[i] '' littleFill L
  have hK:=actual_little_fill_geometry hd hn L R.Ueq R.Vbounded R.Vfull R.skip R.zero
  have hQc:IsCompact Q:=hK.1.image (return_continuous d c i)
  have hQconn:IsPreconnected Q:=hK.2.1.image _ (return_continuous d c i).continuousOn
  have hEq:=little_phase_component hd L hK.2.1 hi.le (mem_image_of_mem (f^[i]) R.zero)
  have hQf:IsPreconnected Qᶜ:=by
    change IsPreconnected (f^[i] '' littleFill L)ᶜ
    rw [hEq]
    apply compact_preimage_component_full (return_continuous d c _) (iterate_isOpenMap hd c _) hK.1 hK.2.2.1
    rw [←hEq];exact hQc.isBounded
  obtain ⟨j,e,he⟩:=actual_arbitrary_little_phase_homeomorph hd hn hi L
    R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero
  obtain ⟨x,hx,y,hy,hxy⟩:=hK.2.2.2
  let x':Q:=e.symm ⟨x,hx⟩
  let y':Q:=e.symm ⟨y,hy⟩
  have hne:(x':ℂ)≠(y':ℂ):=by
    intro h
    have hEq:x'=y':=Subtype.ext h
    exact hxy (congrArg Subtype.val (e.symm.injective hEq))
  exact ⟨hQc,hQconn,hQf,x',x'.2,y',y'.2,hne⟩

theorem actual_positive_petal_avoids_zero {d n i:ℕ}{c:ℂ}(L:LittleReturn d c n)(R:ReturnGeom L)
    (hi:0 < i)(hiN:i < n):
    (0:ℂ)∉(criticalIter d c)^[i] '' littleFill L:=by
  rintro ⟨z,hz,h⟩
  exact R.skip z (littleFill_subset_U L hz) i hi hiN h

theorem actual_critical_petal_full_inverse {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (L:LittleReturn d c n)(R:ReturnGeom L):
    littleFill L=(criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L):=
  (actual_first_phase_fill_full_preimage hd hn L R.Ueq R.zero).symm

end GeneralMultibrot.ActualALPeriodicPetalMaps
