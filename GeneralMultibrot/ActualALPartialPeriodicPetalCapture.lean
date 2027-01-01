/- AL6.5 exact periodic petal at the end of any selected true
partial lift of the critical-value petal. The entire old raw
tail is injective before its one critical step. The actual
corresponding new little phase maps bijectively to the central
little fill under that same tail. Full critical-petal preimage
then identifies EVERY partial-source lift endpoint, even if the
target point itself is the critical value. No false equality of
whole critical flower preimages. -/
module
public import GeneralMultibrot.ActualValuePhaseRawCore
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualPhaseARelativeAttachment
public import GeneralMultibrot.PrimitiveFreeSideAccess

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.PrimitiveFreeSideAccess GeneralMultibrot.ActualArbitraryChildPhaseNoncut
noncomputable section
namespace GeneralMultibrot.ActualALPartialPeriodicPetalCapture
set_option maxHeartbeats 2300000

theorem actual_AL_partial_periodic_petal_capture {d n m:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hmn:m≤n)
    {c a:ℂ}(L:LittleReturn d c n)(R:ReturnGeom L)
    {V W:Set ℂ}(hVo:IsOpen V)(hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ)
    (ha:(criticalIter d c)^[m] a∈V)
    (hW:W=connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a)
    (hAvoid:∀z∈W,∀j<m-1,(criticalIter d c)^[j] z≠0)
    (hCapture:(criticalIter d c)^[n-m+1] '' littleFill L⊆closure W)
    {p z:ℂ}(hp:p∈criticalIter d c '' littleFill L)(hpV:p∈V)
    (hz:z∈closure W)(hF:(criticalIter d c)^[m] z=p):
    z∈(criticalIter d c)^[n-m+1] '' littleFill L:=by
  let f:=criticalIter d c
  let F:=f^[m]
  let G:=f^[m-1]
  let K:=littleFill L
  let C:=f^[n-m+1] '' K
  have hFcont:Continuous F:=return_continuous d c m
  have hFG(u:ℂ):f (G u)=F u:=by rw [←iterate_succ_apply' f,show (m-1).succ=m by omega]
  have hGi:InjOn G W:=by
    rw [hW]
    exact value_phase_tail_injective hd c hm hVo hVb hVf ha (hW ▸ hAvoid)
  have hGz:G z∈K:=by
    have he:f (G z)∈f '' K:=by rw [hFG];change (criticalIter d c)^[m] z∈_;rw [hF];exact hp
    have hFull:=actual_first_phase_fill_full_preimage hd hn L R.Ueq R.zero
    change G z∈littleFill L
    rw [←hFull]
    exact he
  have hCbij:BijOn G C K:=by
    by_cases he:n-m+1=n
    · have hm1:m=1:=by omega
      have hG:G=id:=by dsimp[G];rw [hm1,Nat.sub_self,iterate_zero]
      have hCK:C=K:=by change f^[n-m+1] '' K=K;rw [he];exact actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero
      rw [hG,hCK]
      exact bijOn_id _
    · have hj:n-m+1<n:=lt_of_le_of_ne (by omega) he
      obtain ⟨e,hE⟩:=actual_positive_little_phase_homeomorph hd hn (show 0<n-m+1 by omega)
        hj L R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero
      have hExp:n-(n-m+1)=m-1:=by omega
      refine ⟨?_,?_,?_⟩
      · intro u hu
        change f^[m-1] u∈K
        rw [←hExp,←hE ⟨u,hu⟩]
        exact (e ⟨u,hu⟩).2
      · intro u hu v hv huV
        have hEu: (e ⟨u,hu⟩).val=G u:=by
          rw [hE,hExp]
        have hEv: (e ⟨v,hv⟩).val=G v:=by
          rw [hE,hExp]
        exact congrArg Subtype.val (e.injective (Subtype.ext (hEu.trans (huV.trans hEv.symm))))
      · intro v hv
        let u:=e.symm ⟨v,hv⟩
        refine ⟨u.1,u.2,?_⟩
        change f^[m-1] u.1=v
        rw [←hExp,←hE u]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
  obtain ⟨w,hw,hwG⟩:=hCbij.surjOn hGz
  have hwF:F w=p:=by rw [←hFG,hwG,hFG];exact hF
  have hClose(z:ℂ)(hz: z∈closure W)(hFz:F z=p):z∈W:=by
    rw [hW] at hz ⊢
    exact closure_component_inside (hVo.preimage hFcont) (Set.mem_preimage.mpr (hFz.symm ▸ hpV)) hz
  have hz':z∈W:=hClose z hz hF
  have hw':w∈W:=hClose w (hCapture hw) hwF
  exact (hGi hw' hz' hwG) ▸ hw

end GeneralMultibrot.ActualALPartialPeriodicPetalCapture
