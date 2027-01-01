/- The actual tracked primitive little cycle supplies every
hypothesis of the circle major-return theorem. No external-angle
lamination or concealed gap regularity hypothesis is used.
The endpoints are genuinely fixed by the literal full period,
and lie in the closure of the eventually landed angles of the
same central little filled set. -/
module
public import GeneralMultibrot.ActualPrimitiveAngularCycleMajor
public import GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPrimitivePhaseAngledCycle
open GeneralMultibrot.ActualPrimitiveClosedPhaseCycleExact GeneralMultibrot.ActualPrimitiveClosedPhaseUnlink
open GeneralMultibrot.ActualPrimitiveAngularGapSpan GeneralMultibrot.ActualPrimitiveAngularCycleMajor
open GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite
namespace GeneralMultibrot.ActualPrimitiveTrackedPeriodicMajor
set_option maxHeartbeats 2600000

theorem actual_tracked_primitive_periodic_major {d p:ℕ}(hd:2≤d)(hp:2≤p)
    {c:ℂ}(hc:c∈multibrotSet d)(T:TrackedReturn d hd c p)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill T.L)
      ((criticalIter d c)^[j] ''littleFill T.L))
    (hI:(actualEventualAnglesAt (c:=c) hd (littleFill T.L)).Infinite):
    ∃a b:ℝ,AngleGap (closure (actualEventualAnglesAt (c:=c) hd (littleFill T.L))) a b∧
      b<a+1∧(phaseAngle a)^(d^p)=phaseAngle a∧(phaseAngle b)^(d^p)=phaseAngle b:=by
  let K:=littleFill T.L
  let f:=criticalIter d c
  let S(i:ℕ):Set ℂ:=closure (actualEventualAnglesAt (c:=c) hd (f^[i] ''K))
  have hp0:0<p:=by omega
  have hS0:S 0=closure (actualEventualAnglesAt (c:=c) hd K):=by simp[S]
  have hS1:S 1=closure (actualEventualAnglesAt (c:=c) hd (f ''K)):=by simp[S]
  have hClose:S p=S 0:=by
    rw[hS0,show S p=closure (actualEventualAnglesAt (c:=c) hd (f^[p] ''K)) from rfl,
      actual_return_image_little_fill hd T.L T.hU T.hVc T.hVb T.h0]
  have hClosed:∀i≤p,IsClosed (S i):=fun i _=>isClosed_closure
  have hInf:∀i≤p,(S i).Infinite:=by
    intro i hi
    by_cases he:i=p
    · rw[he,hClose,hS0]
      exact hI.mono subset_closure
    · exact actual_all_closed_phase_angle_families_infinite hd hp0 hc T hI i (lt_of_le_of_ne hi he)
  have hUnit:∀i≤p,S i⊆{z:ℂ|‖z‖=1}:=fun i _=>
    closure_minimal (fun _ hz=>hz.1) (isClosed_eq continuous_norm continuous_const)
  have hRoot:S 0=(fun z:ℂ=>z^d)⁻¹'S 1:=by
    rw[hS0,hS1]
    exact (actual_closed_critical_full_root_step hd hp0 hc T).symm
  have hImage:∀i<p,(fun z:ℂ=>z^d) ''S i=S (i+1):=by
    intro i hi
    unfold S
    rw[actual_closed_eventual_angle_step hd hc, image_image]
    have he : (fun z=>criticalIter d c (f^[i] z))=f^[i+1] := (iterate_succ' f i).symm
    rw [he]
  have hKc: IsPreconnected K:=(actual_little_fill_geometry hd hp0 T.L T.hU T.hVb T.hVf T.hSkip T.h0).2.1
  have hKG:K⊆filledJuliaSet d c:=tracked_fill_subset_global hp0 T
  have hNo:∀i,0 < i → i<p→∀a b u v:ℝ,a<b→b<u→u<v→v<a+1→
      phaseAngle a∈S 0→phaseAngle b∈S i→phaseAngle u∈S 0→phaseAngle v∈S i→False:=by
    intro i hi hip a b u v hab hbu huv hv1 ha hb hu hv
    rw[hS0] at ha hu
    have hLi:IsPreconnected (f^[i] ''K):=hKc.image _ (return_continuous d c i).continuousOn
    have hLic:IsCompact (f^[i] ''K):=(littleFill_isCompact T.L).image (return_continuous d c i)
    have hLiG:f^[i] ''K⊆filledJuliaSet d c:=by
      rintro z ⟨x,hx,rfl⟩
      exact littleCycle_subset_filled hp0 T.L (mem_littleCycle.2 ⟨i,hip,x,hx,rfl⟩)
    have hDi:Disjoint K (f^[i] ''K):=by simpa using hDis 0 hp0 i hip hi.ne
    exact actual_closed_physical_angle_continua_unlink hd hc hKc hLi hLic hKG hLiG hDi
      hab hbu huv hv1 ha hb hu hv
  obtain ⟨a,b,hGap,hLen,hA,hB⟩:=actual_angular_cycle_periodic_major hd hp S hClose hClosed hInf hUnit hRoot hImage hNo
  exact ⟨a,b,hS0 ▸ hGap,hLen,hA,hB⟩

end GeneralMultibrot.ActualPrimitiveTrackedPeriodicMajor
