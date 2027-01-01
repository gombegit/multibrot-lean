/- Source only. Actual original raw rank fiber on an absolute
value residue is exactly the forward image of the FIXED model
rank fiber, via the same fixed prefix chart. The converse is
proved by genuine phase injectivity and chart injectivity, not
by counting d points. -/
module
public import GeneralMultibrot.ActualB13OriginalRelativeRawFullMatch
public import GeneralMultibrot.ActualB13ModelRawAnchorOrbit
public import GeneralMultibrot.ActualB13RawRankCensus
public import GeneralMultibrot.ActualPhaseARelativeAttachment
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualPhaseARelativeAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_forward_model_census_fiber {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:i<n)
    {c x:ℂ}(L:LittleReturn d c n)(G:ReturnGeom L)
    {A B H:ℝ}{W:Set ℂ}(R:RawRankCensus hd c n x A B H (criticalIter d c ''littleFill L) W):
    range (fun j:Fin d=>(criticalIter d c)^[i] (R.v j))=
      {z|z∈(criticalIter d c)^[i+1] ''littleFill L∧
        (criticalIter d c)^[n] z=(criticalIter d c)^[i] x}:=by
  let f:=criticalIter d c
  have hx:x∈f ''littleFill L:=by
    have h: R.v ⟨0,by omega⟩∈{z|z∈f ''littleFill L∧f^[n] z=x}:=
      R.vFiber.subset (mem_range_self (f:=R.v) ⟨0,by omega⟩)
    rw[R.v0] at h
    exact h.1
  have hInj:=actual_value_phase_shift_inj hd hn hi L G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero
  have hInv:MapsTo (f^[n]) (f ''littleFill L) (f ''littleFill L):=by
    rintro z ⟨w,hw,rfl⟩
    exact ⟨f^[n] w,littleFill_return_invariant L hw,by rw[←iterate_succ_apply' f,iterate_succ_apply]⟩
  have hP:f^[i] ''(f ''littleFill L)=f^[i+1] ''littleFill L:=by
    rw[image_image,iterate_succ];rfl
  ext z;constructor
  · rintro ⟨j,rfl⟩
    have h:R.v j∈{z|z∈f ''littleFill L∧f^[n] z=x}:=R.vFiber ▸ mem_range_self j
    refine ⟨hP ▸ mem_image_of_mem (f^[i]) h.1,?_⟩
    change f^[n] (f^[i] (R.v j))=f^[i] x
    rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,h.2]
  · rintro ⟨hz,hRet⟩
    have hz':z∈f^[i] ''(f ''littleFill L):=hP.symm ▸ hz
    obtain ⟨v,hv,rfl⟩:=hz'
    have hE:f^[n] v=x:=hInj (hInv hv) hx (by
      change f^[i] (f^[n] v)=f^[i] x
      rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply]
      exact hRet)
    have hvR:v∈range R.v:=R.vFiber.symm ▸ ⟨hv,hE⟩
    obtain ⟨j,rfl⟩:=hvR
    exact mem_range_self j

/-- Exact J-image equality for the physical chosen raw band at its
specified relative value residue. The two given fill/anchor equations
are precisely those returned by the actual fixed model tower and
paired relative old-mark packet. -/
theorem actual_original_model_selected_rank_fiber
    {d N n i:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)(hi:i<n)
    {a y:ℂ}(T:TrackedReturn d hd a N)(Ca:ModelChart T)
    (P:MarkedReturnData d (N*n) a)(hSub:littleFill P.L⊆littleFill T.L)
    (hyK:y∈criticalIter d a ''littleFill P.L)
    (L:LittleReturn d Ca.a n)(G:ReturnGeom L)(hFill:Ca.J ''littleFill P.L=littleFill L)
    {x:ℂ}(hAnchor:Ca.J ((criticalIter d a)^[N*(i+1)-1] y)=(criticalIter d Ca.a)^[i] x)
    {A B H:ℝ}{W:Set ℂ}
    (R:MarkedStrip hd a (N*n-(N*(i+1)-1)) y A B H
      ((criticalIter d a)^[N*(i+1)] ''littleFill P.L) W)
    {A' B' H':ℝ}{W':Set ℂ}
    (C:RawRankCensus hd Ca.a n x A' B' H' (criticalIter d Ca.a ''littleFill L) W'):
    Ca.J '' range R.x=range (fun j:Fin d=>(criticalIter d Ca.a)^[i] (C.v j)):=by
  let f:=criticalIter d a
  let g:=criticalIter d Ca.a
  let t:=N*(i+1)-1
  let U:=f^[N*(i+1)] ''littleFill P.L
  have ht:t+1=N*(i+1):=Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos i))
  have ht':t<N*n:=by apply Nat.lt_of_succ_le;rw[Nat.succ_eq_add_one,ht];exact Nat.mul_le_mul_left N hi
  have hR:range R.x={z|z∈U∧f^[N*n] z=f^[t] y}:=by
    rw[R.filled_fiber]
    have h:=actual_value_phase_relative_fiber_eq hd (Nat.mul_pos hN hn) ht' P.L
      P.component P.connected P.bounded P.full P.skip P.zero hyK
    rw[ht] at h
    simpa only[U,t] using h
  have hJ(k:ℕ){z:ℂ}(hz:z∈littleFill T.L):Ca.J (f^[N*k] z)=g^[k] (Ca.J z):=by
    rw[iterate_mul]
    exact actual_model_chart_iterate_on_littleFill T Ca hz k
  have hU:U⊆littleFill T.L:=by
    rintro z ⟨w,hw,rfl⟩
    rw[iterate_mul]
    exact (show MapsTo (f^[N]) (littleFill T.L) (littleFill T.L) from
      fun z hz=>littleFill_return_invariant T.L hz).iterate _ (hSub hw)
  have hTarget:f^[t] y∈littleFill T.L:=by
    apply hU
    obtain ⟨w,hw,he⟩:=hyK
    refine ⟨w,hw,?_⟩
    rw[←ht,iterate_succ_apply];exact congrArg (f^[t]) he
  have hUV:Ca.J '' U=g^[i+1] ''littleFill L:=by
    ext z;constructor
    · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
      refine ⟨Ca.J v,hFill ▸ mem_image_of_mem Ca.J hv,(hJ (i+1) (hSub hv)).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,rfl⟩:w∈Ca.J ''littleFill P.L:=hFill.symm ▸ hw
      exact ⟨f^[N*(i+1)] v,mem_image_of_mem _ hv,hJ (i+1) (hSub hv)⟩
  have hTV:littleFill T.L⊆T.L.V:=(littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have hInj:InjOn Ca.J (littleFill T.L):=Ca.Ji.mono hTV
  have hInv:MapsTo (f^[N*n]) (littleFill T.L) (littleFill T.L):=by
    rw[iterate_mul]
    exact (show MapsTo (f^[N]) (littleFill T.L) (littleFill T.L) from
      fun z hz=>littleFill_return_invariant T.L hz).iterate n
  rw[hR,actual_forward_model_census_fiber hd hn hi L G C]
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨hUV ▸ mem_image_of_mem Ca.J hw.1,?_⟩
    rw[←hJ n (hU hw.1),hw.2,hAnchor]
  · rintro ⟨hz,hF⟩
    obtain ⟨w,hw,rfl⟩:z∈Ca.J ''U:=hUV.symm ▸ hz
    have hE:f^[N*n] w=f^[t] y:=hInj (hInv (hU hw)) hTarget (by
      rw[hJ n (hU hw),hF,hAnchor])
    exact ⟨w,⟨hw,hE⟩,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
