/- Pack the real primitive last-stage phase family in the actual
finite marked physical ray network. The whole-cycle map is the genuine
disjoint little-cycle comparison, and each physical contact is the
forward image of the common exact-period noncut beta anchor. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew
public import GeneralMultibrot.ActualAKLSPrimitiveAbsoluteDisjoint
public import GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
public import GeneralMultibrot.ActualAKLSPhaseNetworkData
public import GeneralMultibrot.ActualAKLSOuterGeometryBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair GeneralMultibrot.ActualAKLSPrimitiveAbsoluteDisjoint
open GeneralMultibrot.ActualAKLSPhaseContactTransport GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
namespace GeneralMultibrot.ActualAKLSPrimitivePhaseNetwork
set_option maxHeartbeats 6500000

structure PrimitivePhysicalNetworkData {d n:ℕ}{hd:2≤d}{a b:ℂ}
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(B:CommonPrimitiveBeta C)
    {H₀:ℂ→ℂ}(D:CyclePhaseGerms hd S.base.hn S.base.left S.base.right H₀) where
  P:PhaseNetwork (ι:=Fin n) (γ:=Fin n) d hd a b
  hK:∀i,P.K i=(criticalIter d a)^[i.val] '' littleFill S.base.left.L
  hGroup:P.group=id
  hX:∀i,P.x i=(criticalIter d a)^[i.val] B.x
  hY:∀i,P.y i=(criticalIter d b)^[i.val] B.y
  hθ:∀i,phaseAngle (P.θ i)=(phaseAngle B.A)^(d^i.val)
  hH:P.H=D.J
  hQcont:ContinuousOn P.Q (littleCycle S.base.left.L)
  hQbij:BijOn P.Q (littleCycle S.base.left.L) (littleCycle S.base.right.L)
  hQzero:EqOn P.Q H₀ (littleFill S.base.left.L)
  hQstep:∀z∈littleCycle S.base.left.L,P.Q (criticalIter d a z)=criticalIter d b (P.Q z)
  hQorbit:∀j:ℕ,P.Q (criticalOrbit d a j)=criticalOrbit d b j

/-- Generic exact primitive/disjoint assembly, with all actual return
and phase comparison data supplied by the verified chart and
the true phase-germ family. -/
theorem actual_disjoint_primitive_phase_network {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(B:CommonPrimitiveBeta C)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H₀ β₀)(hH0:H₀ 0=0)(hXY:H₀ B.x=B.y)
    (hImg:H₀ '' littleFill S.base.left.L=littleFill S.base.right.L)
    {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill S.base.left.L⊆U)
    (hConj:∀z∈U,(criticalIter d b)^[n] (H₀ z)=H₀ ((criticalIter d a)^[n] z))
    (D:CyclePhaseGerms hd S.base.hn S.base.left S.base.right H₀)
    (hDisA:∀i<n,∀j<n,i≠j→Disjoint ((criticalIter d a)^[i] '' littleFill S.base.left.L)
      ((criticalIter d a)^[j] '' littleFill S.base.left.L))
    (hDisB:∀i<n,∀j<n,i≠j→Disjoint ((criticalIter d b)^[i] '' littleFill S.base.right.L)
      ((criticalIter d b)^[j] '' littleFill S.base.right.L)):
    Nonempty (PrimitivePhysicalNetworkData C B D):=by
  classical
  have hn:=S.base.hn
  let La:=S.base.left.L
  let Lb:=S.base.right.L
  let f:=criticalIter d a
  let g:=criticalIter d b
  let K(i:Fin n):Set ℂ:=f^[i.val] '' littleFill La
  let x(i:Fin n):ℂ:=f^[i.val] B.x
  let y(i:Fin n):ℂ:=g^[i.val] B.y
  let θ(i:Fin n):ℝ:=(d:ℝ)^i.val*B.A
  have hComp(i:Fin n):∀ᶠ z in 𝓝 B.x,D.J i (f^[i.val] z)=g^[i.val] (H₀ z):=
    actual_cycle_phase_iterate_germ D B.hx i
  have hGerm:∀ᶠ z in 𝓝 B.x,g^[n] (H₀ z)=H₀ (f^[n] z):=
    Filter.eventually_of_mem (hU.mem_nhds (hKU B.hx)) hConj
  obtain ⟨J,β,hJ⟩:=actual_primitive_all_phase_contact_sew hd ha hb C B hQC hXY hImg hGerm D.J hComp
  obtain ⟨Q,hQcont,hQbij,hQ0,hQstep,hQorbit⟩:=
    actual_disjoint_little_cycle_comparison hd hn S.base.left S.base.right hQC hH0 hImg
      (fun z hz=>hConj z (hKU hz)) hDisA hDisB
  have hLK(i:Fin n):K i⊆littleCycle La:=fun z hz=>by
    obtain ⟨w,hw,he⟩:=hz
    exact mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,he⟩
  have hUnion: (⋃i:Fin n,K i)⊆littleCycle La:=iUnion_subset hLK
  have hQIter(z:ℂ)(hz:z∈littleFill La)(i:ℕ):Q (f^[i] z)=g^[i] (H₀ z):=by
    have hzL:z∈littleCycle La:=mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩
    induction i with
    | zero=>simpa using hQ0 hz
    | succ i ih=>
      rw [iterate_succ_apply',iterate_succ_apply',hQstep _ (littleCycle_forward hn La hzL i),ih]
  have hHq(i:Fin n):EqOn (D.J i) Q (K i):=by
    rintro z ⟨w,hw,rfl⟩
    exact (D.hTransfer i w hw).trans (hQIter w hw i.val).symm
  have hXInj:Injective x:=by
    intro i j he
    apply Fin.ext
    have H:=Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=B.x)
    rw [B.hxP.2] at H
    exact H i.isLt j.isLt he
  have hKM(i:Fin n):IsCompact (K i):=(littleFill_isCompact La).image (return_continuous d a i)
  have hKC(i:Fin n):IsConnected (K i):=
    (actual_littleFill_connected hd hn La S.base.left.hU S.base.left.hVb S.base.left.hVf
      S.base.left.hSkip S.base.left.h0).image _ (return_continuous d a i).continuousOn
  have hKfill(i:Fin n):K i⊆filledJuliaSet d a:=(hLK i).trans (littleCycle_subset_filled hn La)
  have hMeet(i j:Fin n)(hij:i≠j):K i∩K j⊆{x i}:=by
    intro z hz
    exact False.elim (disjoint_left.1 (hDisA _ i.isLt _ j.isLt (fun he=>hij (Fin.ext he))) hz.1 hz.2)
  have hQfill:MapsTo Q (⋃i:Fin n,K i) (filledJuliaSet d b):=
    fun z hz=>littleCycle_subset_filled hn Lb (hQbij.mapsTo (hUnion hz))
  have hQx(i:Fin n):Q (x i)=y i:=by
    change Q (f^[i.val] B.x)=g^[i.val] B.y
    rw [hQIter B.x B.hx i.val,hXY]
  have hθ(i:Fin n):phaseAngle (θ i)=(phaseAngle B.A)^(d^i.val):=by
    dsimp [θ];rw [←Nat.cast_pow,phaseAngle_pow]
  have hLandA(i:Fin n):θ i∈landingAngles d hd a (x i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (θ i))) _ _
    rw [hθ]
    exact image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle B.A) i.val B.hA
  have hLandB(i:Fin n):θ i∈landingAngles d hd b (y i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (θ i))) _ _
    rw [hθ]
    exact image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle B.A) i.val B.hB
  have hRay(i:Fin n):∃s>0,∀t∈Ioo 0 s,
      J i (actualRay d hd a (phaseAngle (θ i)) t)=actualRay d hd b (phaseAngle (θ i)) t∧
      J i=ᶠ[𝓝 (actualRay d hd a (phaseAngle (θ i)) t)]canon d hd a b:=by
    obtain ⟨T,hT⟩:=(hJ i).2.2.1
    have hR:∃T:ℝ,∀t≤T,J i (realRayTime d hd a (phaseAngle (θ i)) n t)=realRayTime d hd b (phaseAngle (θ i)) n t:=
      ⟨T,fun t ht=>by rw [hθ];exact (hT t ht).1⟩
    have hC:∃T:ℝ,∀t≤T,J i=ᶠ[𝓝 (realRayTime d hd a (phaseAngle (θ i)) n t)]
        (fun z=>globalChi d hd b (globalPhi d hd a z)):=
      ⟨T,fun t ht=>by rw [hθ];exact (hT t ht).2⟩
    obtain ⟨s,hs,hLow⟩:=actual_contact_real_time_to_height hd hn hR hC
    exact ⟨s,hs,fun t ht=>hLow t ht.1 ht.2⟩
  let P:PhaseNetwork (ι:=Fin n) (γ:=Fin n) d hd a b:=
    {K:=K,hK:=hKM,hConn:=hKC,hFilled:=hKfill,group:=id,x:=x,y:=y,
     hxInj:=hXInj,hx:=fun i=>mem_image_of_mem _ B.hx,hMeet:=hMeet,
     Q:=Q,hQinj:=hQbij.injOn.mono hUnion,hQfill:=hQfill,hQx:=hQx,
     H:=D.J,βH:=D.β,hH:=D.hJ,hHQ:=hHq,
     C:=J,βC:=β,hC:=fun i=>(hJ i).1,hCx:=fun i=>(hJ i).2.1,
     hPatch:=fun i=>(hJ i).2.2.2,θ:=θ,hLand:=hLandA,hLand':=hLandB,hRay:=hRay}
  exact ⟨⟨P,fun _=>rfl,rfl,fun _=>rfl,fun _=>rfl,hθ,rfl,hQcont,hQbij,hQ0,hQstep,hQorbit⟩⟩

/-- Genuine final primitive relative step supplies the absolute
disjointness on both sides; nothing about earlier satellites is
assumed beyond the tracked old return itself. -/
theorem actual_primitive_phase_network {d p s:ℕ}(hd:2≤d)(hs:2≤s)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(N:SharedRelativeCharts T.new)(B:CommonPrimitiveBeta N)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H₀ β₀)(hH0:H₀ 0=0)(hXY:H₀ B.x=B.y)
    (hImg:H₀ '' littleFill T.new.base.left.L=littleFill T.new.base.right.L)
    {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill T.new.base.left.L⊆U)
    (hConj:∀z∈U,(criticalIter d b)^[p*s] (H₀ z)=H₀ ((criticalIter d a)^[p*s] z))
    (D:CyclePhaseGerms hd T.new.base.hn T.new.base.left T.new.base.right H₀):
    Nonempty (PrimitivePhysicalNetworkData N B D):=
  actual_disjoint_primitive_phase_network hd ha hb N B hQC hH0 hXY hImg hU hKU hConj D
    (actual_primitive_absolute_little_phases_disjoint hd hs ha.1 S.base.hn C.Ca T.Na T.new.base.left.L T.nestA T.imageA T.primitiveA)
    (actual_primitive_absolute_little_phases_disjoint hd hs hb.1 S.base.hn C.Cb T.Nb T.new.base.right.L T.nestB T.imageB T.primitiveB)

end GeneralMultibrot.ActualAKLSPrimitivePhaseNetwork
