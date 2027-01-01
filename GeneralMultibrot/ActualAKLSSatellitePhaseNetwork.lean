/- True satellite terminal network, with all actual immediate parent
contact groups and all full physical child phases. -/
module
public import GeneralMultibrot.ActualAKLSSatelliteContactGroup
public import GeneralMultibrot.ActualAKLSPhaseNetworkData
public import GeneralMultibrot.ActualAKLSOuterGeometryBundle
public import GeneralMultibrot.ActualAKLSPhysicalModelQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSSatelliteContacts
open GeneralMultibrot.ActualAKLSSatelliteContactGroup GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
set_option maxHeartbeats 6500000

def residueGroup {p q:ℕ}(hp:0<p)(i:Fin (p*q)):Fin p:=⟨i.val%p,Nat.mod_lt _ hp⟩
def residueChild {p q:ℕ}(hp:0<p)(i:Fin (p*q)):Fin q:=
  ⟨i.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using i.isLt)⟩

theorem groupIndex_residue {p q:ℕ}(hp:0<p)(i:Fin (p*q)):
    groupIndex (residueGroup hp i) (residueChild hp i)=i:=by
  apply Fin.ext
  exact Nat.mod_add_div i.val p

theorem actual_periodic_residue {d p q:ℕ}{c x:ℂ}(hx:ExactPeriodicPoint d c x p)
    (i:Fin (p*q)):
    (criticalIter d c)^[i.val] x=(criticalIter d c)^[(residueGroup hx.1 i).val] x:=by
  conv_lhs => rw [←Nat.mod_add_div i.val p,iterate_add_apply,iterate_mul,Function.iterate_fixed hx.periodic.2]
  rfl

structure SatellitePhysicalNetworkData {d p q:ℕ}{hd:2≤d}{a b:ℂ}
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    (x y:ℂ)(A:ℝ){H:ℂ→ℂ}{hn:0<p*q}(D:CyclePhaseGerms hd hn Ta Tb H) where
  P:PhaseNetwork (ι:=Fin (p*q)) (γ:=Fin p) d hd a b
  hK:∀i,P.K i=(criticalIter d a)^[i.val] '' littleFill Ta.L
  hGroup:∀i,(P.group i).val=i.val%p
  hX:∀r,P.x r=(criticalIter d a)^[r.val] x
  hY:∀r,P.y r=(criticalIter d b)^[r.val] y
  hθ:∀i,phaseAngle (P.θ i)=(phaseAngle A)^(d^i.val)
  hH:P.H=D.J
  hQcont:ContinuousOn P.Q (littleCycle Ta.L)
  hQbij:BijOn P.Q (littleCycle Ta.L) (littleCycle Tb.L)
  hQzero:EqOn P.Q H (littleFill Ta.L)
  hQstep:∀z∈littleCycle Ta.L,P.Q (criticalIter d a z)=criticalIter d b (P.Q z)
  hQorbit:∀j:ℕ,P.Q (criticalOrbit d a j)=criticalOrbit d b j

theorem actual_satellite_phase_network {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y z w:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    (hNestA:littleFill Ta.L⊆littleFill Pa.L)(hNestB:littleFill Tb.L⊆littleFill Pb.L)
    (hxK:x∈littleFill Ta.L)(hyK:y∈littleFill Tb.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {H:ℂ→ℂ}{βH:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H βH)(hH0:H 0=0)(hXY:H x=y)
    (hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀v∈littleFill Ta.L,(criticalIter d b)^[p*q] (H v)=H ((criticalIter d a)^[p*q] v))
    (hz:ExactPeriodicPoint d a z (p*q))(hw:ExactPeriodicPoint d b w (p*q))
    (hzK:z∈littleFill Ta.L)(hwK:w∈littleFill Tb.L)(hZW:H z=w)
    {T:ℝ}(hZ:T∈landingAngles d hd a z)(hW:T∈landingAngles d hd b w)
    (D:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Ta Tb H):
    Nonempty (SatellitePhysicalNetworkData Ta Tb x y A D):=by
  classical
  let n:=p*q
  have hn:0<n:=Nat.mul_pos hx.1 (by omega)
  let La:=Ta.L
  let Lb:=Tb.L
  let f:=criticalIter d a
  let g:=criticalIter d b
  let K(i:Fin n):Set ℂ:=f^[i.val] '' littleFill La
  let X(r:Fin p):ℂ:=f^[r.val] x
  let Y(r:Fin p):ℂ:=g^[r.val] y
  let grp(i:Fin n):Fin p:=residueGroup hx.1 i
  let θ(i:Fin n):ℝ:=(d:ℝ)^i.val*A
  choose C β hC hCX hRayAll hPatchAll using fun r:Fin p=>
    actual_satellite_contact_group hd hq ha hb hCut hx hy Ta Tb D hxK hyK hXY hA hB hAP hAM
      hz hw hzK hwK hZW hZ hW r
  obtain ⟨Q,hQcont,hQbij,hQ0,hQstep,hQorbit⟩:=
    actual_satellite_little_cycle_comparison hd hq ha hb hx hy Pa Pb Ta Tb hNestA hNestB hxK hyK
      hA hB hAP hAM hQC hH0 hXY hImg hConj
  have hContact:=actual_satellite_all_contacts hd hq ha hx Pa Ta hNestA hxK hA hAP hAM
  have hLK(i:Fin n):K i⊆littleCycle La:=fun z hz=>by
    obtain ⟨w,hw,he⟩:=hz
    exact mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,he⟩
  have hUnion: (⋃i:Fin n,K i)⊆littleCycle La:=iUnion_subset hLK
  have hQIter(v:ℂ)(hv:v∈littleFill La)(i:ℕ):Q (f^[i] v)=g^[i] (H v):=by
    have hvL:v∈littleCycle La:=mem_littleCycle.2 ⟨0,hn,v,hv,by simp⟩
    induction i with
    | zero=>simpa using hQ0 hv
    | succ i ih=>
      rw [iterate_succ_apply',iterate_succ_apply',hQstep _ (littleCycle_forward hn La hvL i),ih]
  have hHq(i:Fin n):EqOn (D.J i) Q (K i):=by
    rintro z ⟨v,hv,rfl⟩
    exact (D.hTransfer i v hv).trans (hQIter v hv i.val).symm
  have hXInj:Injective X:=by
    intro i j he
    apply Fin.ext
    have I:=Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    rw [hx.2] at I
    exact I i.isLt j.isLt he
  have hXR(i:Fin n):f^[i.val] x=X (grp i):=actual_periodic_residue hx i
  have hYR(i:Fin n):g^[i.val] y=Y (grp i):=actual_periodic_residue hy i
  have hKM(i:Fin n):IsCompact (K i):=(littleFill_isCompact La).image (return_continuous d a i)
  have hKC(i:Fin n):IsConnected (K i):=
    (actual_littleFill_connected hd hn La Ta.hU Ta.hVb Ta.hVf Ta.hSkip Ta.h0).image _ (return_continuous d a i).continuousOn
  have hKfill(i:Fin n):K i⊆filledJuliaSet d a:=(hLK i).trans (littleCycle_subset_filled hn La)
  have hMeet(i j:Fin n)(hij:i≠j):K i∩K j⊆{X (grp i)}:=by
    intro v hv
    rcases lt_or_gt_of_ne (fun e:i.val=j.val=>hij (Fin.ext e)) with h|h
    · exact mem_singleton_iff.2 ((hContact i j h j.isLt v hv).2.trans (hXR i))
    · obtain ⟨hdvd,he⟩:=hContact j i h i.isLt v ⟨hv.2,hv.1⟩
      obtain ⟨l,hl⟩:=hdvd
      have hEq:i.val=j.val+p*l:=by omega
      have hPer:f^[i.val] x=f^[j.val] x:=by rw [hEq,iterate_add_apply,iterate_mul,Function.iterate_fixed hx.periodic.2]
      exact mem_singleton_iff.2 (he.trans (hPer.symm.trans (hXR i)))
  have hQfill:MapsTo Q (⋃i:Fin n,K i) (filledJuliaSet d b):=
    fun v hv=>littleCycle_subset_filled hn Lb (hQbij.mapsTo (hUnion hv))
  have hQx(i:Fin n):Q (X (grp i))=Y (grp i):=by
    rw [←hXR i,←hYR i,hQIter x hxK i.val,hXY]
  have hθ(i:Fin n):phaseAngle (θ i)=(phaseAngle A)^(d^i.val):=by
    dsimp [θ];rw [←Nat.cast_pow,phaseAngle_pow]
  have hLandA(i:Fin n):θ i∈landingAngles d hd a (X (grp i)):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (θ i))) _ _
    rw [hθ,←hXR]
    exact image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) i.val hA
  have hLandB(i:Fin n):θ i∈landingAngles d hd b (Y (grp i)):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (θ i))) _ _
    rw [hθ,←hYR]
    exact image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) i.val hB
  have hRay(i:Fin n):∃s>0,∀t∈Ioo 0 s,
      C (grp i) (actualRay d hd a (phaseAngle (θ i)) t)=actualRay d hd b (phaseAngle (θ i)) t∧
      C (grp i)=ᶠ[𝓝 (actualRay d hd a (phaseAngle (θ i)) t)]canon d hd a b:=
    hRayAll (grp i) _ (hLandA i)
  have hPatch(i:Fin n):∃δ>0,∀v∈(K i\{X (grp i)})∩ball (X (grp i)) δ,
      C (grp i)=ᶠ[𝓝 v]D.J i:=by
    have he:groupIndex (grp i) (residueChild hx.1 i)=i:=groupIndex_residue hx.1 i
    have hp:=hPatchAll (grp i) (residueChild hx.1 i)
    rw [he] at hp
    exact hp
  let P:PhaseNetwork (ι:=Fin n) (γ:=Fin p) d hd a b:=
    {K:=K,hK:=hKM,hConn:=hKC,hFilled:=hKfill,group:=grp,x:=X,y:=Y,
     hxInj:=hXInj,hx:=fun i=>hXR i ▸ mem_image_of_mem _ hxK,hMeet:=hMeet,
     Q:=Q,hQinj:=hQbij.injOn.mono hUnion,hQfill:=hQfill,hQx:=hQx,
     H:=D.J,βH:=D.β,hH:=D.hJ,hHQ:=hHq,C:=C,βC:=β,hC:=hC,hCx:=hCX,
     hPatch:=hPatch,θ:=θ,hLand:=hLandA,hLand':=hLandB,hRay:=hRay}
  exact ⟨⟨P,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,hθ,rfl,hQcont,hQbij,hQ0,hQstep,hQorbit⟩⟩

end GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
