/- Injectivity of the true normalized model on repelling-infinite
physical primitive raw copies. The complete real ray network is
constructed from the same actual characteristic pair and its other
true central lift, not from previously assumed indistinguishability. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMarkedContactSew
public import GeneralMultibrot.ActualPrimitiveMarkedRepellingContactTransport
public import GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew
public import GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
public import GeneralMultibrot.ActualAKLSWholeLittleCycleComparison
public import GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveSameModelCycleGerms GeneralMultibrot.ActualPrimitiveRawCharacteristicContactSew
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSCyclePhaseIterateGerm
open GeneralMultibrot.ActualAKLSPrimitiveAllPhaseContactSew GeneralMultibrot.ActualAKLSPhaseContactTransport
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
open GeneralMultibrot.ActualPrimitiveRawMarkedContactSew GeneralMultibrot.ActualPrimitiveMarkedRepellingContactTransport
open GeneralMultibrot.ActualLandingPhasePeriod (image_ray_lands)
namespace GeneralMultibrot.ActualPrimitiveRawMarkedModelInjective
set_option maxHeartbeats 6600000

theorem actual_raw_equal_normalized_model_marked_injective {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c b y v:ℂ}(hc:c∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (hcB:c∈frontier (multibrotSet d))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAY:A∈landingAngles d hd c y)(hBY:B∈landingAngles d hd c y)
    (hAV:A∈landingAngles d hd b v)(hBV:B∈landingAngles d hd b v)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hY:ExactPeriodicPoint d c y p)(hV:ExactPeriodicPoint d b v p)
    (hRep':1<‖cycleMultiplier d b v p‖)
    (hSame:∀j:ℕ,landingAngles d hd c (orbitPoint d c y j)=landingAngles d hd b (orbitPoint d b v j))
    (R:MarkedReturnData d p c)(S:MarkedReturnData d p b)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    (hFill':littleFill S.L={z:ℂ|∀j:ℕ,((criticalIter d b)^[p*j+1]) z∈closure (narrowPuzzle hd b p A B)})
    (hy:y∈criticalIter d c ''littleFill R.L)(hv:v∈criticalIter d b ''littleFill S.L)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L))
    (hDis':∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d b)^[i] ''littleFill S.L)
      ((criticalIter d b)^[j] ''littleFill S.L))
    (M:GlobalMarkedModel (y:=y) hd R A)(N:GlobalMarkedModel (y:=v) hd S A)
    (hMod:M.a=N.a):c=b:=by
  classical
  let f:=criticalIter d c
  let g:=criticalIter d b
  let x:=f^[p-1] y
  let x':=g^[p-1] v
  let A₀:ℝ:=(d:ℝ)^(p-1)*A
  have hRep:=hc.2.1 y p hY.periodic
  obtain ⟨H₀,β₀,hQC,hH0,hXY,hImg,⟨U,hU,hKU,hConj⟩,⟨D⟩⟩:=
    actual_equal_marked_model_phase_germs hd hp R S hy hv hRep hRep' hDis hDis' M N hMod
  let Ta:=trackedOfDisjoint hd R hDis hp
  let Tb:=trackedOfDisjoint hd S hDis' hp
  have hxK:x∈littleFill R.L:=(actual_central_representative_nonzero hd hp R hy hRep).1
  have hxK':x'∈littleFill S.L:=(actual_central_representative_nonzero hd hp S hv hRep').1
  have hxP:ExactPeriodicPoint d c x p:=by
    refine ⟨hp,?_⟩
    change minimalPeriod (criticalIter d c) ((criticalIter d c)^[p-1] y)=p
    rw[minimalPeriod_apply_iterate (mk_mem_periodicPts hp hY.periodic.2),hY.2]
  have hxP':ExactPeriodicPoint d b x' p:=by
    refine ⟨hp,?_⟩
    change minimalPeriod (criticalIter d b) ((criticalIter d b)^[p-1] v)=p
    rw[minimalPeriod_apply_iterate (mk_mem_periodicPts hp hV.periodic.2),hV.2]
  have hxμ:1<‖cycleMultiplier d c x p‖:=by
    change 1<‖cycleMultiplier d c (orbitPoint d c y (p-1)) p‖;rw[cycleMultiplier_periodic_shift hY.periodic];exact hRep
  have hxμ':1<‖cycleMultiplier d b x' p‖:=by
    change 1<‖cycleMultiplier d b (orbitPoint d b v (p-1)) p‖;rw[cycleMultiplier_periodic_shift hV.periodic];exact hRep'
  have hA₀Eq:phaseAngle A₀=(phaseAngle A)^(d^(p-1)):=by dsimp[A₀];rw[←Nat.cast_pow,phaseAngle_pow]
  have hA₀:A₀∈landingAngles d hd c x:=by
    change Tendsto (rayPt _ _ (phaseAngle A₀)) _ _
    rw[hA₀Eq];exact image_ray_lands hd (globalChart d hd) hc.1 (norm_phaseAngle A) (p-1) hAY
  have hA₀':A₀∈landingAngles d hd b x':=by
    change Tendsto (rayPt _ _ (phaseAngle A₀)) _ _
    rw[hA₀Eq];exact image_ray_lands hd (globalChart d hd) hb (norm_phaseAngle A) (p-1) hAV
  have hA₀P:(phaseAngle A₀)^(d^p)=phaseAngle A₀:=by rw[hA₀Eq,←pow_mul,Nat.mul_comm (d^(p-1)) (d^p),pow_mul,hAP]
  have hGerm:∀ᶠ z in 𝓝 x,g^[p] (H₀ z)=H₀ (f^[p] z):=
    Filter.eventually_of_mem (hU.mem_nhds (hKU hxK)) hConj
  obtain ⟨J₀,bJ₀,hJ₀,hJXY,hRay,hCanon,hLocal⟩:=
    actual_raw_marked_characteristic_one_phase_sew hd hp hc.1 hb hAB hB1 hAY hBY hAV hBV hAP hBP hY hV hRep hRep' hSame R S hFill hFill' hy hv
      M N hQC hXY hImg hGerm
  have hH:=actual_contact_real_time_to_height hd hp hRay hCanon
  let K(i:Fin p):Set ℂ:=f^[i.val] ''littleFill R.L
  let X(i:Fin p):ℂ:=f^[i.val] x
  let Y(i:Fin p):ℂ:=g^[i.val] x'
  let θ(i:Fin p):ℝ:=(d:ℝ)^i.val*A₀
  have hθ(i:Fin p):phaseAngle (θ i)=(phaseAngle A₀)^(d^i.val):=by dsimp[θ];rw[←Nat.cast_pow,phaseAngle_pow]
  have hComp(i:Fin p):∀ᶠ z in 𝓝 x,D.J i (f^[i.val] z)=g^[i.val] (H₀ z):=
    actual_cycle_phase_iterate_germ D hxK i
  have hEach(i:Fin p):∃J:ℂ→ℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J (X i)=Y i∧
      (∃s>0,∀t∈Ioo 0 s,
        J (actualRay d hd c (phaseAngle (θ i)) t)=actualRay d hd b (phaseAngle (θ i)) t∧
        J=ᶠ[𝓝 (actualRay d hd c (phaseAngle (θ i)) t)] canon d hd c b)∧
      ∃δ>0,∀z∈(K i\{X i})∩ball (X i) δ,J=ᶠ[𝓝 z]D.J i:=by
    obtain ⟨J,β,hJ,hJxy,hR,hP⟩:=actual_marked_phase_contact_transport hd hp i.isLt.le hc.1 hb R.L hxK
      hxμ hxμ' (norm_phaseAngle A₀) hA₀ hJ₀ hJXY hH hLocal (hComp i)
    obtain ⟨s,hs,hs'⟩:=hR
    refine ⟨J,β,hJ,hJxy,⟨s,hs,?_⟩,hP⟩
    intro t ht
    rw[hθ]
    exact hs' t ht.1 ht.2
  choose J β hJ hJxy hRayPhase hPatch using hEach
  obtain ⟨Q,hQcont,hQbij,hQzero,hQstep,hQorbit⟩:=
    actual_disjoint_little_cycle_comparison hd hp Ta Tb hQC hH0 hImg (fun z hz=>hConj z (hKU hz)) hDis hDis'
  have hLK(i:Fin p):K i⊆littleCycle R.L:=fun z hz=>by
    obtain ⟨w,hw,he⟩:=hz
    exact mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,he⟩
  have hUnion: (⋃i:Fin p,K i)⊆littleCycle R.L:=iUnion_subset hLK
  have hQIter(z:ℂ)(hz:z∈littleFill R.L)(i:ℕ):Q (f^[i] z)=g^[i] (H₀ z):=by
    have hzL:z∈littleCycle R.L:=mem_littleCycle.2 ⟨0,hp,z,hz,by simp⟩
    induction i with
    | zero=>simpa using hQzero hz
    | succ i ih=>rw[iterate_succ_apply',iterate_succ_apply',hQstep _ (littleCycle_forward hp R.L hzL i),ih]
  have hHQ(i:Fin p):EqOn (D.J i) Q (K i):=by
    rintro z ⟨w,hw,rfl⟩
    exact (D.hTransfer i w hw).trans (hQIter w hw i.val).symm
  have hXInj:Injective X:=by
    intro i j he
    apply Fin.ext
    have h:=Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    rw[hxP.2] at h
    exact h i.isLt j.isLt he
  have hKM(i:Fin p):IsCompact (K i):=(littleFill_isCompact R.L).image (return_continuous d c i)
  have hKC(i:Fin p):IsConnected (K i):=
    (actual_littleFill_connected hd hp R.L R.component R.bounded R.full R.skip R.zero).image _ (return_continuous d c i).continuousOn
  have hKfill(i:Fin p):K i⊆filledJuliaSet d c:=(hLK i).trans (littleCycle_subset_filled hp R.L)
  have hMeet(i j:Fin p)(hij:i≠j):K i∩K j⊆{X i}:=by
    intro z hz
    exact False.elim (disjoint_left.1 (hDis _ i.isLt _ j.isLt (fun he=>hij (Fin.ext he))) hz.1 hz.2)
  have hQfill:MapsTo Q (⋃i:Fin p,K i) (filledJuliaSet d b):=
    fun z hz=>littleCycle_subset_filled hp S.L (hQbij.mapsTo (hUnion hz))
  have hQx(i:Fin p):Q (X i)=Y i:=by change Q (f^[i.val] x)=g^[i.val] x';rw[hQIter x hxK,hXY]
  have hLandA(i:Fin p):θ i∈landingAngles d hd c (X i):=by
    change Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c (phaseAngle (θ i))) _ _
    rw[hθ]
    exact image_ray_lands hd (globalChart d hd) hc.1 (norm_phaseAngle A₀) i.val hA₀
  have hLandB(i:Fin p):θ i∈landingAngles d hd b (Y i):=by
    change Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) b (phaseAngle (θ i))) _ _
    rw[hθ]
    exact image_ray_lands hd (globalChart d hd) hb (norm_phaseAngle A₀) i.val hA₀'
  let P:PhaseNetwork (ι:=Fin p) (γ:=Fin p) d hd c b:=
    {K:=K,hK:=hKM,hConn:=hKC,hFilled:=hKfill,group:=id,x:=X,y:=Y,
     hxInj:=hXInj,hx:=fun i=>mem_image_of_mem _ hxK,hMeet:=hMeet,
     Q:=Q,hQinj:=hQbij.injOn.mono hUnion,hQfill:=hQfill,hQx:=hQx,
     H:=D.J,βH:=D.β,hH:=D.hJ,hHQ:=hHQ,C:=J,βC:=β,hC:=hJ,hCx:=hJxy,hPatch:=hPatch,
     θ:=θ,hLand:=hLandA,hLand':=hLandB,hRay:=hRayPhase}
  have hAvoid(i:Fin p)(j:ℕ):criticalOrbit d c j≠X i:=
    critical_orbit_cannot_meet_preperiodic hc (m:=0) (n:=p) hp (by exact (hxP.periodic.iterate i.val).2) j
  have hAnchor0(i:Fin p):P.x (P.group i)≠0:=by
    have h:=hAvoid i 0
    simpa only[criticalOrbit_zero,P,id_eq] using h.symm
  have hOrbit(j:ℕ):criticalOrbit d c j∈⋃i:Fin p,P.K i:=
    mem_iUnion.2 ⟨⟨j%p,Nat.mod_lt _ hp⟩,littleCycle_residue hp R.L R.zero j⟩
  have hQ0:P.Q 0=0:=by simpa only[criticalOrbit_zero,P] using hQorbit 0
  have hQa:P.Q c=b:=by simpa only[criticalOrbit_one_of_pos (by omega:0<d),P] using hQorbit 1
  have hConj'(z:ℂ)(hz:z∈⋃i:Fin p,P.K i):g (P.Q z)=P.Q (f z):=
    (hQstep z (hUnion hz)).symm
  have hPhase(i:Fin p):(phaseAngle (θ i))^d=phaseAngle (θ (nextPhase hp i)):=by
    rw[hθ,hθ,←pow_mul,←pow_succ]
    change (phaseAngle A₀)^(d^(i.val+1))=(phaseAngle A₀)^(d^((i.val+1)%p))
    by_cases hi:i.val+1=p
    · rw[hi,Nat.mod_self,pow_zero,pow_one,hA₀P]
    · rw[Nat.mod_eq_of_lt (by omega:i.val+1<p)]
  exact actual_original_plane_rigidity_of_phase_network hc hb hcB P hAnchor0 hOrbit hAvoid hQ0 hQa hConj'
    (nextPhase hp) D.hStepMem D.hStep hPhase

end GeneralMultibrot.ActualPrimitiveRawMarkedModelInjective
