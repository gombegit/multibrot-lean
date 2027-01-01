/-
The same actual angular orbit at a satellite center and its true
parabolic parameter attachment carries the same exact cyclic
rotation. A characteristic parameter ray is the connecting mark;
no continuity of dynamic rays through a neutral parameter is assumed.
-/
module
public import GeneralMultibrot.ActualSatelliteParabolicRotation
public import GeneralMultibrot.ActualContactMarkedRadialAttachment
public import GeneralMultibrot.ActualSatelliteContactMarkMatching
public import GeneralMultibrot.ActualSatelliteExactTwo

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteParabolicRotation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualContactMarkedRadialAttachment GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.ActualSatelliteContactMarkMatching GeneralMultibrot.ActualSatelliteExactTwo
namespace GeneralMultibrot.UnboundedActualCenterPortraitRotation
set_option maxHeartbeats 2400000

/-- Exact positive cyclic order of the angular orbit at every physical
center vertex, from a common actual center ray and actual characteristic
parameter ray. This purely uses actual periodic phase landing at the
parabolic attachment and exact local petal direction. -/
theorem actual_common_satellite_anchor_rotation {d p k ν:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {c r x b:ℂ} (hc:c∈multibrotSet d) (hx:ExactPeriodicPoint d c x p)
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (hXi:cycleMultiplier d r b p=phaseAngle ((ν:ℝ)/k))
    {ν':ℤ} (hInv:(k:ℤ)∣(ν:ℤ)*ν'-1)
    {a:ℝ} (ha:a∈landingAngles d hd c x)
    (haP:phaseAngle a^(d^(p*k))=phaseAngle a)
    (haR:Tendsto (ParameterRaysCore.rayPt E (phaseAngle a)) (𝓝[>]0) (𝓝 r)):
    ∀ i:ℕ,∃ θ:ℤ→ℝ,StrictMono θ ∧
      (∀j,θ (j+k)=θ j+1)∧
      (∀j,∃ l:ℤ,(d:ℝ)^p*θ j=θ (j+ν)+l) ∧
      (∀j,θ j∈landingAngles d hd c (orbitPoint d c x i)):=by
  have hN:0<p*k:=Nat.mul_pos hb.1 (by omega)
  have hr:r∈multibrotSet d:=ray_landing_mem hd E (norm_phaseAngle a) haR
  have hrC:r∈closure (phaseParameters d (fun q=>globalPhi d hd q.1 q.2) (phaseAngle a)):=by
    apply mem_closure_of_tendsto haR
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE (norm_phaseAngle a) ht
  obtain ⟨v,hv,hvμ,hvA⟩:=periodic_phase_cluster_has_indifferent_landing hd hr
    (norm_phaseAngle a) hN haP hrC
  have hbμ:‖cycleMultiplier d r b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hv hbμ.le hvμ.le
  have hvP:ExactPeriodicPoint d r v p:=hj ▸ exact_periodic_shift hb j
  have hvMul:cycleMultiplier d r v p=cycleMultiplier d r b p:=by rw [←hj,cycleMultiplier_periodic_shift hb.periodic]
  intro i
  let y:=orbitPoint d r v i
  let z:=orbitPoint d c x i
  let a' := (d:ℝ)^i*a
  have hy:ExactPeriodicPoint d r y p:=exact_periodic_shift hvP i
  have hz:ExactPeriodicPoint d c z p:=exact_periodic_shift hx i
  have hyμ:cycleMultiplier d r y p=cycleMultiplier d r b p:=
    (cycleMultiplier_periodic_shift hvP.periodic i).trans hvMul
  have hyL:a'∈landingAngles d hd r y:=phase_lands_iterate hd hr hvA i
  have hzL:a'∈landingAngles d hd c z:=phase_lands_iterate hd hc ha i
  have ha'P:phaseAngle a'^(d^(p*k))=phaseAngle a':=by
    unfold a'
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,←pow_mul,
      Nat.mul_comm (d^i) (d^(p*k)),pow_mul,haP]
  obtain ⟨θ,hθm,hθorb,hθP,hθR,hθL⟩:=actual_parabolic_orbit_rotation hd hk hr hy
    (hyμ.symm ▸ hPrim) (hyμ.trans hXi) hInv hyL ha'P
  have hA:∀j:ℕ,(d:ℝ)^(p*j)*a'∈landingAngles d hd c z:=by
    intro j
    induction j with
    | zero=>simpa using hzL
    | succ j ih=>
      rw [Nat.mul_succ,pow_add,show (d:ℝ)^(p*j)*(d:ℝ)^p*a'=(d:ℝ)^p*((d:ℝ)^(p*j)*a') by ring]
      exact landingAngles_mul hd hc hz.periodic.2 ih
  refine ⟨θ,hθm,hθP,hθR,?_⟩
  intro j
  obtain ⟨l,hl,t,ht⟩:=hθorb j
  rw [ht]
  exact landingAngles_add_int (hA l) t

/-- At the actual center of a named satellite component, the shared
physical contacts and their entire cyclic external-angle fans turn
by the exact parent multiplier numerator. The center characteristic
ray is retained from the radial-attachment proof, rather than an
assumed combinatorial tuning identification. -/
theorem actual_satellite_center_contact_rotation {d p k ν:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k))
    (hContact:(phaseContacts d c (p*k) 0).Nonempty)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (hXi:cycleMultiplier d r b p=phaseAngle ((ν:ℝ)/k))
    {ν':ℤ} (hInv:(k:ℤ)∣(ν:ℤ)*ν'-1):
    ∃ q∈phaseContacts d c (p*k) 1,ExactPeriodicPoint d c q p ∧
      ∀ i:ℕ,∃ θ:ℤ→ℝ,StrictMono θ ∧
        (∀j,θ (j+k)=θ j+1)∧
        (∀j,∃ l:ℤ,(d:ℝ)^p*θ j=θ (j+ν)+l) ∧
        (∀j,θ j∈landingAngles d hd c (orbitPoint d c q i)):=by
  have hN:2≤p*k:=by have hp:=hb.1;nlinarith
  obtain ⟨q₀,g,hg,hgN,hgDiv,hgRep,hContacts,_⟩:=actual_center_contact_classification hd hc hContact
  let q:=orbitPoint d c q₀ 1
  have hq:q∈phaseContacts d c (p*k) 1:=by rw [hContacts];exact mem_singleton _
  have hqg:ExactPeriodicPoint d c q g:=exact_periodic_shift hg 1
  obtain ⟨hqFr,hqFix,hqRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩:=
    actual_shared_center_boundary_rays hd hc hN hq
  obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩:=
    actual_center_boundary_mark_radial_path hd hc hN hqFr hqFix hqRep
  have hRep:1<‖cycleMultiplier d (C 0) (z 0) (p*k)‖:=by rw [hC0,hz0];exact hqRep
  have hα:α∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
  have hβ:β∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
  obtain ⟨hPar,n,hn,hndiv,A,B,hAB',hB1',hABph,hAPR,hBPR,hAM,hAR,hBR,i,hAi,hBi⟩:=
    neutral_contact_radial_limit_has_marked_characteristic_pair hd E hE hC hz hH hZP (by omega:0<p*k)
      hRep hα hβ hne hAP hEnd hCne hμ
  have hbN:PeriodicPointOfPeriod d r b (p*k):=⟨by omega,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
  have hbμ:cycleMultiplier d r b (p*k)=1:=by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨u,v,huv,hu,hv,hup,hvp,huMin,hvMin,hul,hvl,hAll⟩:=
    actual_satellite_exactly_two_parameter_rays hd hk E hE hb hPrim
  have huL:PeriodicLanded E r u:=⟨hu,⟨p*k,by omega,hup⟩,hul⟩
  have hvL:PeriodicLanded E r v:=⟨hv,⟨p*k,by omega,hvp⟩,hvl⟩
  have hAL:PeriodicLanded E r' (phaseAngle A):=⟨norm_phaseAngle A,⟨n,hn,hAPR⟩,hAR⟩
  have hBL:PeriodicLanded E r' (phaseAngle B):=⟨norm_phaseAngle B,⟨n,hn,hBPR⟩,hBR⟩
  have he:r'=r:=actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc (by omega:1<p*k)
    hr'Closure hr hPar ⟨b,hbN,hbμ⟩ ⟨phaseAngle A,phaseAngle B,hABph,hAL,hBL⟩ ⟨u,v,huv,huL,hvL⟩
  have hAL':PeriodicLanded E r (phaseAngle A):=he ▸ hAL
  have hndiv':p*k∣n:=by
    rcases (hAll _).1 hAL' with h|h
    · exact huMin n hn (h ▸ hAPR)
    · exact hvMin n hn (h ▸ hAPR)
  have hnEq:n=p*k:=Nat.dvd_antisymm hndiv hndiv'
  have hg':ExactPeriodicPoint d (C 0) (z 0) g:=by rw [hC0,hz0];exact hqg
  obtain ⟨hgEq,_⟩:=actual_contact_matches_parent_mark_along_path hd hk hb hPrim hC hz hH hZP
    hg' hgN (he ▸ hEnd) hμ
  have hqP:ExactPeriodicPoint d c q p:=hgEq ▸ hqg
  have hAi':A∈landingAngles d hd c (orbitPoint d c q i):=by rw [hC0,hz0] at hAi;exact hAi
  have hRot:=actual_common_satellite_anchor_rotation hd hk E hE hc.mem_multibrotSet
    (exact_periodic_shift hqP i) hb hPrim hXi hInv hAi' (hnEq ▸ hAPR) (he ▸ hAR)
  refine ⟨q,hq,hqP,?_⟩
  intro j
  let l:ℕ:=((j%p+p)-(i%p))%p
  have hPp:0<p:=hb.1
  have hl:(l+i)%p=j%p:=by
    dsimp [l]
    have h1:i%p<p:=Nat.mod_lt _ hPp
    have h2:j%p<p:=Nat.mod_lt _ hPp
    have he:j%p+p-i%p+i%p=j%p+p:=by omega
    calc
      ((j%p+p-i%p)%p+i)%p=(j%p+p-i%p+i)%p:=Nat.mod_add_mod _ _ _
      _=(j%p+p-i%p+i%p)%p:=(Nat.add_mod_mod _ _ _).symm
      _=(j%p+p)%p:=by rw [he]
      _=j%p:=by simp [Nat.add_mod]
  have hEq:orbitPoint d c (orbitPoint d c q i) l=orbitPoint d c q j:=by
    rw [←orbitPoint_add,orbitPoint_mod_period hqP.periodic (l+i),orbitPoint_mod_period hqP.periodic j,hl]
  rw [←hEq]
  exact hRot l

end GeneralMultibrot.UnboundedActualCenterPortraitRotation
