/- Construct the matched source/target actual contact fans in the
same real reference turn. Exact full phase-set agreement determines
both the finite count and every ordered physical contour label.
This is the complete actual front end for marked contact quotient sew. -/
module
public import GeneralMultibrot.ActualAKLSFullContactFan
public import GeneralMultibrot.ActualAKLSContactFanOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSFullContactFan GeneralMultibrot.ActualAKLSContactFanOrder
namespace GeneralMultibrot.ActualAKLSPairedContactFans
set_option maxHeartbeats 4500000

structure MatchedContactFans (d:ℕ)(hd:2≤d)(a b x y:ℂ)(n:ℕ)(lamA lamB:ℂ)(θ₀:ℝ) where
  q:ℕ
  qTwo:1<q
  Ca:ContactCoordinate d hd a x n
  Cb:ContactCoordinate d hd b y n
  Da:ContactFan Ca q
  Db:ContactFan Cb q
  βa:NoWanderingDomains.BeltramiCoeff
  βb:NoWanderingDomains.BeltramiCoeff
  hCa:NoWanderingDomains.IsQCAnalytic (Ca.ψ:ℂ→ℂ) βa
  hCb:NoWanderingDomains.IsQCAnalytic (Cb.ψ:ℂ→ℂ) βb
  hVa:exp Ca.v=lamA
  hVb:exp Cb.v=lamB
  hLinA:∀z∈ball x Ca.R,Ca.ψ ((criticalIter d a)^[n] z)=lamA*Ca.ψ z
  hLinB:∀z∈ball y Cb.R,Cb.ψ ((criticalIter d b)^[n] z)=lamB*Cb.ψ z
  βA:ℕ→NoWanderingDomains.BeltramiCoeff
  βB:ℕ→NoWanderingDomains.BeltramiCoeff
  hA:∀j≤q,NoWanderingDomains.IsQCAnalytic ((Da.R j).F:ℂ→ℂ) (βA j)
  hB:∀j≤q,NoWanderingDomains.IsQCAnalytic ((Db.R j).F:ℂ→ℂ) (βB j)
  hA0:(Da.R 0).angle=θ₀
  hB0:(Db.R 0).angle=θ₀
  hAL:(Da.R q).angle=θ₀+1
  hBL:(Db.R q).angle=θ₀+1
  hLA:(Da.R q).L=(Da.R 0).L
  hLB:(Db.R q).L=(Db.R 0).L
  hSA:(Da.R q).shift=(Da.R 0).shift+1
  hSB:(Db.R q).shift=(Db.R 0).shift+1
  hAT:∀j<q,(Da.R j).angle∈landingAngles d hd a x∩Ico θ₀ (θ₀+1)
  hBT:∀j<q,(Db.R j).angle∈landingAngles d hd b y∩Ico θ₀ (θ₀+1)
  hACover:∀t∈landingAngles d hd a x∩Ico θ₀ (θ₀+1),∃j<q,(Da.R j).angle=t
  hBCover:∀t∈landingAngles d hd b y∩Ico θ₀ (θ₀+1),∃j<q,(Db.R j).angle=t
  hLabels:∀j≤q,(Da.R j).angle=(Db.R j).angle
  hGapA:∀i<q,NextGap (landingAngles d hd a x) (Da.R i).angle (Da.R (i+1)).angle∧
    (Da.R (i+1)).angle<(Da.R i).angle+1
  hGapB:∀i<q,NextGap (landingAngles d hd b y) (Db.R i).angle (Db.R (i+1)).angle∧
    (Db.R (i+1)).angle<(Db.R i).angle+1
  hLowA:∀j≤q,∀t≤(Da.R j).T,realRayTime d hd a (phaseAngle (Da.R j).angle) n t∈ball x Ca.R
  hLowB:∀j≤q,∀t≤(Db.R j).T,realRayTime d hd b (phaseAngle (Db.R j).angle) n t∈ball y Cb.R

theorem actual_paired_full_contact_fans
    {d pA pB n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y lamA lamB:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hpA:ExactPeriodicPoint d a x pA)(hRepPA:1<‖cycleMultiplier d a x pA‖)
    (hpB:ExactPeriodicPoint d b y pB)(hRepPB:1<‖cycleMultiplier d b y pB‖)
    (hFx:(criticalIter d a)^[n] x=x)(hFy:(criticalIter d b)^[n] y=y)
    (hDerA:HasDerivAt ((criticalIter d a)^[n]) lamA x)(hRepA:1<‖lamA‖)
    (hDerB:HasDerivAt ((criticalIter d b)^[n]) lamB y)(hRepB:1<‖lamB‖)
    {KA KB:Set ℂ}(hKA:IsCompact KA)(hKAc:IsPreconnected KA)(hx:x∈KA)
    (hKAn:∃z∈KA,z≠x)(hKAfilled:KA⊆filledJuliaSet d a)
    (hKB:IsCompact KB)(hKBc:IsPreconnected KB)(hy:y∈KB)
    (hKBn:∃z∈KB,z≠y)(hKBfilled:KB⊆filledJuliaSet d b)
    (hClass:landingAngles d hd a x=landingAngles d hd b y)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    Nonempty (MatchedContactFans d hd a b x y n lamA lamB θ₀):=by
  have hθB:θ₀∈landingAngles d hd b y:=hClass ▸ hθ
  have hTwoB:∃θ∈landingAngles d hd b y,phaseAngle θ≠phaseAngle θ₀:=hClass ▸ hTwo
  obtain ⟨mA,Ca,βa,Da,βA,hCa,hVa,hLinA,hA,hA0,hAL,hSA0,hSA1,hLA,hAT,hACover,hAI,hLowA⟩:=
    actual_full_contact_fan hd hn ha hpA hRepPA hFx hDerA hRepA hKA hKAc hx hKAn hKAfilled hθ hPer
  obtain ⟨mB,Cb,βb,Db,βB,hCb,hVb,hLinB,hB,hB0,hBL,hSB0,hSB1,hLB,hBT,hBCover,hBI,hLowB⟩:=
    actual_full_contact_fan hd hn hb hpB hRepPB hFy hDerB hRepB hKB hKBc hy hKBn hKBfilled hθB hPer
  have hQA:1<mA+1:=actual_complete_contact_fan_dividing_count Da hA0 hACover hTwo
  have hQB:1<mB+1:=actual_complete_contact_fan_dividing_count Db hB0 hBCover hTwoB
  have hGapA:=actual_complete_contact_fan_successors Da hn ha (hKAfilled hx) hQA hA0 hAL hAT hACover hAI
  have hGapB:=actual_complete_contact_fan_successors Db hn hb (hKBfilled hy) hQB hB0 hBL hBT hBCover hBI
  obtain ⟨hQ,hLabels⟩:=actual_common_contact_fan_labels Da Db hClass hA0 hB0 hAL hBL
    (fun i hi=>(hAT i hi).2) (fun i hi=>(hBT i hi).2)
    (fun i hi=>(hGapA i hi).1) (fun i hi=>(hGapB i hi).1)
  have hm:mA=mB:=by omega
  subst mB
  have hSA:(Da.R (mA+1)).shift=(Da.R 0).shift+1:=by rw [hSA1,hSA0,zero_add]
  have hSB:(Db.R (mA+1)).shift=(Db.R 0).shift+1:=by rw [hSB1,hSB0,zero_add]
  exact ⟨⟨mA+1,hQA,Ca,Cb,Da,Db,βa,βb,hCa,hCb,hVa,hVb,hLinA,hLinB,
    βA,βB,hA,hB,hA0,hB0,hAL,hBL,hLA,hLB,hSA,hSB,hAT,hBT,hACover,hBCover,hLabels,
    hGapA,hGapB,hLowA,hLowB⟩⟩

/-- For actual unicritical parameters the connected compact set used
in the common access winding argument can be the true whole filled
Julia set. Its nontriviality follows from the unique critical point:
a repelling periodic contact is not 0, while 0 belongs to K. -/
theorem actual_paired_full_contact_fans_global_filled
    {d pA pB n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y lamA lamB:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hpA:ExactPeriodicPoint d a x pA)(hRepPA:1<‖cycleMultiplier d a x pA‖)
    (hpB:ExactPeriodicPoint d b y pB)(hRepPB:1<‖cycleMultiplier d b y pB‖)
    (hFx:(criticalIter d a)^[n] x=x)(hFy:(criticalIter d b)^[n] y=y)
    (hDerA:HasDerivAt ((criticalIter d a)^[n]) lamA x)(hRepA:1<‖lamA‖)
    (hDerB:HasDerivAt ((criticalIter d b)^[n]) lamB y)(hRepB:1<‖lamB‖)
    (hClass:landingAngles d hd a x=landingAngles d hd b y)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    Nonempty (MatchedContactFans d hd a b x y n lamA lamB θ₀):=by
  have hx:x∈filledJuliaSet d a:=periodicPoint_bounded_orbit hpA.periodic
  have hy:y∈filledJuliaSet d b:=periodicPoint_bounded_orbit hpB.periodic
  have hx0:0≠x:=by
    intro he
    have hz:cycleMultiplier d a x pA=0:=(cycleMultiplier_eq_zero_iff hd a x pA).2
      ⟨0,hpA.1,by simpa [orbitPoint] using he.symm⟩
    rw [hz,norm_zero] at hRepPA
    linarith
  have hy0:0≠y:=by
    intro he
    have hz:cycleMultiplier d b y pB=0:=(cycleMultiplier_eq_zero_iff hd b y pB).2
      ⟨0,hpB.1,by simpa [orbitPoint] using he.symm⟩
    rw [hz,norm_zero] at hRepPB
    linarith
  refine actual_paired_full_contact_fans hd hn ha hb hpA hRepPA hpB hRepPB hFx hFy hDerA hRepA hDerB hRepB
    (isCompact_filledJuliaSet hd a) (connected_filledJulia_and_boundary hd ha).1.isPreconnected hx
    ⟨0,(mem_multibrotSet_iff_zero_mem_filled d a).1 ha,hx0⟩ subset_rfl
    (isCompact_filledJuliaSet hd b) (connected_filledJulia_and_boundary hd hb).1.isPreconnected hy
    ⟨0,(mem_multibrotSet_iff_zero_mem_filled d b).1 hb,hy0⟩ subset_rfl hClass hθ hPer hTwo

end GeneralMultibrot.ActualAKLSPairedContactFans
