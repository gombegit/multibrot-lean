/- Build a genuine analytic physical quotient contour for each
actual periodic access, fill its Jordan disk by actual QC, and
prove disjointness of all transverse translates from the literal
global ray-time lifts. No combinatorial cyclic order is assumed. -/
module
public import GeneralMultibrot.ActualAKLSContactCoordinateBuild
public import GeneralMultibrot.ActualAKLSAccessContourCalibration
public import GeneralMultibrot.ActualAKLSContactQCContourChain
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSAccessContourCalibration
open GeneralMultibrot.ActualAKLSContactContourNesting GeneralMultibrot.ActualAKLSContactQCContourChain
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSAccessQuotient
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSRayContourBuild
set_option maxHeartbeats 4500000

lemma actual_phaseAngle_eq_deck_exp (t:ℝ):phaseAngle t=exp (angularDeck*(t:ℂ)):=by
  unfold phaseAngle angularDeck
  congr 1
  push_cast;ring

theorem actual_unshifted_periodic_ray_contour {d n:ℕ}(hd:2≤d)(hn:0<n){a x lam:ℂ}
    (ha:a∈multibrotSet d)(hx:x∈filledJuliaSet d a)
    (C:ContactCoordinate d hd a x n)(hV:exp C.v=lam)
    (hLin:∀z∈ball x C.R,C.ψ ((criticalIter d a)^[n] z)=lam*C.ψ z)
    {θ:ℝ}(hPer:(phaseAngle θ)^(d^n)=phaseAngle θ)
    (hLand:θ∈landingAngles d hd a x)
    {L:ℝ→ℂ}(hLc:Continuous L)(hLS:∀t,L (t+1)=L t+C.v)
    {T:ℝ}(hLE:∀t≤T,exp (L t)=C.ψ (realRayTime d hd a (phaseAngle θ) n t)):
    ∃A:RayContour C,∃bA:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (A.F:ℂ→ℂ) bA∧0∈disk A.F∧
      A.angle=θ∧A.L=L∧A.T=T∧A.shift=0:=by
  obtain ⟨h,hh,P,hPd,hPi,hPn,⟨s,c,s',hs,hCal⟩,hW⟩:=
    actual_physical_periodic_access_contour hd hn ha (norm_phaseAngle θ) hPer hx hLand
      C.Rpos C.ψd C.ψ.injective.injOn C.ψ0 hLin C.vpos hV hLc hLS hLE
  have hv0:C.v≠0:=fun e=>by have h:=C.vpos;rw [e,zero_re] at h;exact (lt_irrefl _ h)
  obtain ⟨Q,hQd,hQi,hQn,hQcal,hQW⟩:=actual_calibrated_access_contour hh hPd hPi hPn
    hv0 hLc hLS (T:=s') (c:=c) (by
      intro t ht
      exact hCal t ht)
  obtain ⟨D,J,F,bF,hF,hFB,δ,hδ,hδh,hFE⟩:=
    actual_positive_analytic_contour_disk hh hQd hQi hQn hQW
  have hF0:0∈disk F:=by
    obtain ⟨w,hw,he⟩:=hFB.surjOn (J.inner (mem_singleton (0:ℂ)))
    exact ⟨w,hw,he⟩
  have hQcal'(t:ℝ):Q (exp (angularDeck*(t:ℂ)))=quotient C.v (L t):=by
    have he:exp (angularDeck*(t:ℂ))=annularExp ((t:ℂ)*I):=by unfold annularExp angularDeck;congr 1;ring
    rw [he,hQcal]
  let A:RayContour C:={
    angle:=θ,per:=hPer,land:=hLand,
    L:=L,Lc:=hLc,LS:=hLS,T:=T,LE:=hLE,
    h:=h,h₀:=δ,hpos:=hh,h₀pos:=hδ,
    Q:=Q,Qd:=hQd,Qcal:=hQcal',
    F:=F,shift:=0,Fcal:=by intro w hw;rw [zpow_zero,one_mul];exact hFE hw }
  exact ⟨A,bF,hF,hF0,rfl,rfl,rfl,rfl⟩

/-- A literal transverse translate of a marked contour, optionally
adding an integer to the same physical external-angle label. -/
def translatedRayContour {d n:ℕ}{hd:2≤d}{a x:ℂ}{C:ContactCoordinate d hd a x n}
    (A:RayContour C)(j k:ℤ):RayContour C:={
  angle:=A.angle+(j:ℝ),
  per:=by rw [phaseAngle_add_int];exact A.per,
  land:=landingAngles_add_int A.land j,
  L:=A.L,Lc:=A.Lc,LS:=A.LS,T:=A.T,
  LE:=by intro t ht;rw [phaseAngle_add_int];exact A.LE t ht,
  h:=A.h,h₀:=A.h₀,hpos:=A.hpos,h₀pos:=A.h₀pos,Q:=A.Q,Qd:=A.Qd,Qcal:=A.Qcal,
  F:=scaledHomeo (transverse C.v) (norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1) k A.F,
  shift:=A.shift+k,
  Fcal:=by
    intro w hw
    change transverse C.v^k*A.F w=transverse C.v^(A.shift+k)*A.Q w
    rw [A.Fcal _ hw,←mul_assoc,←zpow_add₀ (norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1),add_comm k A.shift] }

/-- Intersecting unshifted quotient contours with literal transverse
translations force a genuine equality of the physical ray phases
and the exact simultaneous integer log translation. -/
theorem actual_unshifted_contour_translate_intersection
    {d n:ℕ}(hd:2≤d)(hn:0<n){a x:ℂ}(ha:a∈multibrotSet d)
    {C:ContactCoordinate d hd a x n}(A B:RayContour C)(hA:A.shift=0)(hB:B.shift=0)
    (hALow:∀t≤A.T,realRayTime d hd a (phaseAngle A.angle) n t∈ball x C.R)
    (hBLow:∀t≤B.T,realRayTime d hd a (phaseAngle B.angle) n t∈ball x C.R)
    {k l:ℤ}{w:ℂ}(hwA:w∈scale (transverse C.v) k (contour A.F))
    (hwB:w∈scale (transverse C.v) l (contour B.F)):
    phaseAngle A.angle=phaseAngle B.angle∧
      ∃s t:ℝ,∃j:ℤ,s=t+(j:ℝ)∧
        A.L s=B.L t+((l-k:ℤ):ℂ)*angularDeck+(j:ℂ)*C.v:=by
  let a' := transverse C.v
  have ha' : a'≠0:=norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1
  obtain ⟨_,⟨p,hp,rfl⟩,heA⟩:=hwA
  obtain ⟨_,⟨q,hq,rfl⟩,heB⟩:=hwB
  obtain ⟨s,hs⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 hp)
  obtain ⟨t,ht⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 hq)
  have hs':exp (angularDeck*(s:ℂ))=p:=(actual_phaseAngle_eq_deck_exp s).symm.trans hs
  have ht':exp (angularDeck*(t:ℂ))=q:=(actual_phaseAngle_eq_deck_exp t).symm.trans ht
  change a'^k*A.F p=w at heA
  change a'^l*B.F q=w at heB
  rw [←hs',A.circle_cal,hA,zpow_zero,one_mul] at heA
  rw [←ht',B.circle_cal,hB,zpow_zero,one_mul] at heB
  have hEq:quotient C.v (A.L s)=a'^(l-k)*quotient C.v (B.L t):=by
    apply mul_left_cancel₀ (zpow_ne_zero _ ha')
    calc
      _=w:=heA
      _=a'^l*quotient C.v (B.L t):=heB.symm
      _=_:=by rw [←mul_assoc,←zpow_add₀ ha',show k+(l-k)=l by omega]
  have hRes:=actual_distinct_access_contour_translate hd hn ha (norm_phaseAngle A.angle)
    (norm_phaseAngle B.angle) C.ψ.injective.injOn A.LS B.LS
    (T:=min A.T B.T) (fun t ht=>hALow t (ht.trans (min_le_left _ _)))
    (fun t ht=>hBLow t (ht.trans (min_le_right _ _)))
    (fun t ht=>A.LE t (ht.trans (min_le_left _ _))) (fun t ht=>B.LE t (ht.trans (min_le_right _ _)))
    C.vpos hEq
  exact ⟨hRes.1,s,t,hRes.2⟩

theorem actual_distinct_periodic_ray_contour_translates_disjoint
    {d n:ℕ}(hd:2≤d)(hn:0<n){a x:ℂ}(ha:a∈multibrotSet d)
    {C:ContactCoordinate d hd a x n}(A B:RayContour C)(hA:A.shift=0)(hB:B.shift=0)
    (hALow:∀t≤A.T,realRayTime d hd a (phaseAngle A.angle) n t∈ball x C.R)
    (hBLow:∀t≤B.T,realRayTime d hd a (phaseAngle B.angle) n t∈ball x C.R)
    (hNe:phaseAngle A.angle≠phaseAngle B.angle)(k l:ℤ):
    Disjoint (scale (transverse C.v) k (contour A.F)) (scale (transverse C.v) l (contour B.F)):=by
  apply disjoint_left.2
  intro w hwA hwB
  exact hNe (actual_unshifted_contour_translate_intersection hd hn ha A B hA hB hALow hBLow hwA hwB).1

theorem actual_self_periodic_ray_contour_translates_disjoint
    {d n:ℕ}(hd:2≤d)(hn:0<n){a x:ℂ}(ha:a∈multibrotSet d)
    {C:ContactCoordinate d hd a x n}(A:RayContour C)(hA:A.shift=0)
    (hALow:∀t≤A.T,realRayTime d hd a (phaseAngle A.angle) n t∈ball x C.R)
    {k l:ℤ}(hNe:k≠l):
    Disjoint (scale (transverse C.v) k (contour A.F)) (scale (transverse C.v) l (contour A.F)):=by
  apply disjoint_left.2
  intro w hwA hwB
  obtain ⟨_,s,t,j,hs,he⟩:=actual_unshifted_contour_translate_intersection hd hn ha A A hA hA hALow hALow hwA hwB
  rw [hs,real_deck_shift A.LS] at he
  have h0:((l-k:ℤ):ℂ)*angularDeck=0:=by linear_combination -he
  have h0':((l-k:ℤ):ℂ)=0:=(mul_eq_zero.1 h0).resolve_right angularDeck_ne
  have hZ:(l-k:ℤ)=0:=by exact_mod_cast h0'
  exact hNe (by omega)

end GeneralMultibrot.ActualAKLSRayContourBuild
