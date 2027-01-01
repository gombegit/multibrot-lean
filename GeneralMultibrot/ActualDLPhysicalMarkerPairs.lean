/- Complete true original inverse marker pairs from one marked
normalized model sector. Both endpoints are pulled back from the
SAME original base rays under the selected relative return. A third
actual ray inside each inverse sector fixes its physical side. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkContext
public import GeneralMultibrot.ActualDLFullInverseMarkerSectors
public import GeneralMultibrot.RayPullbackLanding
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.RayPullbackLanding
namespace GeneralMultibrot.ActualDLPhysicalMarkerPairs
set_option maxHeartbeats 2100000

structure MarkedSector {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    (m:ℕ)(Q:RaySector hd a) where
  left:Mark C m Q.x Q.A
  right:Mark C m Q.x Q.B
  S:RaySector hd c
  xEq:S.x=left.point
  AEq:phaseAngle S.A=phaseAngle left.angle
  BEq:phaseAngle S.B=phaseAngle right.angle
  regEq:C.H ''(C.K∩S.reg)=filledJuliaSet d a∩Q.reg
  oppEq:C.H ''(C.K∩S.opp.reg)=filledJuliaSet d a∩Q.opp.reg

namespace MarkedSector
variable {d p q:ℕ}{hd:2≤d}{c a:ℂ}{C:Context d p q hd c a}{m:ℕ}{Q:RaySector hd a}
theorem xMem (P:MarkedSector C m Q):P.S.x∈C.K:=P.xEq.symm ▸ P.left.pointMem
theorem xImage (P:MarkedSector C m Q):C.H P.S.x=Q.x:=by rw[P.xEq,P.left.pointImage]
theorem limA (P:MarkedSector C m Q):Tendsto (fun t=>globalPhi d hd a (C.H (physicalStrip hd c (t,P.S.A)))) (𝓝[>] 0) (𝓝 (phaseAngle Q.A)):=by
  simp only[physicalStrip_eq_angle_ray,P.AEq];simpa only[physicalStrip_eq_angle_ray] using P.left.phaseLimit
theorem limB (P:MarkedSector C m Q):Tendsto (fun t=>globalPhi d hd a (C.H (physicalStrip hd c (t,P.S.B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q.B)):=by
  simp only[physicalStrip_eq_angle_ray,P.BEq];simpa only[physicalStrip_eq_angle_ray] using P.right.phaseLimit

theorem ofMarks {k:ℕ}{y:ℂ}{u:ℝ}(hy:Q.x≠y)(hU:u∈Ioo Q.A Q.B)
    (L:Mark C m Q.x Q.A)(R:Mark C m Q.x Q.B)(T:Mark C k y u):
    Nonempty (MarkedSector C m Q):=by
  obtain ⟨S,hx,hA,hB,hReg,hOpp⟩:=actual_sector_from_context_marks C Q hy hU L R T
  exact ⟨⟨L,R,S,hx,hA,hB,hReg,hOpp⟩⟩

theorem lift {k:ℕ}{y:ℂ}{u:ℝ}(hQ:(criticalIter d a)^[m] Q.x=C.J C.b)
    (hy:Q.x≠y)(hU:u∈Ioo Q.A Q.B)(T:Mark C k y u):Nonempty (MarkedSector C m Q):=by
  obtain ⟨L⟩:=Mark.lift (C:=C) hQ Q.Al
  obtain ⟨R⟩:=Mark.lift (C:=C) hQ Q.Bl
  exact ofMarks hy hU L R T
end MarkedSector

/-- Exact phase of a true integer-indexed inverse angle. -/
theorem inverse_bin_phase {d:ℕ}(hd:2≤d)(s:ℕ)(A:ℝ)(j:ℕ):
    (phaseAngle ((A+j)/(d:ℝ)^s))^(d^s)=phaseAngle A:=by
  rw[←phaseAngle_pow]
  push_cast
  rw[mul_div_cancel₀ _ (by positivity:((d:ℝ)^s)≠0)]
  simpa only[Int.cast_natCast] using phaseAngle_add_int A (j:ℤ)

/-- Pull every marked sector to the true relative inverse in one
fixed positive physical phase, calibrating both absolute endpoint
phases to the original base pair. -/
theorem actual_marked_sector_inverse_family {d p q s m k:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(B:RaySector hd a)(P:MarkedSector C m B)
    {y:ℂ}{u:ℝ}(hy:B.x≠y)(hu:u∈Ioo B.A B.B)(T:Mark C k y u)
    (Q:Fin (d^s)→RaySector hd a)
    (hQ:∀j,(Q j).A=(B.A+j.val)/(d:ℝ)^s∧(Q j).B=(B.B+j.val)/(d:ℝ)^s∧
      (criticalIter d a)^[s] (Q j).x=B.x):
    ∃R:(j:Fin (d^s))→MarkedSector C (m+s) (Q j),
      ∀j,(criticalIter d c)^[p*s] (R j).S.x=P.S.x∧
        (phaseAngle (R j).S.A)^(d^(p*s))=phaseAngle P.S.A∧
        (phaseAngle (R j).S.B)^(d^(p*s))=phaseAngle P.S.B:=by
  classical
  have hEach(j:Fin (d^s)):∃R:MarkedSector C (m+s) (Q j),
        (criticalIter d c)^[p*s] R.S.x=P.S.x∧
        (phaseAngle R.S.A)^(d^(p*s))=phaseAngle P.S.A∧
        (phaseAngle R.S.B)^(d^(p*s))=phaseAngle P.S.B:=by
    have hLeft:(phaseAngle (Q j).A)^(d^s)=phaseAngle B.A:=by rw[(hQ j).1];exact inverse_bin_phase hd s B.A j.val
    have hRight:(phaseAngle (Q j).B)^(d^s)=phaseAngle B.B:=by rw[(hQ j).2.1];exact inverse_bin_phase hd s B.B j.val
    obtain ⟨L,hLx,hLa⟩:=Mark.pull P.left (hQ j).2.2 (Q j).Al hLeft
    obtain ⟨R,hRx,hRa⟩:=Mark.pull P.right (hQ j).2.2 (Q j).Bl hRight
    let v:ℝ:=(u+j.val)/(d:ℝ)^s
    have hVpow:(phaseAngle v)^(d^s)=phaseAngle u:=inverse_bin_phase hd s u j.val
    have hVland:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a ((phaseAngle v)^(d^s))) (𝓝[>] 0) (𝓝 y):=by rw[hVpow];exact T.modelRay
    obtain ⟨w,hw,_,hW⟩:=ray_landing_pullback_iterate hd (globalChart d hd) C.ha (norm_phaseAngle v) s hVland
    have hWland:v∈landingAngles d hd a w:=hW
    have hNe:(Q j).x≠w:=by intro h;exact hy ((hQ j).2.2.symm.trans (h ▸ hw))
    have hV:v∈Ioo (Q j).A (Q j).B:=by
      rw[(hQ j).1,(hQ j).2.1];exact ⟨(div_lt_div_iff_of_pos_right (by positivity:(0:ℝ)<(d:ℝ)^s)).2 (by linarith[hu.1]),
        (div_lt_div_iff_of_pos_right (by positivity:(0:ℝ)<(d:ℝ)^s)).2 (by linarith[hu.2])⟩
    obtain ⟨T',_,_⟩:=Mark.pull T hw hWland hVpow
    obtain ⟨S,hx,hA,hB,hReg,hOpp⟩:=actual_sector_from_context_marks C (Q j) hNe hV L R T'
    let U:MarkedSector C (m+s) (Q j):=⟨L,R,S,hx,hA,hB,hReg,hOpp⟩
    refine ⟨U,?_,?_,?_⟩
    · change (criticalIter d c)^[p*s] S.x=P.S.x;rw[hx,P.xEq];exact hLx
    · change (phaseAngle S.A)^(d^(p*s))=phaseAngle P.S.A;rw[hA,P.AEq];exact hLa
    · change (phaseAngle S.B)^(d^(p*s))=phaseAngle P.S.B;rw[hB,P.BEq];exact hRa
  choose R hR using hEach
  exact ⟨R,hR⟩

end GeneralMultibrot.ActualDLPhysicalMarkerPairs
