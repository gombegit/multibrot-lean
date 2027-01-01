/- The actual old tracked return with its one normalized hybrid
and positive-residue chart. Every eventual model mark constructed
by this context has a true physical landing, exact full phase
limit and the selected absolute periodic anchor retained; the
prescribed local inverse operation keeps the original source ray.
This records proved geometric data, not a symbolic lamination. -/
module
public import GeneralMultibrot.ActualDLPrescribedPhysicalPreimageMark
public import GeneralMultibrot.ActualDLOrientedSectorRepresentative
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualDLGlobalPositivePhaseChart
open GeneralMultibrot.ActualDLPrescribedPhysicalPreimageMark GeneralMultibrot.ActualDLPositiveEventualAccessOnto
open GeneralMultibrot.ActualDLOrientedSectorRepresentative GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualAllResidueParentChart
namespace GeneralMultibrot.ActualDLPhysicalMarkContext
set_option maxHeartbeats 2000000

structure Context (d p q:ℕ)(hd:2≤d)(c a:ℂ) where
  hp:0<p
  hq:0<q
  hc:c∈multibrotSet d
  ha:a∈multibrotSet d
  P:MarkedReturnData d p c
  J:ℂ≃ₜℂ
  J0:J 0=0
  conj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)
  img:J ''littleFill P.L=filledJuliaSet d a
  b:ℂ
  bMem:b∈littleFill P.L
  avoid:∀j:ℕ,0<j→(criticalIter d c)^[j] 0≠b
  anchor:∀v:ℂ,‖v‖=1→
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b))→
    ∃u:ℂ,‖u‖=1∧u^(d^(p*q))=u∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v)
  i:Fin p
  H:ℂ≃ₜℂ
  U:Set ℂ
  Uopen:IsOpen U
  Ksub:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆U
  eq:EqOn H (J∘((criticalIter d c)^[p-i.val-1])) U
  Himg:H ''((criticalIter d c)^[i.val+1] ''littleFill P.L)=filledJuliaSet d a
  slope:ℂ
  slopeNe:slope≠0
  slopeLim:Tendsto (fun z:ℂ=>H z/z) (cobounded ℂ) (𝓝 slope)

namespace Context
variable {d p q:ℕ}{hd:2≤d}{c a:ℂ}
def K (C:Context d p q hd c a):Set ℂ:=(criticalIter d c)^[C.i.val+1] ''littleFill C.P.L
def G (C:Context d p q hd c a):ℂ→ℂ:=(criticalIter d c)^[p-C.i.val-1]
theorem Kgeom (C:Context d p q hd c a):IsCompact C.K∧C.K⊆filledJuliaSet d c:=by
  obtain ⟨V,V',_,hK,hKG,_,_,_,_,_,_,_,_,_,_⟩:=actual_parent_chart_every_residue hd C.hp C.i.isLt
    C.P.L C.P.component C.P.connected C.P.bounded C.P.full C.P.skip C.P.zero
    C.J.continuous.continuousOn C.J.injective.injOn (fun W hW _=>C.J.isOpenMap W hW) C.P.L.Uopen
    (littleFill_subset_U C.P.L) subset_rfl C.conj C.img
  exact ⟨hK,hKG⟩
end Context

structure Mark {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)(m:ℕ)(x:ℂ)(A:ℝ) where
  modelReturn:(criticalIter d a)^[m] x=C.J C.b
  modelRay:A∈landingAngles d hd a x
  point:ℂ
  pointMem:point∈C.K
  angle:ℝ
  pointImage:C.H point=x
  physicalRay:angle∈landingAngles d hd c point
  phaseLimit:Tendsto (fun t=>globalPhi d hd a (C.H (physicalStrip hd c (t,angle)))) (𝓝[>] 0) (𝓝 (phaseAngle A))
  anchor:ℂ
  anchorNorm:‖anchor‖=1
  anchorPeriodic:anchor^(d^(p*q))=anchor
  anchorRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c anchor) (𝓝[>] 0) (𝓝 C.b)
  anchorLimit:Tendsto (fun t=>globalPhi d hd a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c anchor t))) (𝓝[>] 0) (𝓝 ((phaseAngle A)^(d^m)))
  anchorPower:(phaseAngle angle)^(d^((p-C.i.val-1)+p*m))=anchor

namespace Mark
variable {d p q:ℕ}{hd:2≤d}{c a:ℂ}{C:Context d p q hd c a}
theorem lift {m:ℕ}{x:ℂ}{A:ℝ}(hm:(criticalIter d a)^[m] x=C.J C.b)
    (hA:A∈landingAngles d hd a x):
    Nonempty (Mark C m x A):=by
  obtain ⟨z,hz,B,hJz,hB,hLim,u,hu,huP,huRay,huLim,huPow⟩:=
    actual_positive_eventual_model_access hd C.hp C.hq C.hc C.ha C.P C.J C.J0 C.conj C.img C.bMem C.avoid
      C.anchor C.i hA hm
  have hEq:C.H z=x:=(C.eq (C.Ksub hz)).trans hJz
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 z):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hLim':Tendsto (fun t=>globalPhi d hd a (C.H (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle A)):=
    hLim.congr' ((hBL.eventually (C.Uopen.mem_nhds (C.Ksub hz))).mono fun _ ht=>congrArg (globalPhi d hd a) (C.eq ht).symm)
  exact ⟨⟨hm,hA,z,hz,B,hEq,hB,hLim',u,hu,huP,huRay,huLim,huPow⟩⟩

/-- Same prescribed physical ray under the actual relative inverse.
The returned full absolute ray phase is exactly the selected old
physical mark, not merely a member of a finite landing set. -/
theorem pull {m s:ℕ}{x y:ℂ}{A B:ℝ}(M:Mark C m x A)
    (hy:(criticalIter d a)^[s] y=x)(hB:B∈landingAngles d hd a y)(hBP:(phaseAngle B)^(d^s)=phaseAngle A):
    ∃M':Mark C (m+s) y B,
      (criticalIter d c)^[p*s] M'.point=M.point∧
      (phaseAngle M'.angle)^(d^(p*s))=phaseAngle M.angle:=by
  obtain ⟨w,hw,D,hW,hD,hFw,hDP,hLim,hAnchor⟩:=
    actual_prescribed_physical_preimage_mark hd C.hp C.hq C.hc C.ha C.P C.J C.J0 C.conj C.img C.bMem C.avoid
      M.anchorNorm M.anchorPeriodic (by simp[norm_pow,norm_phaseAngle]) M.anchorRay M.anchorLimit
      C.i C.H C.Uopen C.Ksub C.eq C.Himg M.pointMem M.pointImage M.physicalRay M.modelReturn rfl M.anchorPower hy hB hBP
  have hyR:(criticalIter d a)^[m+s] y=C.J C.b:=by rw[iterate_add_apply,hy];exact M.modelReturn
  have hp:(phaseAngle B)^(d^(m+s))=(phaseAngle A)^(d^m):=by rw[Nat.add_comm m,pow_add,pow_mul,hBP]
  refine ⟨⟨hyR,hB,w,hw,D,hW,hD,hLim,M.anchor,M.anchorNorm,M.anchorPeriodic,M.anchorRay,?_,hAnchor⟩,hFw,hDP⟩
  rw[hp];exact M.anchorLimit

end Mark

/-- True actual physical sector from its matched endpoints and one
true interior matched mark. Its image material sides and endpoint
phases agree exactly. -/
theorem actual_sector_from_context_marks {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    (S:RaySector hd a){m₁ m₂ m₃:ℕ}{y:ℂ}{A:ℝ}(hy:S.x≠y)(hAI:A∈Ioo S.A S.B)
    (L:Mark C m₁ S.x S.A)(R:Mark C m₂ S.x S.B)(T:Mark C m₃ y A):
    ∃P:RaySector hd c,P.x=L.point∧phaseAngle P.A=phaseAngle L.angle∧phaseAngle P.B=phaseAngle R.angle∧
      C.H ''(C.K∩P.reg)=filledJuliaSet d a∩S.reg∧C.H ''(C.K∩P.opp.reg)=filledJuliaSet d a∩S.opp.reg:=by
  have hObj:L.point=R.point:=C.H.injective (L.pointImage.trans R.pointImage.symm)
  have hR:L.point≠T.point:=fun he=>hy (L.pointImage.symm.trans ((congrArg C.H he).trans T.pointImage))
  obtain ⟨hKc,hKG⟩:=C.Kgeom
  exact actual_source_sector_from_three_marked_rays C.hc C.ha hKc hKG L.pointMem T.pointMem hR C.H C.Himg
    C.slopeNe C.slopeLim S L.pointImage (T.pointImage.symm ▸ T.modelRay) hAI L.physicalRay (hObj.symm ▸ R.physicalRay) T.physicalRay
    L.phaseLimit R.phaseLimit T.phaseLimit

end GeneralMultibrot.ActualDLPhysicalMarkContext
