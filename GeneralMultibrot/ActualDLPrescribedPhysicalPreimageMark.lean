/- A prescribed true model inverse ray has an actual relative
physical preimage of the SAME previously marked source ray.
Its absolute return phase, physical landing, and full intrinsic
phase are retained. This supplies the exact periodic marker
fiber in the original plane, not merely model angle order. -/
module
public import GeneralMultibrot.ActualDLPositiveEventualAccessIdentify
public import GeneralMultibrot.ActualDLReducedFiberExact
public import GeneralMultibrot.ActualDLActualTree
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLPositiveEventualAccessIdentify GeneralMultibrot.ActualDLPositiveEventualAccessOnto
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualAllResidueParentChart
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDLActualTree
namespace GeneralMultibrot.ActualDLPrescribedPhysicalPreimageMark
set_option maxHeartbeats 2300000

/-- Actual same-marked-ray pullback at any relative depth. The
new source ray maps under the exact absolute polynomial iterate
to the originally prescribed physical source ray. -/
theorem actual_prescribed_physical_preimage_mark {d p q m s:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c a b x y z:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(P:MarkedReturnData d p c)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (hb:b∈littleFill P.L)(hAvoid:∀j:ℕ,0<j→(criticalIter d c)^[j] 0≠b)
    {u v:ℂ}(hu:‖u‖=1)(huP:u^(d^(p*q))=u)(hv:‖v‖=1)
    (huRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (i:Fin p)
    (H:ℂ≃ₜℂ){U:Set ℂ}(hU:IsOpen U)(hKU:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆U)
    (hEq:EqOn H (J∘((criticalIter d c)^[p-i.val-1])) U)
    (hHImg:H ''((criticalIter d c)^[i.val+1] ''littleFill P.L)=filledJuliaSet d a)
    (hz:z∈(criticalIter d c)^[i.val+1] ''littleFill P.L)(hX:H z=x)
    {A B C:ℝ}(hB:B∈landingAngles d hd c z)
    (hxb:(criticalIter d a)^[m] x=J b)(hAP:(phaseAngle A)^(d^m)=v)
    (hBP:(phaseAngle B)^(d^((p-i.val-1)+p*m))=u)
    (hyx:(criticalIter d a)^[s] y=x)(hC:C∈landingAngles d hd a y)
    (hCP:(phaseAngle C)^(d^s)=phaseAngle A):
    ∃w∈(criticalIter d c)^[i.val+1] ''littleFill P.L,∃D:ℝ,
      H w=y∧D∈landingAngles d hd c w∧
      (criticalIter d c)^[p*s] w=z∧(phaseAngle D)^(d^(p*s))=phaseAngle B∧
      Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,D)))) (𝓝[>] 0) (𝓝 (phaseAngle C))∧
      (phaseAngle D)^(d^((p-i.val-1)+p*(m+s)))=u:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let G:=f^[p-i.val-1]
  let K:=f^[i.val+1] ''littleFill P.L
  have hXin:x∈filledJuliaSet d a:=hHImg ▸ ⟨z,hz,hX⟩
  have hyMem:g^[s] y∈filledJuliaSet d a:=hyx.symm ▸ hXin
  change y∈g^[s] ⁻¹'filledJuliaSet d a at hyMem
  rw[iterate_filled_preimage hd a] at hyMem
  obtain ⟨w,hw,hW⟩:=hHImg.symm ▸ hyMem
  obtain ⟨V,V',hTail,hKc,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) subset_rfl hConj hImg
  have hFinv:MapsTo F K K:=by
    rintro _ ⟨v,hv,rfl⟩
    change f^[p] (f^[i.val+1] v)∈K
    rw[←iterate_add_apply,Nat.add_comm p,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant P.L hv)
  have hHconj(v:ℂ)(hv:v∈K):H (F v)=g (H v):=by
    rw[hEq (hKU (hFinv hv)),hEq (hKU hv)]
    exact hTconj v (hKV hv)
  have hIter:∀n:ℕ,H (F^[n] w)=g^[n] (H w):=by
    intro n;induction n with
    | zero=>rfl
    | succ n ih=>rw[iterate_succ_apply',iterate_succ_apply',hHconj _ ((hFinv.iterate n) hw),ih]
  have hFw:F^[s] w=z:=H.injective (by rw[hIter,hW,hyx,hX])
  have hFw':f^[p*s] w=z:=by rw[iterate_mul];exact hFw
  obtain ⟨D,hD,hDp⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hB
    (show orbitPoint d c w (p*s)=z from hFw')
  have hA':(phaseAngle C)^(d^(m+s))=v:=by rw[Nat.add_comm m,pow_add,pow_mul,hCP,hAP]
  have hB':(phaseAngle D)^(d^((p-i.val-1)+p*(m+s)))=u:=by
    rw[show p-i.val-1+p*(m+s)=p*s+(p-i.val-1+p*m) by rw[Nat.mul_add];omega]
    rw[pow_add,pow_mul,hDp,hBP]
  have hyb:g^[m+s] y=J b:=by rw[iterate_add_apply,hyx,hxb]
  have hWJ:J (G w)=y:=(hEq (hKU hw)).symm.trans hW
  have hLim:=actual_identify_positive_eventual_model_access hd hp hq hc ha P J hJ0 hConj hImg hb hAvoid hu huP hv huRay hvLim i hw
    hC hD hyb hWJ hA' hB'
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 w):=by simp only[physicalStrip_eq_angle_ray];exact hD
  have hLim':Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,D)))) (𝓝[>] 0) (𝓝 (phaseAngle C)):=
    hLim.congr' ((hDL.eventually (hU.mem_nhds (hKU hw))).mono fun t ht=>
      congrArg (globalPhi d hd a) (hEq ht).symm)
  exact ⟨w,hw,D,hW,hD,hFw',hDp,hLim',hB'⟩

end GeneralMultibrot.ActualDLPrescribedPhysicalPreimageMark
