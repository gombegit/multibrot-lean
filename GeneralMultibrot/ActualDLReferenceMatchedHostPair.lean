/- Actual near or far paired normalized reference tail, localized
in the true original physical host and then joined to the common
old divider inside the genuine local star inverse. The source and
target physical prefixes and terminal connectors use exactly
the same return parameter. Both whole references stay inside
the same old hybrid attachment sector after the old contact, and
their first accesses are genuinely simple. -/
module
public import GeneralMultibrot.ActualDLReferenceInsideSimpleStart
public import GeneralMultibrot.ActualDLReferenceHostSplit

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDLMaximalPruning
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2200000

/-- With genuine compact selected filled-sector material and the
actual local univalent return at the divider, construct paired
host access prefixes and local star connectors. The common old
attachment uses the actual inverse hybrid sector, not the
original global exterior-angle coordinate. -/
theorem actual_H4_matched_inside_host_pair {d:ℕ}{hd:2 ≤ d}{a:ℂ}(ha:a∈multibrotSet d)
    (Rs Rt:RaySector hd a){J U Ω D E W:Set ℂ}(H:ℂ≃ₜℂ)
    (hHJ:H '' J=filledJuliaSet d a)(hU:IsOpen U)(hΩ:IsOpen Ω)
    (hD:IsOpen D)(hE:IsOpen E)(hW:IsOpen W)
    (hDW:D⊆W)(hEW:E⊆W)
    {F g:ℂ → ℂ}(s:ℕ)(hF:Continuous F)(hCon:∀z∈U,H (F z)=(criticalIter d a)^[s] (H z))
    (hg:ContinuousOn g E)(hgD:MapsTo g E D)(hgF:∀z∈E,F (g z)=z)(hFinj:InjOn F D)
    {A B A' B':ℝ}{j:ℤ}(hA':A'=(d:ℝ)^s*A+j)(hB':B'=(d:ℝ)^s*B+j)
    (hAs:A∈Icc Rs.A Rs.B)(hBs:B∈Ioo Rs.A Rs.B)(hAt:A'∈Icc Rt.A Rt.B)(hBt:B'∈Ioo Rt.A Rt.B)
    {p q p':ℂ}(hp:(criticalIter d a)^[s] p=p')(hq:(criticalIter d a)^[s] q=q)
    (hqS:q∈Rs.reg)(hqT:q∈Rt.reg)
    (hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 q))
    (hqD:H.symm q∈D)(hqE:H.symm q∈E)(hp'ne:p'≠q)
    (hMs:IsCompact (H.symm '' (closure Rs.reg∩filledJuliaSet d a)))
    (hMsU:H.symm '' (closure Rs.reg∩filledJuliaSet d a)⊆U∩W)
    (hMtW:H.symm '' (closure Rt.reg∩filledJuliaSet d a)⊆W)
    (hMsΩ:(H.symm '' (closure Rs.reg∩filledJuliaSet d a))\{H.symm q}⊆Ω)
    (hMtΩ:(H.symm '' (closure Rt.reg∩filledJuliaSet d a))\{H.symm q}⊆Ω)
    (hOnly:∀z∈H.symm '' (closure Rs.reg∩filledJuliaSet d a),F z=H.symm q → z=H.symm q)
    (hSameBase:Rs.reg⊆Rt.reg)
    (hDbase:D⊆H.symm '' Rt.reg)(hEbase:E⊆H.symm '' Rt.reg):
    ∃u v:ℂ,∃Γ:Path (H.symm p) u,∃Λ:Path (H.symm p') v,
      ∃γ:Path u (H.symm q),∃lp:Path v (H.symm q),
      (∀t:I,F (Γ t)=Λ t ∧ F (γ t)=lp t)∧
      (∀t:I,0<t → Γ t∈Ω\J ∧ Λ t∈Ω\J)∧
      (∀t:I,γ t∈D ∧ lp t∈E)∧
      (∀t:I,0<t → (Γ.trans γ) t∈(H.symm '' Rt.reg)∩W∧
        (Λ.trans lp) t∈(H.symm '' Rt.reg)∩W)∧
      InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
  let M:=H.symm '' (closure Rs.reg∩filledJuliaSet d a)
  let T:=H.symm '' (closure Rt.reg∩filledJuliaSet d a)
  let α:=H.symm q
  have hαM:α∈M:=by
    have hqK:q∈filledJuliaSet d a:=by
      have hG:=completedRay_green hd ha hB 0 le_rfl
      rw [completedRay,extendLanding,if_neg (not_lt_of_ge le_rfl)] at hG
      by_contra hn;exact (greenPotential_pos_of_not_mem_filled hd hn).ne' hG
    exact mem_image_of_mem _ ⟨subset_closure hqS,hqK⟩
  have hFα:F α=α:=H.injective (by rw [hCon _ (hMsU hαM).1,show H α=q from H.apply_symm_apply _,hq])
  obtain ⟨r,hr,hrb,hRE,Ws,Wt,hWs,hWt,hM,hT,hSΩ,hTΩ,hSstar⟩:=
    actual_reference_host_neighborhoods hMs hΩ hΩ hD hE hqD hqE
      (show H.symm p'≠α from fun h=>hp'ne (H.symm.injective h)) hF hFα hOnly hMsΩ hMtΩ
  let Ws':=Ws∩W
  let Wt':=Wt∩W
  obtain ⟨Γ₀,Λ₀,hPath,hInside,hOut,hInj₀,hInj₁⟩:=actual_localized_inside_reference_simple_start ha Rs Rt H hHJ hU
    (hWs.inter hW) (hWt.inter hW) (show M⊆U∩Ws' from fun z hz=>⟨(hMsU hz).1,hM hz,(hMsU hz).2⟩)
    (show T⊆Wt' from fun z hz=>⟨hT hz,hMtW hz⟩) s hCon hA' hB' hAs hBs hAt hBt hp hq hqS hqT hA hB
  obtain ⟨t,ht0,ht1,hDist,hSD,hTE,hPref⟩:=actual_reference_host_first_hit hr hrb hRE hSΩ hTΩ hSstar Γ₀ Λ₀
    (fun t=>⟨(hPath t).1.2.1,(hPath t).2.1.1,(hPath t).2.2⟩)
  obtain ⟨γ,lp,_,hConn,_⟩:=actual_reference_host_star_connectors hr hRE hg hgD hgF hFinj hqD hFα Γ₀ Λ₀ t hDist hSD
    (fun v=>(hPath v).2.2)
  let Γ:Path (H.symm p) (Γ₀ t):=(Γ₀.subpath 0 t).cast Γ₀.source.symm rfl
  let Λ:Path (H.symm p') (Λ₀ t):=(Λ₀.subpath 0 t).cast Λ₀.source.symm rfl
  have hArg(v:I)(hv:0<v):Icc.convexComb (0:I) t v∈Ioo (0:I) 1:=by
    change 0<((Icc.convexComb (0:I) t v:I):ℝ) ∧ ((Icc.convexComb (0:I) t v:I):ℝ)<1
    have ht0':0<(t:ℝ):=ht0
    have ht1':(t:ℝ)<1:=ht1
    have hv0:0<(v:ℝ):=hv
    have h:0<(v:ℝ)*(t:ℝ) ∧ (v:ℝ)*(t:ℝ)<1:=
      ⟨mul_pos hv0 ht0',(mul_le_of_le_one_left ht0'.le v.2.2).trans_lt ht1'⟩
    simpa [Icc.coe_convexComb] using h
  have hNear(v:I)(hv:0<v):Γ v∈Ω\J ∧ Λ v∈Ω\J:=by
    have h:=hOut _ (hArg v hv)
    exact ⟨⟨(hPref v).1,h.1⟩,⟨(hPref v).2.1,h.2⟩⟩
  have hInsideS(v:I)(hv:0<v):Γ v∈(H.symm '' Rt.reg)∩W ∧ Λ v∈(H.symm '' Rt.reg)∩W:=by
    let u:=Icc.convexComb (0:I) t v
    have hu:0<u:=(hArg v hv).1
    have hS:H (Γ₀ u)∈Rt.reg:=hSameBase (hInside u hu).1
    have hT:H (Λ₀ u)∈Rt.reg:=(hInside u hu).2
    exact ⟨⟨⟨H (Γ₀ u),hS,H.symm_apply_apply _⟩,(hPath u).1.2.2⟩,
      ⟨⟨H (Λ₀ u),hT,H.symm_apply_apply _⟩,(hPath u).2.1.2⟩⟩
  refine ⟨Γ₀ t,Λ₀ t,Γ,Λ,γ,lp,fun v=>⟨(hPref v).2.2,(hConn v).2.2⟩,hNear,
    fun v=>⟨(hConn v).1,(hConn v).2.1⟩,?_,?_,?_⟩
  · intro v hv
    have hv0:0<(v:ℝ):=hv
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with hvle
    · let v':I:=⟨2*(v:ℝ),by linarith [v.2.1],by linarith⟩
      exact hInsideS v' (by change 0<2*(v:ℝ);linarith)
    · exact ⟨⟨hDbase (hConn _).1,hDW (hConn _).1⟩,
        ⟨hEbase (hConn _).2.1,hEW (hConn _).2.1⟩⟩
  · intro v hv w hw he
    let r:=fun i:I=>Icc.convexComb (0:I) t i
    have hr(i:I):((r i):ℝ)=(i:ℝ)*(t:ℝ):=by simp [r,Icc.coe_convexComb]
    have hm(i:I)(hi:i∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):r i∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      refine ⟨(r i).2.1,?_⟩
      change ((r i):ℝ) ≤ 1/4;rw [hr]
      exact (mul_le_of_le_one_right i.2.1 t.2.2).trans hi.2
    change Γ₀ (r v)=Γ₀ (r w) at he
    have hEq:r v=r w:=hInj₀ (hm v hv) (hm w hw) he
    have hEq':(v:ℝ)*(t:ℝ)=(w:ℝ)*(t:ℝ):=(hr v).symm.trans ((congrArg Subtype.val hEq).trans (hr w))
    exact Subtype.ext (mul_right_cancel₀ (ne_of_gt (show 0<(t:ℝ) from ht0)) hEq')
  · intro v hv w hw he
    let r:=fun i:I=>Icc.convexComb (0:I) t i
    have hr(i:I):((r i):ℝ)=(i:ℝ)*(t:ℝ):=by simp [r,Icc.coe_convexComb]
    have hm(i:I)(hi:i∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):r i∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      refine ⟨(r i).2.1,?_⟩
      change ((r i):ℝ) ≤ 1/4;rw [hr]
      exact (mul_le_of_le_one_right i.2.1 t.2.2).trans hi.2
    change Λ₀ (r v)=Λ₀ (r w) at he
    have hEq:r v=r w:=hInj₁ (hm v hv) (hm w hw) he
    have hEq':(v:ℝ)*(t:ℝ)=(w:ℝ)*(t:ℝ):=(hr v).symm.trans ((congrArg Subtype.val hEq).trans (hr w))
    exact Subtype.ext (mul_right_cancel₀ (ne_of_gt (show 0<(t:ℝ) from ht0)) hEq')

end GeneralMultibrot.ActualDLReferenceRayArm
