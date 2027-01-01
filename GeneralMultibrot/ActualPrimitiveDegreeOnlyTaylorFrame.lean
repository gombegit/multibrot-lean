/- Degree-only normalized Taylor frames of actual corrected recovered
returns, even when the original parameter lies off M. The SAME
physical room of the genuine Sample supplies both conformal radii;
the exact order-d coefficient removes dependence on the changing
diameter of the normalized model. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyMeasuredRoom
public import GeneralMultibrot.ActualPrimitiveUniformFrameScale
public import GeneralMultibrot.ActualPrimitiveRecoveryFrameScale

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveReturnScale
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
open GeneralMultibrot.ActualPrimitiveUniformFrameScale
open GeneralMultibrot.ActualPrimitiveUniformDiskCap
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyTaylorFrame
set_option maxHeartbeats 5000000

def recoveryDiskFromImage {U:Set ℂ}{q:ℂ}{φ:ℂ→ℂ}
    (hφ:DifferentiableOn ℂ φ (ball 0 1))(hi:InjOn φ (ball 0 1))
    (hIm:φ '' ball 0 1=U)(h0:φ 0=q):RecoveryDisk U q:=by
  let ψ:=invFunOn φ (ball 0 1)
  have hB:BijOn φ (ball 0 1) U:=
    ⟨hIm ▸ mapsTo_image _ _,hi,hIm ▸ surjOn_image _ _⟩
  have hψ:DifferentiableOn ℂ ψ U:=by
    have he:=DifferentiableOn.invFunOn hφ isOpen_ball hi
    rwa[hIm] at he
  have hψB:BijOn ψ U (ball 0 1):=hB.symm hB.invOn_invFunOn.symm
  have hψ0:ψ q=0:=by unfold ψ;rw[←h0,hi.leftInvOn_invFunOn (mem_ball_self one_pos)]
  exact ⟨ψ,φ,hψ,hφ,hψB,hB,hB.surjOn.rightInvOn_invFunOn,hi.leftInvOn_invFunOn,hψ0,h0⟩

/-- Identical jet/radius identity, using the forward physical charts
only. A LittleReturn (connected original parameter) is not needed. -/
theorem actual_forward_return_chart_scale {d n:ℕ}(hd:2≤d){c σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n)
    {f g:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball 0 1))
    (hg:DifferentiableOn ℂ g (ball 0 1))
    (hf0:f 0=0)(hg0:g 0=(criticalIter d c)^[n+1] 0)
    {ω:ℂ}(hPow:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[n+1] (f z)=g (ω*z^d)):
    ((scalePolynomial d n σ).eval c)^(d-1)*(deriv f 0)^d=ω*deriv g 0:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n+1]
  let A:ℂ:=(scalePolynomial d n σ).eval c
  let U:=dslope f 0
  let V:=dslope g 0
  have h0:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self one_pos
  have hU:ContinuousAt U 0:=continuousAt_dslope_same.2 (hf.differentiableAt (isOpen_ball.mem_nhds h0))
  have hV:ContinuousAt V 0:=continuousAt_dslope_same.2 (hg.differentiableAt (isOpen_ball.mem_nhds h0))
  have hU0:U 0=deriv f 0:=dslope_same _ _
  have hV0:V 0=deriv g 0:=dslope_same _ _
  have hUZ(z:ℂ):f z=z*U z:=by
    simpa only[sub_zero,hf0,smul_eq_mul] using (sub_smul_dslope f 0 z).symm
  have hVZ(z:ℂ):g z=F 0+z*V z:=by
    have he:=sub_smul_dslope g 0 z
    rw[sub_zero,hg0,smul_eq_mul] at he
    linear_combination -he
  obtain ⟨Q,hQ⟩:=actual_return_taylor_jet hd c σ hσ
  have hQ'(z:ℂ):F z=F 0+A^(d-1)*z^d+z^(d+1)*Q.eval z:=hQ z
  let M(z:ℂ):ℂ:=A^(d-1)*(U z)^d+z*(U z)^(d+1)*Q.eval (f z)
  let T(z:ℂ):ℂ:=ω*V (ω*z^d)
  have hLeft(z:ℂ):F (f z)-F 0=z^d*M z:=by
    rw[hQ']
    dsimp[M]
    rw[hUZ z,mul_pow,mul_pow,pow_succ z d]
    ring
  have hRight(z:ℂ):g (ω*z^d)-F 0=z^d*T z:=by rw[hVZ];dsimp[T];ring
  have hEq:∀ᶠ z in 𝓝[≠] (0:ℂ),M z=T z:=by
    filter_upwards[(isOpen_ball.eventually_mem h0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    change z≠0 at hne
    exact mul_left_cancel₀ (pow_ne_zero _ hne)
      ((hLeft z).symm.trans ((congrArg (fun x=>x-F 0) (hPow z hz)).trans (hRight z)))
  have hM:ContinuousAt M 0:=by
    dsimp[M]
    have hQf:ContinuousAt (fun z:ℂ=>Q.eval (f z)) 0:=Q.continuous.continuousAt.comp
      (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds h0))
    exact (continuousAt_const.mul (hU.pow _)).add ((continuousAt_id.mul (hU.pow _)).mul hQf)
  have hJ:ContinuousAt (fun z:ℂ=>ω*z^d) 0:=by fun_prop
  have hJ0:ω*(0:ℂ)^d=0:=by rw[zero_pow (by omega:d≠0),mul_zero]
  have hT:ContinuousAt T 0:=by
    dsimp[T]
    apply continuousAt_const.mul
    have hV':ContinuousAt V (ω*(0:ℂ)^d):=hJ0.symm ▸ hV
    exact hV'.comp_of_eq hJ rfl
  have he:M 0=T 0:=tendsto_nhds_unique (hM.tendsto.mono_left nhdsWithin_le_nhds)
    ((hT.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq.mono fun _ h=>h.symm))
  simpa only[M,T,zero_mul,mul_zero,add_zero,hJ0,hU0,hV0] using he

/-- The degree-only frame parameters are selected before every
sample, including samples of different corrected limiting models.
Both genuine original charts are now normalized by the ACTUAL
Taylor coefficient A(c), not the variable critical value Z. -/
theorem actual_uniform_Taylor_frame_from_recovered_room {d:ℕ}(hd:2≤d)
    {b C:ℝ}(hb:0<b)(hC:0<C):
    ∃lo Hi ρ r Bcrit:ℝ,0<lo∧0<Hi∧0<ρ∧ρ<1∧0<r∧r<1∧0<Bcrit∧
      ∀{n:ℕ}{c σ Z a:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
      (hA:((scalePolynomial d n σ).eval c)≠0)
      (hZ:Z≠0)(hZeq:Z=(criticalIter d c)^[n+1] 0)
      {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:0∈K)(hK1:1∈K)
      {b₀ B ρ₀ r₀:ℝ}(hr₀:r₀<1)
      (S:Sample d (n+1) c Z a K b₀ B ρ₀ r₀),
      let A:=(fun z:ℂ=>Z*z) ''K
      (∀z∈A,ball z (b*Metric.diam A)⊆S.source.E)→
      (∀z∈closure S.source.E,ball z (b*Metric.diam A)⊆S.source.V)→
      Metric.diam S.source.V≤C*Metric.diam A→
      let α:=(scalePolynomial d n σ).eval c
      let f:ℂ→ℂ:=fun z=>α*(Z*S.f z)
      let g:ℂ→ℂ:=fun z=>α*(Z*S.g z)
      let G:ℂ→ℂ:=fun z=>α*(criticalIter d c)^[n+1] (z/α)
      DifferentiableOn ℂ f (ball 0 1)∧InjOn f (ball 0 1)∧f 0=0∧
      lo≤‖deriv f 0‖∧‖deriv f 0‖≤Hi∧
      DifferentiableOn ℂ g (ball 0 1)∧InjOn g (ball 0 1)∧g 0=α*Z∧
      lo≤‖deriv g 0‖∧‖deriv g 0‖≤Hi∧‖α*Z‖≤Bcrit∧
      (deriv f 0)^d=S.ω*deriv g 0∧
      (∀z∈g ''ball 0 1,‖z‖≤max 1 C*Bcrit)∧
      f '' ball 0 1=(fun z:ℂ=>α*z) ''S.source.E∧
      g '' ball 0 1=(fun z:ℂ=>α*z) ''S.source.V∧
      f '' ball 0 1⊆g '' closedBall 0 ρ∧
      ((fun z:ℂ=>α*(Z*z)) ''K)⊆f ''closedBall 0 r∧
      (∀w∈ball 0 1,G (f w)=g (S.ω*w^d)):=by
  let Bstar:=max 1 (C/b)
  have hBs:1≤Bstar:=le_max_left _ _
  have hBp:0<Bstar:=zero_lt_one.trans_le hBs
  obtain ⟨r,hr,hr1,hCap⟩:=actual_uniform_disk_cap hb hC
  obtain ⟨ρ,hρ,hρ1,hNest⟩:=actual_uniform_disk_cap hb hC
  refine ⟨Bstar⁻¹^d,Bstar^d,ρ,r,Bstar/b,by positivity,by positivity,hρ,hρ1,hr,hr1,
    div_pos hBp hb,?_⟩
  intro n c σ Z a hσ hA hZ hZeq K hK hKc hK0 hK1 b₀ B ρ₀ r₀ hr₀ S
  dsimp only
  intro hRoom hRoomV hDiam
  let A:=(fun z:ℂ=>Z*z) ''K
  let D:=Metric.diam A
  let α:=(scalePolynomial d n σ).eval c
  let U:=S.source.E
  let V:=S.source.V
  let f₀:ℂ→ℂ:=fun z=>Z*S.f z
  let g₀:ℂ→ℂ:=fun z=>Z*S.g z
  have hAc:IsCompact A:=hK.image (by fun_prop)
  have hAco:IsPreconnected A:=hKc.image _ (by fun_prop)
  have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
  have hAZ:Z∈A:=⟨1,hK1,by simp⟩
  have hDlo:‖Z‖≤D:=by
    have h:=Metric.dist_le_diam_of_mem hAc.isBounded hAZ hA0
    simpa[dist_zero_right,D] using h
  have hD:0<D:=(norm_pos_iff.2 hZ).trans_le hDlo
  have hF0:f₀ 0=0:=by simp[f₀,S.fZero]
  have hG0:g₀ 0=Z:=by simp[g₀,S.gOne]
  have hFd:DifferentiableOn ℂ f₀ (ball 0 1):=S.fDiff.const_mul _
  have hGd:DifferentiableOn ℂ g₀ (ball 0 1):=S.gDiff.const_mul _
  have hFi:InjOn f₀ (ball 0 1):=fun z hz w hw he=>S.fInj hz hw (mul_left_cancel₀ hZ he)
  have hGi:InjOn g₀ (ball 0 1):=fun z hz w hw he=>S.gInj hz hw (mul_left_cancel₀ hZ he)
  have hZid : (fun x:ℂ => Z * (x / Z)) = id := by funext z;dsimp;field_simp[hZ]
  have hFU:f₀ '' ball 0 1=U:=by
    change ((fun z:ℂ=>Z*z)∘S.f) ''Disk=_
    rw[Set.image_comp,S.fPhysical,image_image,hZid,image_id]
  have hGV:g₀ '' ball 0 1=V:=by
    change ((fun z:ℂ=>Z*z)∘S.g) ''Disk=_
    rw[Set.image_comp,S.gPhysical,image_image,hZid,image_id]
  let A₁:=recoveryDiskFromImage hFd hFi hFU hF0
  let A₂:=recoveryDiskFromImage hGd hGi hGV hG0
  have hAU:A⊆U:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hwe⟩:=S.core hz
    rw[←hFU]
    exact ⟨w,closedBall_subset_ball hr₀ hw,by dsimp[f₀];rw[hwe]⟩
  have h0U:=hAU hA0
  have hZU:=hAU hAZ
  have h0V':(0:ℂ)∈V:=S.strict (subset_closure h0U)
  have hZV:Z∈V:=S.strict (subset_closure hZU)
  have hBoundU:∀z∈U,dist z 0≤C*D:=fun z hz=>
    (Metric.dist_le_diam_of_mem S.bounded (S.source.inner hz) h0V').trans hDiam
  have hBoundV:∀z∈V,dist z Z≤C*D:=fun z hz=>
    (Metric.dist_le_diam_of_mem S.bounded hz hZV).trans hDiam
  have hFbounds:=actual_recovery_disk_derivative_bounds S.source.openE A₁ (mul_pos hb hD)
    (hRoom 0 hA0) h0U hBoundU
  have hGbounds:=actual_recovery_disk_derivative_bounds S.source.openV A₂ (mul_pos hb hD)
    (hRoomV Z (subset_closure hZU)) hZV hBoundV
  change b*D≤‖deriv f₀ 0‖∧‖deriv f₀ 0‖≤C*D at hFbounds
  change b*D≤‖deriv g₀ 0‖∧‖deriv g₀ 0‖≤C*D at hGbounds
  have hFpos:0<‖deriv f₀ 0‖:=(mul_pos hb hD).trans_le hFbounds.1
  have hGpos:0<‖deriv g₀ 0‖:=(mul_pos hb hD).trans_le hGbounds.1
  have hPower:∀w∈ball (0:ℂ) 1,(criticalIter d c)^[n+1] (f₀ w)=g₀ (S.ω*w^d):=by
    intro w hw
    have he:=S.power w hw
    change (criticalIter d c)^[n+1] (Z*S.f w)/Z=S.g (S.ω*w^d) at he
    exact ((div_eq_iff hZ).1 he).trans (mul_comm _ _)
  have he:=actual_forward_return_chart_scale hd hσ hFd hGd hF0 (hG0.trans hZeq) hPower
  have hNorm:=congrArg norm he
  rw[norm_mul,norm_pow,norm_pow,norm_mul,S.phase,one_mul] at hNorm
  have hRatio (x y:ℝ)(hx:x≤C*D)(hy:b*D≤y):x≤Bstar*y:=by
    have hy0:0≤y:=(mul_pos hb hD).le.trans hy
    have h1:C*D≤(C/b)*y:=by
      rw[div_mul_eq_mul_div]
      apply (le_div_iff₀ hb).2
      have hp:=mul_le_mul_of_nonneg_left hy hC.le
      nlinarith [hp]
    exact hx.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy0))
  obtain ⟨hfL,hfH,hScale,hgL,hgH⟩:=actual_scaled_radius_bounds d hd hBs
    (norm_nonneg α) hFpos hGpos (hRatio _ _ hFbounds.2 hGbounds.1)
      (hRatio _ _ hGbounds.2 hFbounds.1) hNorm
  let f:ℂ→ℂ:=fun z=>α*f₀ z
  let g:ℂ→ℂ:=fun z=>α*g₀ z
  have hfd:DifferentiableOn ℂ f (ball 0 1):=hFd.const_mul _
  have hgd:DifferentiableOn ℂ g (ball 0 1):=hGd.const_mul _
  have hfi:InjOn f (ball 0 1):=fun z hz w hw he=>hFi hz hw (mul_left_cancel₀ hA he)
  have hgi:InjOn g (ball 0 1):=fun z hz w hw he=>hGi hz hw (mul_left_cancel₀ hA he)
  have hfDer:‖deriv f 0‖=‖α‖*‖deriv f₀ 0‖:=by
    rw[show deriv f 0=α*deriv f₀ 0 from
      ((hFd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv,norm_mul]
  have hgDer:‖deriv g 0‖=‖α‖*‖deriv g₀ 0‖:=by
    rw[show deriv g 0=α*deriv g₀ 0 from
      ((hGd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv,norm_mul]
  have hfLo:Bstar⁻¹^d≤‖deriv f 0‖:=by
    rw[hfDer]
    have hInv:0≤Bstar⁻¹:=inv_nonneg.mpr hBp.le
    have hinv1:Bstar⁻¹≤1:=inv_le_one_of_one_le₀ hBs
    have hInvPow:Bstar⁻¹^d≤Bstar⁻¹:=by
      calc
        _=(Bstar⁻¹)^(d-1)*Bstar⁻¹:=by rw[←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
        _≤1*Bstar⁻¹:=mul_le_mul_of_nonneg_right (pow_le_one₀ hInv hinv1) hInv
        _=_:=one_mul _
    exact hInvPow.trans hfL
  have hfHi:‖deriv f 0‖≤Bstar^d:=by
    rw[hfDer]
    exact hfH.trans (le_self_pow₀ hBs (by omega:d≠0))
  have hβ:‖α*Z‖≤Bstar/b:=by
    rw[norm_mul,le_div_iff₀ hb]
    have h:=mul_le_mul_of_nonneg_left hDlo (norm_nonneg α)
    have h2:=mul_le_mul_of_nonneg_right h hb.le
    have h3:=mul_le_mul_of_nonneg_left hFbounds.1 (norm_nonneg α)
    calc
      ‖α‖*‖Z‖*b≤‖α‖*D*b:=h2
      _=‖α‖*(b*D):=by ring
      _≤‖α‖*‖deriv f₀ 0‖:=h3
      _≤Bstar:=hfH
  have hαD:‖α‖*D≤Bstar/b:=by
    apply (le_div_iff₀ hb).2
    calc
      ‖α‖*D*b=‖α‖*(b*D):=by ring
      _≤‖α‖*‖deriv f₀ 0‖:=mul_le_mul_of_nonneg_left hFbounds.1 (norm_nonneg α)
      _≤Bstar:=hfH
  have hTarget:∀z∈g ''ball 0 1,‖z‖≤max 1 C*(Bstar/b):=by
    rintro _ ⟨w,hw,rfl⟩
    have hz:g₀ w∈V:=hGV ▸ mem_image_of_mem _ hw
    have hnorm:‖g₀ w‖≤C*D:=by
      simpa only[dist_zero_right] using (Metric.dist_le_diam_of_mem S.bounded hz h0V').trans hDiam
    change ‖α*g₀ w‖≤_
    rw[norm_mul]
    calc
      ‖α‖*‖g₀ w‖≤‖α‖*(C*D):=mul_le_mul_of_nonneg_left hnorm (norm_nonneg α)
      _=C*(‖α‖*D):=by ring
      _≤C*(Bstar/b):=mul_le_mul_of_nonneg_left hαD hC.le
      _≤max 1 C*(Bstar/b):=mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos hBp hb).le
  have hVco:IsPreconnected (closure U):=by
    rw[←hFU]
    exact ((convex_ball (0:ℂ) 1).isPreconnected.image f₀ hFd.continuousOn).closure
  have hrCap:∀z∈A,‖A₁.ψ z‖≤r:=hCap hD hAco hA0 hAU A₁.ψ0 A₁.ψd A₁.ψb.mapsTo hRoom
    (fun z hz=>hBoundU z (hAU hz))
  have hρCap:∀z∈closure U,‖A₂.ψ z‖≤ρ:=hNest hD hVco (subset_closure hZU) S.strict A₂.ψ0 A₂.ψd A₂.ψb.mapsTo hRoomV
    (fun z hz=>hBoundV z (S.strict hz))
  have hJet:(deriv f 0)^d=S.ω*deriv g 0:=by
    have hfD:deriv f 0=α*deriv f₀ 0:=((hFd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv
    have hgD:deriv g 0=α*deriv g₀ 0:=((hGd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv
    rw[hfD,hgD,mul_pow]
    calc
      α^d*(deriv f₀ 0)^d=α*(α^(d-1)*(deriv f₀ 0)^d):=by
        have hpow:α^d=α^(d-1)*α:=by rw[←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
        rw[hpow];ring
      _=α*(S.ω*deriv g₀ 0):=congrArg (fun z:ℂ=>α*z) he
      _=S.ω*(α*deriv g₀ 0):=by ring
  refine ⟨hfd,hfi,by simp[S.fZero],hfLo,hfHi,hgd,hgi,by simp[S.gOne],
    by rwa[hgDer],by rwa[hgDer],hβ,hJet,hTarget,?_,?_,?_,?_,?_⟩
  · change ((fun z:ℂ=>α*z)∘f₀) ''ball 0 1=_
    rw[Set.image_comp,hFU]
  · change ((fun z:ℂ=>α*z)∘g₀) ''ball 0 1=_
    rw[Set.image_comp,hGV]
  · rintro _ ⟨w,hw,rfl⟩
    have hz:f₀ w∈U:=hFU ▸ mem_image_of_mem _ hw
    refine ⟨A₂.ψ (f₀ w),mem_closedBall_zero_iff.2 (hρCap _ (subset_closure hz)),?_⟩
    change α*g₀ (A₂.ψ (f₀ w))=α*f₀ w
    exact congrArg (fun z=>α*z) (A₂.left _ (S.source.inner hz))
  · rintro _ ⟨z,hz,rfl⟩
    have hAz:Z*z∈A:=mem_image_of_mem _ hz
    refine ⟨A₁.ψ (Z*z),mem_closedBall_zero_iff.2 (hrCap _ hAz),?_⟩
    change α*f₀ (A₁.ψ (Z*z))=α*(Z*z)
    exact congrArg (fun z=>α*z) (A₁.left _ (hAU hAz))
  · intro w hw
    change α*(criticalIter d c)^[n+1] ((α*f₀ w)/α)=α*g₀ (S.ω*w^d)
    rw[mul_div_cancel_left₀ _ (show α ≠ 0 from hA),hPower w hw]

end GeneralMultibrot.ActualPrimitiveDegreeOnlyTaylorFrame
