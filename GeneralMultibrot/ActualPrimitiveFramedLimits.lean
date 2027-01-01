/- Compact limiting actual normalized unicritical return frames,
including the exact degree-d chart identity and the nonescaping
critical point. No hybrid continuity or parameter rigidity assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveFrameNormalFamily
public import GeneralMultibrot.FramedUnicriticalGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveFrameNormalFamily
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveFramedLimits
set_option maxHeartbeats 2800000

/-- Exact genuine inverse disk coordinate of a univalent holomorphic
map; no boundary extension. -/
def frameDiskCoordinates {F:ℂ→ℂ}(Fd:DifferentiableOn ℂ F D)(Fi:InjOn F D)
    {a:ℂ}(ha:F 0=a):DiskCoordinates (F '' D) a:=by
  let h:=Function.invFunOn F D
  have hB:BijOn F D (F '' D):=Fi.bijOn_image
  have hd:DifferentiableOn ℂ h (F '' D):=Fd.invFunOn isOpen_ball Fi
  have hb:BijOn h (F '' D) D:=hB.symm hB.invOn_invFunOn.symm
  exact ⟨h,F,hd,Fd,hb,hB,hB.surjOn.rightInvOn_invFunOn,Fi.leftInvOn_invFunOn,
    by rw [←ha];exact Fi.leftInvOn_invFunOn (mem_ball_self one_pos),ha⟩

/-- Uniform local convergence plus actual compact containment gives
convergence evaluated at moving points in that compact set. -/
theorem actual_moving_chart_eval {ι:Type*}(l:Ultrafilter ι){f:ι→ℂ→ℂ}{F:ℂ→ℂ}
    (hF:TendstoLocallyUniformlyOn f F l D)(hCont:ContinuousOn F D)
    {r:ℝ}(hr:r<1){w:ι→ℂ}{x:ℂ}
    (hx:‖x‖≤r)(hw:∀ᶠ j in l,‖w j‖≤r)(hLim:Tendsto w l (𝓝 x)):
    Tendsto (fun j=>f j (w j)) l (𝓝 (F x)):=by
  let K:=closedBall (0:ℂ) r
  have hKD:K⊆D:=closedBall_subset_ball hr
  have hU: TendstoUniformlyOn f F l K:=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hF K hKD (isCompact_closedBall _ _)
  have hxD:x∈D:=mem_ball_zero_iff.2 (hx.trans_lt hr)
  have hwd:∀ᶠ j in l,w j∈D:=hw.mono fun j hj=>mem_ball_zero_iff.2 (hj.trans_lt hr)
  have hFL:Tendsto (fun j=>F (w j)) l (𝓝 (F x)):=
    (hCont.continuousWithinAt hxD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hLim,hwd⟩)
  rw [Metric.tendsto_nhds] at hFL ⊢
  intro ε hε
  have hU':=(Metric.tendstoUniformlyOn_iff.1 hU) (ε/2) (half_pos hε)
  filter_upwards [hU',hw,hFL (ε/2) (half_pos hε)] with j hj hj' hj''
  have hErr:=hj (w j) (mem_closedBall_zero_iff.2 hj')
  have hTri:=dist_triangle (f j (w j)) (F (w j)) (F x)
  rw [dist_comm (F (w j)) (f j (w j))] at hErr
  linarith

/-- The exact normalized frame relations and entire bounded critical
orbit pass through compact conformal limits. This constructs an actual
framed germ of degree d with 0 in its filled set, not just limiting
formal Taylor coefficients. -/
theorem actual_normalized_framed_limit {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){f g:ι→ℂ→ℂ}{ω:ι→ℂ}{w:ι→ℕ→ℂ}{b B C ρ r:ℝ}
    (hb:0<b)(hρ:ρ<1)(hr:0≤r)(hr1:r<1)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀ᶠ j in l,DifferentiableOn ℂ (g j) D∧InjOn (g j) D∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hNest:∀ᶠ j in l,f j '' D⊆g j ''closedBall (0:ℂ) ρ)
    (hZero:∀ᶠ j in l,f j 0=0)
    (hPhase:∀ᶠ j in l,‖ω j‖=1)
    (hJet:∀ᶠ j in l,(deriv (f j) 0)^d=ω j*deriv (g j) 0)
    (hOrbit:∀ᶠ j in l,w j 0=0∧∀k:ℕ,‖w j k‖≤r∧
      f j (w j (k+1))=g j (ω j*(w j k)^d)):
    ∃G:ℂ→ℂ,∃L:Frame d G,0∈fill L∧
      TendstoLocallyUniformlyOn f L.source.φ l D∧TendstoLocallyUniformlyOn g L.target.φ l D∧
      Tendsto ω l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      ∀z∈fill L, z∈L.source.φ '' D:=by
  obtain ⟨F,T,Fd,Td,Fi,Ti,hF,hT,hCl,hComp,hStrict⟩:=actual_nested_frame_limit l hb hρ hf hg hNest
  have hD0:(0:ℂ)∈D:=mem_ball_self one_pos
  have hF0:F 0=0:=tendsto_nhds_unique (hF.tendsto_at hD0) (tendsto_const_nhds.congr' (hZero.mono fun _ hj=>hj.symm))
  obtain ⟨lam,hlam,hlamle⟩:=exists_lim (𝒰:=l) (u:=ω) (B:=1) (hPhase.mono fun _ hj=>hj.le)
  have hlamN:‖lam‖=1:=tendsto_nhds_unique hlam.norm (tendsto_const_nhds.congr' (hPhase.mono fun _ hj=>hj.symm))
  let U:=F '' D
  let V:=T '' D
  let C₁:DiskCoordinates U 0:=frameDiskCoordinates Fd Fi hF0
  let P:ℂ→ℂ:=fun z=>T (lam*(C₁.ψ z)^d)
  have hC₁:C₁.φ=F:=rfl
  have hC₁0:C₁.ψ 0=0:=C₁.ψ0
  have hP0:P 0=T 0:=by simp [P,hC₁0,zero_pow (by omega:d≠0)]
  let C₂:DiskCoordinates V (P 0):=frameDiskCoordinates Td Ti hP0.symm
  have hC₂:C₂.φ=T:=rfl
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Fd Fi
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Td Ti
  let L:Frame d P:=⟨U,V,hUo,hVo,hComp,hStrict,C₁,C₂,lam,hlamN,fun z hz=>by
    change T (lam*(C₁.ψ (C₁.φ z))^d)=C₂.φ (lam*z^d)
    rw [C₁.right _ hz,hC₂]⟩
  have hDerF:= (hF.deriv (hf.mono fun _ hj=>hj.1) isOpen_ball).tendsto_at hD0
  have hDerT:= (hT.deriv (hg.mono fun _ hj=>hj.1) isOpen_ball).tendsto_at hD0
  have hDj:(deriv F 0)^d=lam*deriv T 0:=tendsto_nhds_unique (hDerF.pow _)
    ((hlam.mul hDerT).congr' (hJet.mono fun _ hj=>hj.symm))
  have hLimits:∀k:ℕ,∃v:ℂ,Tendsto (fun j=>w j k) l (𝓝 v)∧‖v‖≤r:=fun k=>
    exists_lim (𝒰:=l) (u:=fun j=>w j k) (B:=r) (hOrbit.mono fun _ hj=>(hj.2 k).1)
  choose v hv using hLimits
  have hv0:v 0=0:=tendsto_nhds_unique (hv 0).1 (tendsto_const_nhds.congr' (hOrbit.mono fun _ hj=>hj.1.symm))
  have hvD:∀k,v k∈D:=fun k=>mem_ball_zero_iff.2 ((hv k).2.trans_lt hr1)
  have hNorm(k:ℕ):‖lam*(v k)^d‖≤r:=by
    rw [norm_mul,hlamN,one_mul,norm_pow]
    calc _≤r^d:=pow_le_pow_left₀ (norm_nonneg _) (hv k).2 _
         _≤r:=by
           calc _=r^(d-1)*r:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
                _≤1*r:=mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1.le) hr
                _=_:=one_mul _
  have hEq(k:ℕ):F (v (k+1))=T (lam*(v k)^d):=by
    have hLeft:=actual_moving_chart_eval l hF Fd.continuousOn hr1 (hv (k+1)).2
      (hOrbit.mono fun _ hj=>(hj.2 (k+1)).1) (hv (k+1)).1
    have hRBound:∀ᶠ j in l,‖ω j*(w j k)^d‖≤r:=by
      filter_upwards [hPhase,hOrbit] with j hj hj'
      rw [norm_mul,hj,one_mul,norm_pow]
      calc _≤r^d:=pow_le_pow_left₀ (norm_nonneg _) (hj'.2 k).1 _
           _≤r:=by
             calc _=r^(d-1)*r:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
                  _≤1*r:=mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1.le) hr
                  _=_:=one_mul _
    have hRight:=actual_moving_chart_eval l hT Td.continuousOn hr1 (hNorm k) hRBound (hlam.mul ((hv k).1.pow d))
    exact tendsto_nhds_unique hLeft (hRight.congr' (hOrbit.mono fun _ hj=>(hj.2 k).2.symm))
  have hIter:∀k:ℕ,P^[k] 0=F (v k):=by
    intro k
    induction k with
    | zero=>simp [hv0,hF0]
    | succ k ih=>
      rw [iterate_succ_apply',ih,hEq]
      change T (lam*(C₁.ψ (F (v k)))^d)=T (lam*(v k)^d)
      rw [←hC₁,C₁.right _ (hvD k)]
  have hFill:0∈fill L:=fun k=>by rw [hIter];exact mem_image_of_mem _ (hvD k)
  refine ⟨P,L,hFill,?_,?_,hlam,?_,?_⟩
  · change TendstoLocallyUniformlyOn f C₁.φ l D;rw [hC₁];exact hF
  · change TendstoLocallyUniformlyOn g C₂.φ l D;rw [hC₂];exact hT
  · change (deriv C₁.φ 0)^d=lam*deriv C₂.φ 0;rw [hC₁,hC₂];exact hDj
  · intro z hz
    change z∈C₁.φ '' D
    rw [hC₁]
    exact fill_sub_source L hz

end GeneralMultibrot.ActualPrimitiveFramedLimits
