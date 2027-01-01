/-
Global fixed-period same-Linked-component limit connector for the
primitive size proof (Jaswal, DOI 10.5281/zenodo.25428419, Lemma 4.2).
The limiting Frame is the literal normalized original iterate,
obtained by compact normal-family extraction. The output is an
actual phase-disjoint original marked return with the same linked
center, without a preassigned Weak chart at its limiting parameter.
-/
module
public import GeneralMultibrot.ActualPrimitiveGlobalFrameLinkedLimit
public import GeneralMultibrot.ActualPrimitiveFramedLimits
public import GeneralMultibrot.ActualPrimitiveCompactSubframe
public import GeneralMultibrot.ActualReturnAnalyticCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
open GeneralMultibrot.ActualPrimitiveGlobalFrameReturn
open GeneralMultibrot.ActualPrimitiveGlobalFrameLinkedLimit
open GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualPrimitiveCompactSubframe
open GeneralMultibrot.ActualReturnAnalyticCollars
open GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveGlobalFrameLimitGraph
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_global_linked_limit_frame_recovers_original
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}(hd:2≤d)(hp:0<p)
    {a c₀:ℂ}{c:ι→ℂ}(hc:Tendsto c l (𝓝 c₀))
    (A:ℂ→ℂ)(hA:Continuous A)(hA₀:A c₀≠0)
    (R:∀j,MarkedReturnData d p (c j))
    (hLinked:∀j V,IsOpen V→littleFill (R j).L⊆V→Linked d p (c j) V a)
    {u v:ι→ℂ→ℂ}
    (hvd:∀j,DifferentiableOn ℂ (v j) (ball (0:ℂ) 1))
    (hvi:∀j,InjOn (v j) (ball (0:ℂ) 1))
    (hPhase:∀ᶠ j in l,∀i,0 < i → i<p→
      Disjoint (phase d i (c j) (A (c j)) '' (u j '' ball (0:ℂ) 1))
        (v j '' ball (0:ℂ) 1))
    (L:Frame d (phase d p c₀ (A c₀)))
    (hu:TendstoLocallyUniformlyOn u L.source.φ l (ball (0:ℂ) 1))
    (hv:TendstoLocallyUniformlyOn v L.target.φ l (ball (0:ℂ) 1))
    (h0:(0:ℂ)∈fill L)
    {r₀:ℝ}(hr₀:0≤r₀)(hr₀1:r₀<1)
    (hCore:fill L⊆L.source.φ ''closedBall (0:ℂ) r₀)
    (hUpper:∀Q:Set ℂ,IsOpen Q→fill L⊆Q→
      ∀ᶠ j in l,(fun z:ℂ=>A (c j)*z) ''littleFill (R j).L⊆Q):
    ∃R₀:MarkedReturnData d p c₀,
      (fun z:ℂ=>A c₀*z) ''littleFill R₀.L=fill L∧
      c₀∈multibrotSet d∧
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c₀)^[i] ''littleFill R₀.L)
        ((criticalIter d c₀)^[j] ''littleFill R₀.L))∧
      (∀V:Set ℂ,IsOpen V→littleFill R₀.L⊆V→Linked d p c₀ V a):=by
  let α:=A c₀
  have hα : α ≠ 0 := hA₀
  let P:=phase d p c₀ α
  let F:ℂ→ℂ:=(criticalIter d c₀)^[p]
  let f:ℂ→ℂ:=fun z=>L.source.φ z/α
  let g:ℂ→ℂ:=fun z=>L.target.φ z/α
  let K:Set ℂ:=(fun z:ℂ=>z/α) ''fill L
  let V:=g ''ball (0:ℂ) 1
  have hfd:DifferentiableOn ℂ f (ball (0:ℂ) 1):=L.source.φd.div_const α
  have hgd:DifferentiableOn ℂ g (ball (0:ℂ) 1):=L.target.φd.div_const α
  have hfi:InjOn f (ball (0:ℂ) 1):=by
    intro x hx y hy he
    apply L.source.φb.injOn hx hy
    exact (div_left_inj₀ hA₀).1 he
  have hgi:InjOn g (ball (0:ℂ) 1):=by
    intro x hx y hy he
    apply L.target.φb.injOn hx hy
    exact (div_left_inj₀ hA₀).1 he
  have hf0:f 0=0:=by simp only [f,L.source.φ0,zero_div]
  have hg0:g 0=orbitPoint d c₀ 0 p:=by
    dsimp[g]
    rw[L.target.φ0]
    change (α*orbitPoint d c₀ (0/α) p)/α=_
    rw[zero_div]
    exact mul_div_cancel_left₀ _ hα
  let T:DiskCoordinates V (orbitPoint d c₀ 0 p):=
    frameDiskCoordinates hgd hgi hg0
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hgd hgi
  have hMap:MapsTo f (ball (0:ℂ) 1) V:=by
    intro w hw
    have hIn:L.source.φ w∈L.V:=L.strict (subset_closure (L.source.φb.mapsTo hw))
    obtain ⟨v,hv,he⟩:=L.target.φb.surjOn hIn
    exact ⟨v,hv,by dsimp[f,g];rw[he]⟩
  have hPow:∀w∈ball (0:ℂ) 1,orbitPoint d c₀ (f w) p=T.φ (L.ω*w^d):=by
    intro w hw
    have h:=L.power w hw
    change α*orbitPoint d c₀ (L.source.φ w/α) p=L.target.φ (L.ω*w^d) at h
    change orbitPoint d c₀ (L.source.φ w/α) p=L.target.φ (L.ω*w^d)/α
    exact (eq_div_iff hA₀).2 (by simpa only[mul_comm] using h)
  have hSource:(fun z:ℂ=>α*z) '' (f ''ball (0:ℂ) 1)=L.source.φ ''ball (0:ℂ) 1:=by
    rw[image_image]
    apply image_congr
    intro w hw
    dsimp[f,Function.comp_apply]
    field_simp
  have hTarget:(fun z:ℂ=>α*z) '' V=L.target.φ ''ball (0:ℂ) 1:=by
    dsimp only[V]
    rw[image_image]
    apply image_congr
    intro w hw
    dsimp[g,Function.comp_apply]
    field_simp
  have hPhaseN:=actual_normalized_primitive_phase_limit hc (hA.continuousAt.tendsto.comp hc)
    hA₀ hu hv hvd hvi L.target.φd L.target.φb.injOn hPhase
  have hPhaseP:∀i,0 < i → i<p→Disjoint ((criticalIter d c₀)^[i] '' (f ''ball (0:ℂ) 1)) V:=by
    intro i hi hip
    apply actual_phase_disjoint_of_normalized hA₀
    rw[hSource,hTarget]
    exact hPhaseN i hi hip
  have hKpush:(fun z:ℂ=>α*z) ''K=fill L:=by
    dsimp[K]
    rw[image_image]
    have he:(fun z:ℂ=>α*(z/α))=id:=by
      funext z;dsimp;field_simp
    rw[show (fun z:ℂ=>α*(z/α))=id from he,image_id]
  have hK0:(0:ℂ)∈K:=⟨0,h0,zero_div _⟩
  have hIter:∀n:ℕ,∀z:ℂ,P^[n] (α*z)=α*F^[n] z:=by
    intro n
    induction n with
    | zero=>intro z;simp
    | succ n ih=>
      intro z;rw[iterate_succ_apply',iterate_succ_apply',ih]
      change α*F ((α*F^[n] z)/α)=α*F (F^[n] z)
      rw[show (α*F^[n] z)/α=F^[n] z by field_simp]
  have hKfill:K={z:ℂ|∀j:ℕ,F^[j] z∈f ''ball (0:ℂ) 1}:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩ j
      have hEq:w=α*(w/α):=by field_simp
      have hW:=hw j
      change P^[j] w∈L.U at hW
      rw[hEq,hIter] at hW
      obtain ⟨t,ht,he⟩:=L.source.φb.surjOn hW
      exact ⟨t,ht,(div_eq_iff hA₀).2 (by simpa only[mul_comm] using he)⟩
    · intro hz
      refine ⟨α*z,?_,by field_simp⟩
      intro j
      change P^[j] (α*z)∈L.U
      rw[hIter]
      obtain ⟨w,hw,he⟩:=hz j
      rw[←he]
      have hEq:α*f w=L.source.φ w:=by dsimp[f];field_simp
      rw[hEq]
      exact L.source.φb.mapsTo hw
  have hKR:K⊆f ''closedBall (0:ℂ) r₀:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩:=hCore hz
    exact ⟨w,hw,rfl⟩
  have h0U:(0:ℂ)∈L.U:=fill_sub_source L h0
  obtain ⟨z,hz,hMax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (L.target.ψd.continuousOn.norm.mono L.strict)
  have hz1:‖L.target.ψ z‖<1:=
    mem_ball_zero_iff.1 (L.target.ψb.mapsTo (L.strict hz))
  let ρ:ℝ:=(‖L.target.ψ z‖+1)/2
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρ1:ρ<1:=by dsimp[ρ];linarith
  have hInner:∀w∈ball (0:ℂ) 1,‖T.ψ (f w)‖<ρ:=by
    intro w hw
    have hIn:L.source.φ w∈L.V:=L.strict (subset_closure (L.source.φb.mapsTo hw))
    have ht:=L.target.ψb.mapsTo hIn
    have hEq:T.ψ (f w)=L.target.ψ (L.source.φ w):=by
      rw[←T.right (L.target.ψ (L.source.φ w)) ht]
      congr 1
      change L.source.φ w/α=L.target.φ (L.target.ψ (L.source.φ w))/α
      rw[L.target.left _ hIn]
    rw[hEq]
    exact (hMax (subset_closure (L.source.φb.mapsTo hw))).trans_lt (by dsimp[ρ];linarith)
  have hPowC:Continuous (fun t:ℝ=>t^d):=by fun_prop
  have hNear:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),ρ<s^d:=
    (hPowC.continuousAt.eventually (Ioi_mem_nhds (show ρ<(1:ℝ)^d by simpa using hρ1))).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo r₀ 1 := Ioo_mem_nhdsLT hr₀1
  obtain ⟨s,hs,hρs⟩:=(hI.and hNear).exists
  have hs0:0<s:=hr₀.trans_lt hs.1
  obtain ⟨R₀,hFill,hRV,hSourceReturn,hM,hDis⟩:=actual_global_frame_gives_marked_primitive_return hd hp
    hVo T hfd hfi hf0 hMap hρ hs0 hs.2 hρs hr₀ hs.1 hInner L.phase hPow hPhaseP hKfill hK0 hKR
  have hScaleFill:(fun z:ℂ=>A c₀*z) ''littleFill R₀.L=fill L:=by rw[hFill];exact hKpush
  let t:ℝ:=(ρ+s^d)/2
  have ht:0<t:=by dsimp[t];positivity
  have hts:t<s^d:=by dsimp[t];linarith
  have ht1:t<1:=hts.trans (pow_lt_one₀ hs0.le hs.2 (by omega:d≠0))
  let Q:=L.target.φ ''ball (0:ℂ) t
  obtain ⟨hQo,hQc,hQcomp,hQcl,hQsub,hQfr,hQJ,hQd⟩:=
    actual_analytic_subdisk L.target ⟨ht,ht1⟩
  let q:ℂ→ℂ:=fun z=>L.target.φ ((t:ℂ)*z)
  have htm:MapsTo (fun z:ℂ=>(t:ℂ)*z) (ball (0:ℂ) 1) (ball (0:ℂ) 1):=by
    intro w hw
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) ht).trans (by simpa using ht1)
  have hqd:DifferentiableOn ℂ q (ball (0:ℂ) 1):=
    L.target.φd.comp (show DifferentiableOn ℂ (fun z:ℂ=>(t:ℂ)*z) (ball (0:ℂ) 1) by fun_prop) htm
  have hti:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have hqi:InjOn q (ball (0:ℂ) 1):=fun z hz w hw he=>
    mul_left_cancel₀ hti (L.target.φb.injOn (htm hz) (htm hw) he)
  have hQimg:q ''ball (0:ℂ) 1=Q:=by
    change (L.target.φ ∘ (fun z:ℂ=>(t:ℂ)*z)) ''ball (0:ℂ) 1=_
    rw[Set.image_comp,actual_scaled_subdisk_image ht]
  let J:ℂ≃ₜ↥Q:=Homeomorph.unitBall.trans
    (hqd.toHomeomorphOfBijOn isOpen_ball (hQimg ▸ hqi.bijOn_image))
  have hKQ:(fun z:ℂ=>A c₀*z) ''littleFill R₀.L⊆Q:=by
    rw[hScaleFill]
    intro x hx
    have hIn:=fill_sub_source L hx
    have hVx:=L.strict (subset_closure hIn)
    have hzρ:‖L.target.ψ z‖<ρ:=by dsimp[ρ];linarith
    have hρt:ρ<t:=by dsimp[t];linarith
    exact ⟨L.target.ψ x,mem_ball_zero_iff.2 ((hMax (subset_closure hIn)).trans_lt
      (hzρ.trans hρt)),L.target.left _ hVx⟩
  have hQroom:closure Q⊆(fun z:ℂ=>A c₀*z) ''R₀.L.V:=by
    rw[hQcl,hRV]
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨T.φ w,mem_image_of_mem _ (closedBall_subset_ball hts hw),?_⟩
    change α*(L.target.φ w/α)=L.target.φ w
    field_simp
  have hPhaseR:∀i,0 < i → i<p→Disjoint ((criticalIter d c₀)^[i] ''R₀.L.U) R₀.L.V:=by
    intro i hi hip
    apply (hPhaseP i hi hip).mono (image_mono hSourceReturn)
    rw[hRV]
    rintro _ ⟨w,hw,rfl⟩
    exact T.φb.mapsTo (ball_subset_ball (pow_le_one₀ hs0.le hs.2.le) hw)
  refine ⟨R₀,hScaleFill,hM,hDis,?_⟩
  exact actual_global_frame_linked_every_neighborhood_of_limit hd hp hc A hA hA₀ R R₀
    hLinked hPhaseR (fun Q' hQ' hK' => hUpper Q' hQ' (hScaleFill ▸ hK')) hQo J hKQ hQroom

end GeneralMultibrot.ActualPrimitiveGlobalFrameLimitGraph
