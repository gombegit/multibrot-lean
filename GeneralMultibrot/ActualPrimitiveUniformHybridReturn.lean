/- A single actual uniform hybrid straightening bound across
all physical primitive returns with true two-sided inner height
bounds and a true outer gap. Period, parameter, physical scale
are unrestricted. An actual fixed model Green collar is included
in the local physical source, not just an abstract annulus. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformAnalyticSew
public import GeneralMultibrot.ActualPrimitiveUniformFrameScale
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPrimitiveUniformFrameScale GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualPrimitiveUniformAnalyticSew GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveUniformHybridReturn
set_option maxHeartbeats 3600000

/-- Degree-general true uniform local hybrid return models.
The genuine source W is an actual Riemann subdisk of U containing
the same little fill, with a positive Green collar of the model
entirely inside the image. The principal QC factor is uniformly
bounded independently of the absolute return period. -/
theorem actual_uniform_primitive_hybrid_return {d:ℕ}(hd:2≤d)
    {m H η ξ:ℝ}(hm:0<m)(hH:m≤H)(hη:0<η)(hξ:0<ξ):
    ∃Δ:ℝ,1≤Δ∧∀{p:ℕ}{c:ℂ}(hp:0<p)(R:MarkedReturnData d p c)
      (hK:IsPreconnected (littleFill R.L))
      (A₁:RingCoordinates R.L.U (littleFill R.L))(A₂:RingCoordinates R.L.V (littleFill R.L))
      (A₃:RingCoordinates R.L.V (closure R.L.U)),
      m≤A₁.h→A₁.h≤H→m≤A₂.h→A₂.h≤H→η≤A₃.h→
      ∃a:ℂ,a∈multibrotSet d∧∃W:Set ℂ,IsOpen W∧littleFill R.L⊆W∧W⊆R.L.U∧
      ∃D₂:DiskCoordinates R.L.V ((criticalIter d c)^[p] 0),
      ∃E S:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,∃α:ℂ,
        NoWanderingDomains.IsQCAnalytic E b∧b.K≤Δ∧α≠0∧
        (∀w:ℂ,S w=α*(E w-E (D₂.ψ 0)))∧
        (∀z∈littleFill R.L,b.μ (D₂.ψ z)=0)∧
        ((S∘D₂.ψ) '' littleFill R.L=filledJuliaSet d a)∧
        (S∘D₂.ψ) 0=0∧
        (∀z∈W,(S∘D₂.ψ) ((criticalIter d c)^[p] z)=criticalIter d a ((S∘D₂.ψ) z))∧
        {w|greenPotential d a w<ξ}⊆(S∘D₂.ψ) '' W:=by
  obtain ⟨B,C,hB,hC,hAll⟩:=actual_two_chart_radii hm hH
  let ρ₀:=1-Real.exp (-(2*Real.pi*(η⁻¹+1)+1))
  have hρ₀:0≤ρ₀:=by
    dsimp [ρ₀]
    have h:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity:0≤2*Real.pi*(η⁻¹+1)+1))
    linarith
  have hρ₀1:ρ₀<1:=by dsimp [ρ₀];linarith [Real.exp_pos (-(2*Real.pi*(η⁻¹+1)+1))]
  have hCont:Continuous (fun s:ℝ=>s^d):=by fun_prop
  have hNearS:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),ρ₀<s^d:=
    (hCont.continuousAt.eventually (Ioi_mem_nhds (show ρ₀<(1:ℝ)^d by simpa using hρ₀1))).filter_mono nhdsWithin_le_nhds
  have hRad:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨s,hs,hsPow⟩:=(hRad.and hNearS).exists
  let ρ:=(ρ₀+s^d)/2
  have hρ:ρ₀<ρ:=by dsimp [ρ];linarith
  have hρs:ρ<s^d:=by dsimp [ρ];linarith
  let r:ℝ:=(1/s+1)/2
  have hr:1<r:=by
    have h:1<1/s:=(lt_div_iff₀ hs.1).2 (by simpa only [one_mul] using hs.2)
    dsimp [r];linarith
  have hsr:s*r<1:=by
    dsimp [r];rw [show s*((1/s+1)/2)=(1+s)/2 by field_simp [hs.1.ne'] <;> ring]
    linarith [hs.2]
  let M:=(1+ρ₀)/(1-ρ₀)^3
  have hM:0<M:=by
    dsimp [M];exact div_pos (by linarith) (pow_pos (sub_pos.2 hρ₀1) _)
  have hBpos:0<B:=by linarith
  let δ:=s/(M*B)
  have hδ:0<δ:=div_pos hs.1 (mul_pos hM hBpos)
  obtain ⟨Δ,hΔ,hSew⟩:=actual_uniform_analytic_sew hd hξ hs hr hρ₀ hρ hρs hδ
  refine ⟨Δ,hΔ,?_⟩
  intro p c hp R hK A₁ A₂ A₃ h1 h1' h2 h2' h3
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let K:=littleFill R.L
  have hKU:K⊆R.L.U:=littleFill_subset_U R.L
  have hKV:K⊆R.L.V:=hKU.trans (subset_closure.trans R.L.closureIn)
  have hF0:F 0∈K:=littleFill_return_invariant R.L R.zero
  obtain ⟨D₁,D₂,ω,hω,hPow⟩:=actual_little_return_disk_power hd hp R.L R.component R.connected R.bounded R.full R.skip R.zero
  obtain ⟨_,hRat,_,_⟩:=hAll R.L.Uopen R.L.Vopen (R.L.compactClosure.isBounded.subset subset_closure) R.bounded
    (littleFill_isCompact R.L) hK hKU hKV R.zero hF0 A₁ A₂ D₁ D₂ h1 h1' h2 h2'
  have hC: IsPreconnected (closure R.L.U):=by rw [R.component];exact isPreconnected_connectedComponentIn.closure
  have hBound:∀z∈closure R.L.U,‖D₂.ψ z‖≤ρ₀:=actual_disk_target_cutoff_from_ring_height R.L.Vopen R.bounded R.L.compactClosure
    hC R.L.closureIn (subset_closure (hKU hF0)) A₃ D₂ hη h3
  let q:ℂ→ℂ:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
  have hsMap:MapsTo (fun w:ℂ=>(s:ℂ)*w) (ball 0 r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs.1).trans hsr
  have hqd:DifferentiableOn ℂ q (ball 0 r):=D₂.ψd.comp
    (D₁.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hsMap)
    (fun w hw=>R.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hw))))
  have hqi:InjOn q (ball 0 r):=by
    intro x hx y hy he
    apply mul_left_cancel₀ (show (s:ℂ)≠0 by exact_mod_cast hs.1.ne')
    apply D₁.φb.injOn (hsMap hx) (hsMap hy)
    exact D₂.ψb.injOn (R.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hx))))
      (R.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hy)))) he
  have hqBound:∀z∈ball (0:ℂ) r,‖q z‖≤ρ₀:=fun z hz=>hBound _ (subset_closure (D₁.φb.mapsTo (hsMap hz)))
  have h0V:(0:ℂ)∈R.L.V:=hKV R.zero
  have hPoint:D₂.ψ 0∈ball (0:ℂ) 1:=D₂.ψb.mapsTo h0V
  have hD1:0<‖deriv D₁.φ 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
    D₁.φd D₁.φb.injOn (mem_ball_self one_pos))
  have hN:‖D₂.ψ 0‖≤ρ₀:=hBound _ (subset_closure (hKU R.zero))
  have hDist:‖deriv D₂.φ (D₂.ψ 0)‖≤M*‖deriv D₂.φ 0‖:=by
    have hT:= (UnboundedKoebeGrowth.distortion D₂.φd D₂.φb.injOn (mem_ball_zero_iff.1 hPoint)).1
    refine hT.trans ?_
    dsimp [M]
    rw [div_mul_eq_mul_div,mul_comm (1+ρ₀)]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (show 1+‖D₂.ψ 0‖≤1+ρ₀ by linarith) (norm_nonneg _))
      (pow_pos (sub_pos.2 hρ₀1) _)
    exact pow_le_pow_left₀ (sub_nonneg.2 hρ₀1.le) (by linarith) _
  have hDcomp:deriv D₂.φ (D₂.ψ 0)*deriv D₂.ψ 0=1:=by
    have he:=((D₂.φd.differentiableAt (isOpen_ball.mem_nhds hPoint)).hasDerivAt.comp 0
      (D₂.ψd.differentiableAt (R.L.Vopen.mem_nhds h0V)).hasDerivAt)
    have hId:(D₂.φ ∘ D₂.ψ)=ᶠ[𝓝 (0:ℂ)]id:=Filter.eventually_of_mem (R.L.Vopen.mem_nhds h0V) D₂.left
    exact (he.congr_of_eventuallyEq hId.symm).unique (hasDerivAt_id 0)
  have hdq:deriv q 0=deriv D₂.ψ 0*(deriv D₁.φ 0*(s:ℂ)):=by
    let h:ℂ→ℂ:=fun w=>(s:ℂ)*w
    have h0:h 0=0:=by simp [h]
    have hhd:HasDerivAt h (s:ℂ) 0:=by simpa [h] using (hasDerivAt_id' (0:ℂ)).const_mul (s:ℂ)
    have hφ:HasDerivAt D₁.φ (deriv D₁.φ 0) (h 0):=by
      rw [h0]
      exact (D₁.φd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have h1:=hφ.comp 0 hhd
    have hC:(D₁.φ∘h) 0=0:=by simp [h,D₁.φ0]
    have hψ:HasDerivAt D₂.ψ (deriv D₂.ψ 0) ((D₁.φ∘h) 0):=by
      rw [hC]
      exact (D₂.ψd.differentiableAt (R.L.Vopen.mem_nhds h0V)).hasDerivAt
    exact (hψ.comp 0 h1).deriv
  have hNormEq:‖deriv q 0‖*‖deriv D₂.φ (D₂.ψ 0)‖=s*‖deriv D₁.φ 0‖:=by
    have he:=congrArg norm hDcomp
    rw [norm_mul,norm_one] at he
    rw [hdq,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    calc _=s*‖deriv D₁.φ 0‖*(‖deriv D₂.φ (D₂.ψ 0)‖*‖deriv D₂.ψ 0‖):=by ring
         _=_:=by rw [he,mul_one]
  have hqLower:δ≤‖deriv q 0‖:=by
    have hh: s*‖deriv D₁.φ 0‖≤‖deriv q 0‖*(M*(B*‖deriv D₁.φ 0‖)):=by
      rw [←hNormEq]
      exact mul_le_mul_of_nonneg_left (hDist.trans (mul_le_mul_of_nonneg_left hRat hM.le)) (norm_nonneg _)
    have he:s≤‖deriv q 0‖*(M*B):=by
      apply le_of_mul_le_mul_right _ hD1
      exact hh.trans_eq (by ring)
    exact (div_le_iff₀ (mul_pos hM hBpos)).2 he
  obtain ⟨Q,E,S,b,a,α,hE,hb,hα,hS,hS0,hQin,hConj,hBstay,hGreen⟩:=
    hSew q hqd hqi hqBound hqLower ω hω
  let W:=D₁.φ '' ball (0:ℂ) s
  let J:=S∘D₂.ψ
  have hWU:W⊆R.L.U:=image_subset_iff.mpr fun z hz=>D₁.φb.mapsTo (ball_subset_ball hs.2.le hz)
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (D₁.φd.mono (ball_subset_ball hs.2.le)) (D₁.φb.injOn.mono (ball_subset_ball hs.2.le))
  have hBasic:∀z∈R.L.U,F z∈R.L.U→z∈W:=by
    intro z hz hzF
    obtain ⟨u,hu,rfl⟩:=D₁.φb.surjOn hz
    have hT:‖D₂.ψ (F (D₁.φ u))‖<s^d:=(hBound _ (subset_closure hzF)).trans_lt hsPow
    change ‖D₂.ψ ((criticalIter d c)^[p] (D₁.φ u))‖<s^d at hT
    rw [hPow u hu,norm_mul,hω,one_mul,norm_pow] at hT
    have huS:‖u‖<s:=by
      by_contra! h;exact (not_lt_of_ge (pow_le_pow_left₀ hs.1.le h d)) hT
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 huS)
  have hKW:K⊆W:=fun z hz=>hBasic z (hKU hz) (hKU (littleFill_return_invariant R.L hz))
  have hImg:q '' ball (0:ℂ) 1=D₂.ψ '' W:=by
    ext w;constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨D₁.φ ((s:ℂ)*u),⟨(s:ℂ)*u,?_,rfl⟩,rfl⟩
      rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.1.le]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hu) hs.1
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨u/(s:ℂ),?_,?_⟩
      · rw [mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hs.1.le,div_lt_one hs.1]
        exact mem_ball_zero_iff.1 hu
      · change D₂.ψ (D₁.φ ((s:ℂ)*(u/(s:ℂ))))=D₂.ψ (D₁.φ u)
        rw [mul_comm (s:ℂ) _,div_mul_cancel₀ _ (by exact_mod_cast hs.1.ne')]
  have hMatch:∀z∈W,qcPower d Q (D₂.ψ z)=D₂.ψ (F z):=by
    rintro _ ⟨u,hu,rfl⟩
    let v:=u/(s:ℂ)
    have hv:v∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,show ‖v‖=‖u‖/s by simp [v,abs_of_pos hs.1],div_lt_one hs.1]
      exact mem_ball_zero_iff.1 hu
    have hsv:(s:ℂ)*v=u:=by dsimp [v];field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.1.ne']
    have he:q v=D₂.ψ (D₁.φ u):=by change D₂.ψ (D₁.φ ((s:ℂ)*v))=_;rw [hsv]
    rw [←he,hQin v (ball_subset_closedBall hv),hsv]
    exact (hPow _ (ball_subset_ball hs.2.le hu)).symm
  have hJconj:∀z∈W,J (F z)=criticalIter d a (J z):=fun z hz=>by
    change S (D₂.ψ (F z))=criticalIter d a (S (D₂.ψ z))
    rw [←hMatch z hz,hConj]
  have hJinj:InjOn J R.L.V:=S.injective.comp_injOn D₂.ψb.injOn
  have hJImg:{w|greenPotential d a w<ξ}⊆J '' W:=by rw [hImg] at hGreen;simpa only [J,image_comp] using hGreen
  have hModelIn:filledJuliaSet d a⊆J '' W:=fun z hz=>hJImg (by
    change greenPotential d a z<ξ;rw [greenPotential_zero_of_mem_filled hd hz];exact hξ)
  have hIter(z:ℂ)(hz:z∈K)(k:ℕ):(criticalIter d a)^[k] (J z)=J (F^[k] z):=by
    induction k with
    |zero=>rfl
    |succ k ih=>rw [iterate_succ_apply',ih,iterate_succ_apply',hJconj _ (hKW (by
        exact fun j=>by rw [←iterate_add_apply];exact hz (j+k)))]
  have hKImg:J ''K=filledJuliaSet d a:=by
    ext y;constructor
    · rintro ⟨z,hz,rfl⟩
      have hJc:ContinuousOn J R.L.V:=S.continuous.comp_continuousOn D₂.ψd.continuousOn
      have hBd:IsBounded (J ''K):=((littleFill_isCompact R.L).image_of_continuousOn (hJc.mono hKV)).isBounded
      apply hBd.subset
      rintro _ ⟨k,rfl⟩
      change (criticalIter d a)^[k] (J z)∈J '' K
      rw [hIter z hz k]
      exact mem_image_of_mem _ (by exact fun j=>by rw [←iterate_add_apply];exact hz (j+k))
    · intro hy
      obtain ⟨z,hz,he⟩:=hModelIn hy
      have hWit(k:ℕ):(criticalIter d a)^[k] y∈filledJuliaSet d a:=by
        rw [mem_filledJuliaSet_iff_green hd,greenPotential_iterate d hd,greenPotential_zero_of_mem_filled hd hy,mul_zero]
      have hProp:∀k:ℕ,F^[k] z∈W∧J (F^[k] z)=(criticalIter d a)^[k] y:=by
        intro k;induction k with
        |zero=>exact ⟨hz,he⟩
        |succ k ih=>
          have hFV:F (F^[k] z)∈R.L.V:=R.L.maps (hWU ih.1)
          have hRel:J (F (F^[k] z))=(criticalIter d a)^[k+1] y:=by rw [hJconj _ ih.1,ih.2,iterate_succ_apply']
          obtain ⟨u,hu,heU⟩:=hModelIn (hWit (k+1))
          have hp:F (F^[k] z)=u:=hJinj hFV (R.L.closureIn (subset_closure (hWU hu))) (hRel.trans heU.symm)
          rw [iterate_succ_apply']
          exact ⟨hp.symm ▸ hu,hRel⟩
      exact ⟨z,fun k=>hWU (hProp k).1,he⟩
  have hJ0:J 0=0:=by
    change S (D₂.ψ 0)=0
    have hq0:q 0=D₂.ψ 0:=by simp [q,D₁.φ0]
    simpa only [hq0] using hS0
  have ha:a∈multibrotSet d:=by
    rw [mem_multibrotSet_iff_zero_mem_filled,←hKImg,←hJ0]
    exact mem_image_of_mem _ R.zero
  have hS':∀w:ℂ,S w=α*(E w-E (D₂.ψ 0)):=by
    have hq0:q 0=D₂.ψ 0:=by simp [q,D₁.φ0]
    simpa [hq0] using hS
  have hStay:∀z∈K,b.μ (D₂.ψ z)=0:=by
    intro z hz
    apply hBstay
    intro k
    have he:∀n:ℕ,(qcPower d Q)^[n] (D₂.ψ z)=D₂.ψ (F^[n] z):=by
      intro n;induction n with
      |zero=>rfl
      |succ n ih=>rw [iterate_succ_apply',ih,hMatch _ (hKW (by exact fun j=>by rw [←iterate_add_apply];exact hz (j+n))),iterate_succ_apply']
    rw [he,hImg]
    exact mem_image_of_mem _ (hKW (by exact fun j=>by rw [←iterate_add_apply];exact hz (j+k)))
  exact ⟨a,ha,W,hWo,hKW,hWU,D₂,E,S,b,α,hE,hb,hα,hS',hStay,hKImg,hJ0,hJconj,hJImg⟩

end GeneralMultibrot.ActualPrimitiveUniformHybridReturn
