/- Uniform whole-plane globalization of a compact physical disk
chart and of the actual primitive hybrid chart. Constants are
independent of period, parameter and physical complex scale.
This gives a global QC map whose actual local conjugacy and
model Green collar remain entirely inside the true central source. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformDiskTube
public import GeneralMultibrot.ActualPrimitiveUniformHybridReturn
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualPrimitiveUniformDiskTube GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.UnboundedKoebeGrowth
open GeneralMultibrot.ActualPrimitiveUniformHybridReturn GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
namespace GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart
set_option maxHeartbeats 2800000

/-- Affine normalization and actual Koebe growth give a single
global QC extension bound on every fixed compact subdisk of
every true physical Riemann disk coordinate. -/
theorem actual_uniform_disk_globalization {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    ∃Δ≥1,∀{U:Set ℂ}{a:ℂ}(D:DiskCoordinates U a),
      ∃P:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic P β∧β.K≤Δ∧∀z∈closedBall (0:ℂ) t,P z=D.φ z:=by
  let r:ℝ:=(1/t+1)/2
  have hr:1<r:=by dsimp [r];linarith [(one_lt_div₀ ht.1).2 (by simpa using ht.2)]
  let ρ:=t*r
  have hρ:0<ρ:=mul_pos ht.1 (by linarith)
  have hρ1:ρ<1:=by
    dsimp [ρ,r]
    rw [show t*((1/t+1)/2)=(1+t)/2 by field_simp [ht.1.ne'] <;> ring]
    linarith [ht.2]
  let B:=ρ/(1-ρ)^2
  have hB:0<B:=div_pos hρ (pow_pos (sub_pos.2 hρ1) _)
  obtain ⟨Δ,hΔ,hTube⟩:=actual_uniform_disk_tube_family hr hB.le (show B<B+2 by linarith)
    (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<B+2 by linarith) ht.1
  refine ⟨Δ,hΔ,?_⟩
  intro U a D
  let A:=deriv D.φ 0
  have hA:A≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn (mem_ball_self one_pos)
  let m:ℂ→ℂ:=fun z=>(D.φ ((t:ℂ)*z)-a)/A
  have htmap:MapsTo (fun z:ℂ=>(t:ℂ)*z) (ball 0 r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) ht.1).trans hρ1
  have hmd:DifferentiableOn ℂ m (ball 0 r):=(D.φd.comp ((differentiableOn_const (t:ℂ)).mul differentiableOn_id) htmap |>.sub_const a).div_const A
  have hmi:InjOn m (ball 0 r):=by
    intro z hz w hw he
    simp only [m] at he
    have he':D.φ ((t:ℂ)*z)=D.φ ((t:ℂ)*w):=by
      have hh:=congrArg (fun v:ℂ=>v*A+a) he
      simpa only [div_mul_cancel₀ _ hA,sub_add_cancel] using hh
    exact mul_left_cancel₀ (by exact_mod_cast ht.1.ne') (D.φb.injOn (htmap hz) (htmap hw) he')
  have hmBound:∀z∈ball (0:ℂ) r,‖m z‖≤B:=by
    intro z hz
    let u:ℂ:=(t:ℂ)*z
    have hu:‖u‖<ρ:=by dsimp [u,ρ];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
                           ;exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) ht.1
    have h:=UnboundedKoebeGrowth.growth D.φd D.φb.injOn (hu.trans hρ1)
    rw [D.φ0] at h
    rw [show ‖m z‖=‖D.φ u-a‖/‖A‖ by simp [m,u,norm_div]]
    apply (div_le_iff₀ (norm_pos_iff.2 hA)).2
    calc _≤‖A‖*‖u‖/(1-‖u‖)^2:=h
         _≤‖A‖*ρ/(1-ρ)^2:=div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)) (pow_pos (sub_pos.2 hρ1) _)
            (pow_le_pow_left₀ (sub_nonneg.2 hρ1.le) (by linarith) _)
         _=B*‖A‖:=by dsimp [B];ring
  have hmDer:‖deriv m 0‖=t:=by
    have htD:HasDerivAt (fun z:ℂ=>(t:ℂ)*z) (t:ℂ) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)
    have hφ:HasDerivAt D.φ A ((fun z:ℂ=>(t:ℂ)*z) 0):=by
      simp only [mul_zero]
      exact (D.φd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hM:HasDerivAt m (t:ℂ) 0:=by
      have hh:=((hφ.comp 0 htD).sub_const a).div_const A
      convert hh using 1
      · rfl
      · field_simp [hA]
    rw [hM.deriv,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
  obtain ⟨Ω,β,hΩ,hK,hNear,_⟩:=hTube m hmd hmi hmBound (by rw [hmDer])
  obtain ⟨bT,hT,hTK⟩:=actual_affine_K_one (show (t:ℂ)⁻¹≠0 by exact inv_ne_zero (by exact_mod_cast ht.1.ne')) 0
  obtain ⟨bA,hAffine,hAK⟩:=actual_affine_K_one hA a
  obtain ⟨b1,h1,hK1⟩:=actual_qc_comp_bound hΩ hT
  obtain ⟨bP,hQ,hKP⟩:=actual_qc_comp_bound hAffine h1
  let Q:ℂ→ℂ:=fun z=>A*Ω (z/(t:ℂ))+a
  have hQ':NoWanderingDomains.IsQCAnalytic Q bP:=by
    convert hQ using 1
    funext z;simp [Q,Function.comp_def,div_eq_mul_inv,mul_comm]
  let P:=hQ'.1.1.homeomorph Q
  have hP:(⇑P:ℂ→ℂ)=Q:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hPQ:NoWanderingDomains.IsQCAnalytic P bP:=by rwa [hP]
  have hBound:bP.K≤Δ:=by rw [hAK,one_mul] at hKP;rw [hTK,mul_one] at hK1;exact hKP.trans (hK1.trans hK)
  refine ⟨P,bP,hPQ,hBound,?_⟩
  intro z hz
  have hzn:‖z/(t:ℂ)‖≤1:=by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,div_le_one₀ ht.1];exact mem_closedBall_zero_iff.1 hz
  rw [hP]
  change A*Ω (z/(t:ℂ))+a=D.φ z
  rw [hNear _ hzn]
  simp only [Complex.ofReal_one,div_one]
  change A*((D.φ ((t:ℂ)*(z/(t:ℂ)))-a)/A)+a=_
  rw [mul_comm (t:ℂ) _,div_mul_cancel₀ _ (by exact_mod_cast ht.1.ne'),mul_comm A _,div_mul_cancel₀ _ hA,sub_add_cancel]

/-- Uniform global actual QC hybrid charts of physical primitive
returns, with literal same filled set and true local conjugacy.
A smaller fixed model Green collar lies inside the actual source
on which the global chart realizes the original dynamics. -/
theorem actual_uniform_global_primitive_hybrid {d:ℕ}(hd:2≤d)
    {m H η ξ:ℝ}(hm:0<m)(hH:m≤H)(hη:0<η)(hξ:0<ξ):
    ∃Δ≥1,∀{p:ℕ}{c:ℂ}(hp:0<p)(R:MarkedReturnData d p c)
      (hK:IsPreconnected (littleFill R.L))
      (A₁:RingCoordinates R.L.U (littleFill R.L))(A₂:RingCoordinates R.L.V (littleFill R.L))
      (A₃:RingCoordinates R.L.V (closure R.L.U)),
      m≤A₁.h→A₁.h≤H→m≤A₂.h→A₂.h≤H→η≤A₃.h→
      ∃a∈multibrotSet d,∃W:Set ℂ,IsOpen W∧littleFill R.L⊆W∧W⊆R.L.U∧
      ∃J:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''littleFill R.L=filledJuliaSet d a∧
        (∀z∈W,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))∧
        (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z)∧
        {w|greenPotential d a w<ξ/(d:ℝ)}⊆J ''W:=by
  let ρ:=1-Real.exp (-(2*Real.pi*(η⁻¹+1)+1))
  have hρ:0≤ρ:=by dsimp [ρ];have h:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity:0≤2*Real.pi*(η⁻¹+1)+1));linarith
  have hρ1:ρ<1:=by dsimp [ρ];linarith [Real.exp_pos (-(2*Real.pi*(η⁻¹+1)+1))]
  let t:ℝ:=(ρ+1)/2
  have ht:t∈Ioo (0:ℝ) 1:=by dsimp [t];constructor <;> linarith
  have hρt:ρ≤t:=by dsimp [t];linarith
  obtain ⟨D,hD,hGen⟩:=actual_uniform_disk_globalization ht
  obtain ⟨B,hB,hAll⟩:=actual_uniform_primitive_hybrid_return hd hm hH hη hξ
  refine ⟨B*D,by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)],?_⟩
  intro p c hp R hK A₁ A₂ A₃ h1 h1' h2 h2' h3
  obtain ⟨a,ha,W,hWo,hKW,hWU,C,E,S,b,α,hE,hb,hα,hS,hMu,hFill,hJ0,hConj,hG⟩:=
    hAll hp R hK A₁ A₂ A₃ h1 h1' h2 h2' h3
  obtain ⟨P,bP,hP,hPK,hEq⟩:=hGen C
  have hX:IsPreconnected (closure R.L.U):=by rw [R.component];exact isPreconnected_connectedComponentIn.closure
  have hBound:∀z∈closure R.L.U,‖C.ψ z‖≤ρ:=
    actual_disk_target_cutoff_from_ring_height R.L.Vopen R.bounded R.L.compactClosure hX R.L.closureIn
      (subset_closure (littleFill_subset_U _ (littleFill_return_invariant R.L R.zero))) A₃ C hη h3
  have hInv(z:ℂ)(hz:z∈R.L.U):P.symm z=C.ψ z:=by
    apply P.injective
    rw [P.apply_symm_apply,hEq _ (mem_closedBall_zero_iff.2 ((hBound z (subset_closure hz)).trans hρt)),
      C.left _ (R.L.closureIn (subset_closure hz))]
  obtain ⟨bI,hINorm,hIQ⟩:=hP.inverse_isQCAnalytic'
  have hPE:hP.1.1.homeomorph (⇑P)=P:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hI:NoWanderingDomains.IsQCAnalytic P.symm bI:=by rwa [hPE] at hIQ
  obtain ⟨bAff,hAff,hAffK⟩:=actual_affine_K_one hα (-α*E (C.ψ 0))
  have hAff':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>α*(z-E (C.ψ 0))) bAff:=by
    convert hAff using 1;funext z;ring
  obtain ⟨bS,hSQC,hSK⟩:=actual_qc_comp_bound hAff' hE
  have hSQ:NoWanderingDomains.IsQCAnalytic S bS:=by convert hSQC using 1;funext z;exact hS z
  let J:=P.symm.trans S
  obtain ⟨β,hJ,hJK⟩:=actual_qc_comp_bound hSQ hI
  have hJK':β.K≤B*D:=by
    rw [hAffK,one_mul] at hSK
    exact hJK.trans (mul_le_mul (hSK.trans hb) ((coeffK_mono hINorm).trans hPK) (by linarith[bI.one_le_K]) (by linarith))
  have hForm(z:ℂ)(hz:z∈R.L.U):J z=S (C.ψ z):=by change S (P.symm z)=_;rw [hInv z hz]
  have hKsub:=littleFill_subset_U R.L
  have h0:J 0=0:=by rw [hForm 0 (hKsub R.zero)];exact hJ0
  have hImg:J ''littleFill R.L=filledJuliaSet d a:=by rw [←hFill];apply image_congr;exact fun z hz=>hForm z (hKsub hz)
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let W':=W∩F⁻¹'W
  have hWo':IsOpen W':=hWo.inter (hWo.preimage (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c p).continuous)
  have hKW':littleFill R.L⊆W':=fun z hz=>⟨hKW hz,hKW (littleFill_return_invariant R.L hz)⟩
  have hConj':∀z∈W',J (F z)=criticalIter d a (J z):=by
    intro z hz;rw [hForm _ (hWU hz.2),hForm _ (hWU hz.1)];exact hConj z hz.1
  have hHybrid:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z:=by
    have hEae:∀ᵐ u:ℂ,DifferentiableAt ℝ E u∧dzbar (⇑E) u=b.μ u*dz (⇑E) u:=
      hE.ae_differentiableAt.and hE.2.2
    filter_upwards [actual_qc_ae_pull hI hEae] with z hz hKz
    have hzU:=hKsub hKz
    have hzV:R.L.U⊆R.L.V:=subset_closure.trans R.L.closureIn
    have hPsi:DifferentiableAt ℂ P.symm z:=
      (C.ψd.differentiableAt (R.L.Vopen.mem_nhds (hzV hzU))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (R.L.Uopen.mem_nhds hzU) (fun w hw=>hInv w hw))
    have hMu0:b.μ (P.symm z)=0:=by rw [hInv z hzU];exact hMu z hKz
    have hED:DifferentiableAt ℂ E (P.symm z):=
      differentiableAt_complex_of_dzbar_zero hz.1 (by rw [hz.2,hMu0,zero_mul])
    have hSAt:DifferentiableAt ℂ S (P.symm z):=by
      have hh: DifferentiableAt ℂ (fun w=>α*(E w-E (C.ψ 0))) (P.symm z):=(hED.sub_const _).const_mul α
      exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall hS)
    exact hSAt.comp z hPsi
  have hModel: {w|greenPotential d a w<ξ/(d:ℝ)}⊆J ''W':=by
    intro w hw
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hW:greenPotential d a w<ξ:=(show greenPotential d a w<ξ/(d:ℝ) from hw).trans_le (div_le_self hξ.le hdR.le)
    obtain ⟨z,hz,he⟩:=hG hW
    have hF:greenPotential d a (criticalIter d a w)<ξ:=by rw [greenPotential_step d hd];exact (by
      have :=(lt_div_iff₀ (show 0<(d:ℝ) by linarith)).1 (show greenPotential d a w<ξ/(d:ℝ) from hw)
      rwa [mul_comm] at this)
    obtain ⟨u,hu,heu⟩:=hG hF
    have hJF:(S∘C.ψ) (F z)=criticalIter d a w:=by rw [hConj z hz,he]
    have hFV:F z∈R.L.V:=R.L.maps (hWU hz)
    have hUV:u∈R.L.V:=R.L.closureIn (subset_closure (hWU hu))
    have heq:F z=u:=C.ψb.injOn hFV hUV (S.injective (hJF.trans heu.symm))
    exact ⟨z,⟨hz,show F z∈W by rwa [heq]⟩,by rw [hForm _ (hWU hz)];exact he⟩
  exact ⟨a,ha,W',hWo',hKW',fun _ hz=>hWU hz.1,J,β,hJ,hJK',h0,hImg,hConj',hHybrid,hModel⟩

end GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart
