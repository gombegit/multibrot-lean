/-
Actual framed unicritical polynomial-like germ, in arbitrary degree.
This degree-d analytic straightening core is needed when the
primitive transverse deformation is no longer an actual iterate of
the parameter polynomial. Adaptation of the existing actual-return
straightening via genuine disk normal form, physical QC interpolation
and principal MRMT; no hybrid-lamination premise.
-/
module
public import GeneralMultibrot.ActualLittleFillStraighteningTransfer
public import GeneralMultibrot.ActualUniformGRTubingQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualReturnAnalyticCollars
open GeneralMultibrot.ActualLittleFillStraighteningTransfer
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualPolynomialLikeExtension
open GeneralMultibrot.ActualPrincipalStraightening GeneralMultibrot.ActualExtensionEscape
open GeneralMultibrot.ActualAnalyticDiskQCExtension GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.FramedUnicriticalGerm
set_option maxHeartbeats 3500000

/-- Exact physical disk covering of the actual germ, not just a
Taylor formal jet. The critical point is genuinely zero, the target
is relatively compactly separated from the source boundary, and
both charts are honest conformal inverse coordinates. -/
structure Frame (d:ℕ)(g:ℂ→ℂ) where
  U : Set ℂ
  V : Set ℂ
  Uopen:IsOpen U
  Vopen:IsOpen V
  compact:IsCompact (closure U)
  strict:closure U⊆V
  source:DiskCoordinates U 0
  target:DiskCoordinates V (g 0)
  ω:ℂ
  phase:‖ω‖=1
  power:∀w∈ball (0:ℂ) 1,g (source.φ w)=target.φ (ω*w^d)

def fill {d:ℕ}{g:ℂ→ℂ}(L:Frame d g):Set ℂ:={z|∀j:ℕ,g^[j] z∈L.U}

lemma fill_sub_source {d:ℕ}{g:ℂ→ℂ}(L:Frame d g):fill L⊆L.U:=fun z hz=>by simpa using hz 0

lemma frame_maps {d:ℕ}(hd:0<d){g:ℂ→ℂ}(L:Frame d g):MapsTo g L.U L.V:=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
  rw[L.power w hw]
  apply L.target.φb.mapsTo
  rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) hd.ne'

private theorem trapped_image_general {U V:Set ℂ}{g ψ Q:ℂ→ℂ}
    (hUV:U⊆V)(hg:MapsTo g U V)(hψ:InjOn ψ V)(hconj:∀z∈U,Q (ψ z)=ψ (g z)):
    ψ '' {z:ℂ|∀j:ℕ,g^[j] z∈U}={w:ℂ|∀j:ℕ,Q^[j] w∈ψ '' U}:=by
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩
    have hh:∀j:ℕ,Q^[j] (ψ z)=ψ (g^[j] z):=by
      intro j;induction j with
      | zero=>rfl
      | succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hconj _ (hz j)]
    intro j;rw[hh j];exact mem_image_of_mem ψ (hz j)
  · intro hw
    obtain ⟨z,hz,hez⟩:=show w∈ψ '' U by simpa using hw 0
    have hprop:∀j:ℕ,g^[j] z∈U∧Q^[j] w=ψ (g^[j] z):=by
      intro j
      induction j with
      | zero=>exact ⟨hz,hez.symm⟩
      | succ j ih=>
        have he:Q^[j+1] w=ψ (g^[j+1] z):=by rw[iterate_succ_apply',iterate_succ_apply',ih.2,hconj _ ih.1]
        obtain ⟨p,hp,hep⟩:=hw (j+1)
        have hv:g^[j+1] z∈V:=by rw[iterate_succ_apply'];exact hg ih.1
        have hx:=hψ (hUV hp) hv (hep.trans he)
        exact ⟨hx ▸ hp,he⟩
    exact ⟨z,fun j=>(hprop j).1,hez⟩

/-- The actual generic framed germ has a genuine local hybrid
straightening, with an exact factorization into a conformal map and
a whole-plane principal quasiconformal map. The model is a member
of the real degree-d Multibrot set. -/
theorem actual_framed_germ_straightening {d:ℕ}(hd:2≤d){g:ℂ→ℂ}(L:Frame d g)
    (h0:(0:ℂ)∈fill L):
    ∃a:ℂ,a∈multibrotSet d∧∃W:Set ℂ,IsOpen W∧fill L⊆W∧W⊆L.U∧
      ∃E S:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,∃α u:ℂ,
        NoWanderingDomains.IsQCAnalytic E b∧α≠0∧(∀w:ℂ,S w=α*(E w-u))∧
        (∀z∈fill L,b.μ (L.target.ψ z)=0)∧
        ((S ∘ L.target.ψ) '' fill L=filledJuliaSet d a)∧
        S (L.target.ψ 0)=0∧
        (∀z∈W,S (L.target.ψ (g z))=criticalIter d a (S (L.target.ψ z))):=by
  let C₁:=L.source
  let C₂:=L.target
  let ω:=L.ω
  have hω:‖ω‖=1:=L.phase
  have hUV:L.U⊆L.V:=subset_closure.trans L.strict
  have hMap:=frame_maps (show 0<d by omega) L
  have h0U:0∈L.U:=fill_sub_source L h0
  obtain ⟨x,hx,hmax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (C₂.ψd.continuousOn.norm.mono L.strict)
  have hx1:‖C₂.ψ x‖<1:=mem_ball_zero_iff.mp (C₂.ψb.mapsTo (L.strict hx))
  have hcont:Continuous (fun t:ℝ=>t^d):=by fun_prop
  have hNear:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),‖C₂.ψ x‖<s^d:=
    (hcont.continuousAt.eventually (Ioi_mem_nhds (show ‖C₂.ψ x‖<(1:ℝ)^d by simpa using hx1))).filter_mono nhdsWithin_le_nhds
  have hrad:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨s,hs,hxPow⟩:=(hrad.and hNear).exists
  let W:=C₁.φ '' ball (0:ℂ) s
  have hWU:W⊆L.U:=image_subset_iff.mpr fun w hw=>C₁.φb.mapsTo (ball_subset_ball hs.2.le hw)
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (C₁.φd.mono (ball_subset_ball hs.2.le)) (C₁.φb.injOn.mono (ball_subset_ball hs.2.le))
  have hP(w:ℂ)(hw:w∈ball (0:ℂ) 1):C₂.ψ (g (C₁.φ w))=ω*w^d:=by
    rw[L.power w hw]
    apply C₂.right
    rw[mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by omega:d≠0)
  have hBasic:∀z∈L.U,g z∈L.U→z∈W:=by
    intro z hz hgz
    obtain ⟨w,hw,rfl⟩:=C₁.φb.surjOn hz
    have hm:‖C₂.ψ (g (C₁.φ w))‖<s^d:=(hmax (subset_closure hgz)).trans_lt hxPow
    rw[hP w hw,norm_mul,hω,one_mul,norm_pow] at hm
    have hws:‖w‖<s:=by
      by_contra! h;exact (not_lt_of_ge (pow_le_pow_left₀ hs.1.le h d)) hm
    exact mem_image_of_mem C₁.φ (mem_ball_zero_iff.mpr hws)
  have hFillW:fill L={z:ℂ|∀j:ℕ,g^[j] z∈W}:=by
    ext z;constructor
    · intro hz j
      apply hBasic _ (hz j)
      rw[←iterate_succ_apply' g j z]
      exact hz (j+1)
    · intro hz j;exact hWU (hz j)
  let ρ:ℝ:=(‖C₂.ψ x‖+s^d)/2
  have hρ:0<ρ:=by dsimp[ρ];linarith[norm_nonneg (C₂.ψ x),pow_pos hs.1 d]
  have hρs:ρ<s^d:=by dsimp[ρ];linarith
  let ε:=ρ/2
  have hε:0<ε:=half_pos hρ
  have hερ:ε<ρ:=half_lt_self hρ
  let r:ℝ:=(1+s⁻¹)/2
  have hr:1<r:=by dsimp[r];linarith[(one_lt_inv₀ hs.1).mpr hs.2]
  have hrs:s*r<1:=by
    dsimp[r]
    have he:s*((1+s⁻¹)/2)=(s+1)/2:=by field_simp[hs.1.ne'] <;> ring
    rw[he];linarith[hs.2]
  let m:ℂ→ℂ:=fun z=>C₂.ψ (C₁.φ ((s:ℂ)*z))
  have hs0:(s:ℂ)≠0:=by exact_mod_cast hs.1.ne'
  have hscale:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball (0:ℂ) r) (ball 0 1):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs.1).trans hrs
  have hφmap:MapsTo (fun z:ℂ=>C₁.φ ((s:ℂ)*z)) (ball (0:ℂ) r) L.U:=
    fun z hz=>C₁.φb.mapsTo (hscale hz)
  have hmd:DifferentiableOn ℂ m (ball (0:ℂ) r):=C₂.ψd.comp
    (C₁.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hscale)
    (fun z hz=>hUV (hφmap hz))
  have hmi:InjOn m (ball (0:ℂ) r):=fun z hz w hw h=>
    mul_left_cancel₀ hs0 (C₁.φb.injOn (hscale hz) (hscale hw)
      (C₂.ψb.injOn (hUV (hφmap hz)) (hUV (hφmap hw)) h))
  have hmm:MapsTo m (ball (0:ℂ) r) (ball 0 ρ):=by
    intro z hz
    apply mem_ball_zero_iff.mpr
    have hh:=hmax (subset_closure (hφmap hz))
    change ‖m z‖≤‖C₂.ψ x‖ at hh
    dsimp[ρ];linarith
  let A:=m '' ball (0:ℂ) 1
  have hFA:A=C₂.ψ '' W:=by
    ext w;constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨C₁.φ ((s:ℂ)*z),⟨(s:ℂ)*z,?_,rfl⟩,rfl⟩
      rw[mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.1.le]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs.1
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨u/(s:ℂ),?_,?_⟩
      · rw[mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hs.1.le,div_lt_one hs.1]
        exact mem_ball_zero_iff.mp hu
      · change C₂.ψ (C₁.φ ((s:ℂ)*(u/(s:ℂ))))=C₂.ψ (C₁.φ u)
        rw[←mul_div_assoc,mul_comm (s:ℂ) u,mul_div_cancel_right₀ _ hs0]
  obtain ⟨H,bH,hH,hH0,hQin,hQout,hQexit,hQhol⟩:=
    actual_polynomialLike_global_extension hd hr hε hερ hs.1 hρs hω hmd hmi hmm
  let Q:=qcPower d H
  have hlam:ω*((s/ε:ℝ):ℂ)^d≠0:=mul_ne_zero
    (norm_ne_zero_iff.mp (by rw[hω];norm_num)) (pow_ne_zero _ (by exact_mod_cast (div_pos hs.1 hε).ne'))
  have hAin:A⊆ball (0:ℂ) ρ:=image_subset_iff.mpr fun z hz=>hmm (ball_subset_ball hr.le hz)
  have hAo:IsOpen A:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hmd.mono (ball_subset_ball hr.le)) (hmi.mono (ball_subset_ball hr.le))
  obtain ⟨E,S,b,a,α,hEqc,hbStay,hbOutside,hSform,hα,hS0,hConj⟩:=
    actual_principal_straightening hd hH hAo.measurableSet hlam hAin
      (fun z hz=>hρs.trans_le (hQexit z hz)) hQhol hQout
  have hBound:=actual_extension_bounded_iff_trapped hd hε hερ hs.1 hρs hω hAin hQout hQexit
  have hQmatch:∀z∈W,Q (C₂.ψ z)=C₂.ψ (g z):=by
    rintro _ ⟨u,hu,rfl⟩
    let t:=u/(s:ℂ)
    have ht:t∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,show ‖t‖=‖u‖/s by simp[t,abs_of_pos hs.1],div_lt_one hs.1]
      exact mem_ball_zero_iff.mp hu
    have hst:(s:ℂ)*t=u:=by dsimp[t];field_simp
    have hmt:m t=C₂.ψ (C₁.φ u):=by change C₂.ψ (C₁.φ ((s:ℂ)*t))=_;rw[hst]
    change qcPower d H (C₂.ψ (C₁.φ u))=_
    rw[←hmt,hQin t (ball_subset_closedBall ht),hst,hP u (ball_subset_ball hs.2.le hu)]
  have hTrap:C₂.ψ '' fill L={w:ℂ|∀n:ℕ,Q^[n] w∈A}:=by
    rw[hFillW,hFA]
    exact trapped_image_general (hWU.trans hUV) (hMap.mono_left hWU) C₂.ψb.injOn hQmatch
  have hImg:(S ∘ C₂.ψ) '' fill L=filledJuliaSet d a:=by
    rw[image_comp,hTrap]
    ext w;constructor
    · rintro ⟨z,hz,rfl⟩
      change IsBounded (range fun n:ℕ=>(criticalIter d a)^[n] (S z))
      exact (bounded_conjugate_iff (S:=S) hConj z).mp ((hBound z).2 hz)
    · intro hw
      have hh:IsBounded (range fun n:ℕ=>Q^[n] (S.symm w)):=
        (bounded_conjugate_iff (S:=S) hConj _).2 (by rw[S.apply_symm_apply];exact hw)
      exact ⟨S.symm w,(hBound _).1 hh,S.apply_symm_apply w⟩
  have hJ0:S (C₂.ψ 0)=0:=by
    have hm0:m 0=C₂.ψ 0:=by change C₂.ψ (C₁.φ ((s:ℂ)*0))=_;rw[mul_zero,C₁.φ0]
    rw[←hm0,←hH0,hS0]
  have ha:a∈multibrotSet d:=by
    apply (mem_multibrotSet_iff_zero_mem_filled d a).mpr
    rw[←hImg]
    exact ⟨0,h0,hJ0⟩
  have hKW:fill L⊆W:=by intro z hz;rw[hFillW] at hz;simpa using hz 0
  exact ⟨a,ha,W,hWo,hKW,hWU,E,S,b,α,E (H.symm 0),hEqc,hα,hSform,
    (fun z hz=>hbStay _ (by
      have hh:=mem_image_of_mem C₂.ψ hz; rw[hTrap] at hh;exact hh)),hImg,hJ0,
    fun z hz=>by rw[←hQmatch z hz,hConj]⟩

end GeneralMultibrot.FramedUnicriticalGerm
