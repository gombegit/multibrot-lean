/- A virtual compact core in the recovered limiting analytic frame
equals the entire actual framed filled set. A smaller true analytic
source and target provide the compact boundary for the harmonic
separator maximum principle. This is a conclusion, never a
hypothesis about approximating disconnected original parameters. -/
module
public import GeneralMultibrot.ActualPrimitiveJetFreeCoreComplete
public import GeneralMultibrot.ActualPrimitiveGenericFillEquality
public import GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk
public import GeneralMultibrot.CanonicalSingleHoleSeparator
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.ActualPrimitiveJetFreeCoreComplete
open GeneralMultibrot.ActualPrimitiveGenericFillEquality
open GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveJetFreeCoreFill
set_option maxHeartbeats 3800000

theorem actual_frame_hybrid_core_fill {d:ℕ}(hd:2≤d){g:ℂ→ℂ}
    (L:RecoveryFrame d g){K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)
    (hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKU:K⊆L.U)(hK0:0∈K)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z)):
    fill L=K:=by
  have hd0:0<d:=by omega
  obtain ⟨hInv,hFull⟩:=actual_frame_hybrid_core_complete hd L hKU hK0 hJ0 hJ hConj
  let C₁:=L.source
  let C₂:=L.target
  have hUV:L.U⊆L.V:=subset_closure.trans L.strict
  have h0U:=hKU hK0
  have hMap:=frame_maps hd0 L
  obtain ⟨x,hx,hmax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (C₂.ψd.continuousOn.norm.mono L.strict)
  have hx1:‖C₂.ψ x‖<1:=mem_ball_zero_iff.1 (C₂.ψb.mapsTo (L.strict hx))
  have hPowC:Continuous (fun t:ℝ=>t^d):=by fun_prop
  have hNear:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),‖C₂.ψ x‖<r^d:=
    (hPowC.continuousAt.eventually (Ioi_mem_nhds (show ‖C₂.ψ x‖<(1:ℝ)^d by simpa using hx1))).filter_mono nhdsWithin_le_nhds
  have hrad:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),r∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨r,hr,hrP⟩:=(hrad.and hNear).exists
  have hrD:r^d∈Ioo (0:ℝ) 1:=⟨pow_pos hr.1 _,pow_lt_one₀ hr.1.le hr.2 hd0.ne'⟩
  let U:=C₁.φ ''ball (0:ℂ) r
  let V:=C₂.φ ''ball (0:ℂ) (r^d)
  obtain ⟨hUo,hUco,hUc,hUcl,hUU,hUfr,hUJ,hUd⟩:=actual_recovery_analytic_subdisk C₁ hr
  obtain ⟨hVo,hVco,hVc,hVcl,hVV,hVfr,hVJ,hVd⟩:=actual_recovery_analytic_subdisk C₂ hrD
  have hLV:closure L.U⊆V:=by
    intro z hz
    exact ⟨C₂.ψ z,mem_ball_zero_iff.2 ((hmax hz).trans_lt hrP),C₂.left _ (L.strict hz)⟩
  have hNest:closure U⊆V:=hUU.trans (subset_closure.trans hLV)
  have hUL:U⊆L.U:=subset_closure.trans hUU
  have hKsmall:∀z∈L.U,g z∈L.U→z∈U:=by
    intro z hz hgz
    obtain ⟨w,hw,rfl⟩:=C₁.φb.surjOn hz
    have hP:g (C₁.φ w)=C₂.φ (L.ω*w^d):=L.power _ hw
    have hPowD:L.ω*w^d∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) hd0.ne'
    have hPψ:C₂.ψ (g (C₁.φ w))=L.ω*w^d:=by rw[hP,C₂.right _ hPowD]
    have hM:‖C₂.ψ (g (C₁.φ w))‖<r^d:=(hmax (subset_closure hgz)).trans_lt hrP
    rw[hPψ,norm_mul,L.phase,one_mul,norm_pow] at hM
    have hwR:‖w‖<r:=by
      by_contra! hn
      exact not_lt_of_ge (pow_le_pow_left₀ hr.1.le hn d) hM
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hwR)
  have hKUs:K⊆U:=fun z hz=>hKsmall _ (hKU hz) (hKU (hInv hz))
  have hGhol:DifferentiableOn ℂ g L.U:=by
    have hEq:EqOn (fun z=>C₂.φ (L.ω*(C₁.ψ z)^d)) g L.U:=by
      intro z hz
      have h:=L.power (C₁.ψ z) (C₁.ψb.mapsTo hz)
      rw[C₁.left _ hz] at h
      exact h.symm
    refine (C₂.φd.comp ((C₁.ψd.pow d).const_mul L.ω) ?_).congr (fun z hz=>(hEq hz).symm)
    intro z hz
    change L.ω*(C₁.ψ z)^d∈ball (0:ℂ) 1
    rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (C₁.ψb.mapsTo hz)) hd0.ne'
  have hGm:MapsTo g U V:=by
    rintro _ ⟨w,hw,rfl⟩
    have hwD:=ball_subset_ball hr.2.le hw
    rw[L.power _ hwD]
    exact mem_image_of_mem _ (by
      rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hw) (norm_nonneg _) hd0.ne')
  have hGfr:∀z∈frontier U,g z∉V:=by
    intro z hz
    rw[hUfr] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwD:=closedBall_subset_ball hr.2 (sphere_subset_closedBall hw)
    rw[L.power _ hwD]
    have hPowD:L.ω*w^d∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hwD) hd0.ne'
    rintro ⟨v,hv,he⟩
    have hEq:v=L.ω*w^d:=C₂.φb.injOn (ball_subset_ball hrD.2.le hv) hPowD he
    rw[hEq,mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow,mem_sphere_zero_iff_norm.1 hw] at hv
    exact lt_irrefl _ hv
  have hFull':U∩g⁻¹'K=K:=by
    refine subset_antisymm ?_ (fun z hz=>⟨hKUs hz,hInv hz⟩)
    exact fun z hz=>hFull▸⟨hUL hz.1,hz.2⟩
  have hVJ':TauCeti.IsJordanDomain V:=⟨hVo,⟨⟨C₂.φ 0,mem_image_of_mem _ (mem_ball_self hrD.1)⟩,hVco⟩,
    hVc.isBounded.subset subset_closure,hVJ⟩
  obtain ⟨u,huc,huz,huFr,huStr,huLoc⟩:=actual_single_hole_separator
    hVo hVJ'.isSimplyConnected hVJ'.isBounded hK hKc hKf hKn (hKUs.trans (subset_closure.trans hNest))
  let H:AnnularSeparator K V u:=⟨huc,huz,huFr,huStr,huLoc⟩
  have hSmallFill:{z:ℂ|∀j:ℕ,g^[j] z∈U}=K:=
    actual_generic_fill_eq_of_separator hUo hVo hUc hNest
      (hGhol.continuousOn.mono hUU) (hGhol.mono hUL) hGm hGfr
      hK.isClosed hKn.nonempty hKUs hInv hFull' H
  have hEq:fill L={z:ℂ|∀j:ℕ,g^[j] z∈U}:=by
    ext z;constructor
    · intro hz j
      exact hKsmall _ (hz j) (by simpa only [iterate_succ_apply'] using hz (j+1))
    · intro hz j
      exact hUL (hz j)
  exact hEq.trans hSmallFill
end GeneralMultibrot.ActualPrimitiveJetFreeCoreFill
