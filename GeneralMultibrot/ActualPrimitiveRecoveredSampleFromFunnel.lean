/- The actual original polynomial sample recovered from one corrected
central funnel. Its physical return, linkage, normalized power
coordinates and uniform compact caps are consequences of the literal
geometry, not hypotheses of connectedness of the escaping original
parameter's little filled set. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
public import GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
public import GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Pointwise
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
open GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
open GeneralMultibrot.ActualPrimitiveDirectFunnelGeometry
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
namespace GeneralMultibrot.ActualPrimitiveRecoveredSampleFromFunnel
set_option maxHeartbeats 2400000

theorem actual_recovered_samples_from_uniform_physical_room {δ C D₀:ℝ}
    (hδ:0<δ)(hC:0<C)(hD₀:0<D₀):
    ∃b₀ B ρ r:ℝ,0<b₀∧0<B∧0<ρ∧ρ<1∧0<r∧r<1∧
    ∀{d p:ℕ}(hd:2≤d)(hp:0<p){c Z a:ℂ}(hZ:Z≠0)
      {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)
      (hK0:0∈K)(hK1:1∈K)(hDiam:Metric.diam K=D₀)
      {b e:ℝ}(hb:0<b)(hbδ:b≤δ)(D:AdmissibleSource d p c)
      (T:ActualCycle d p c D Z K b e),
      let A:=(fun z:ℂ=>Z*z) ''K
      let F:=criticalIter d c∘T.φ
      ∀{U V:Set ℂ},TauCeti.IsJordanDomain U→TauCeti.IsJordanDomain V→
        A⊆U→closure U⊆V→
        (∀z∈A,ball z (δ*Metric.diam A)⊆U)→
        (∀z∈closure U,ball z (δ*Metric.diam A)⊆V)→
        Metric.diam V≤C*Metric.diam A→
        MapsTo (F^[p]) U V→(∀z∈frontier U,F^[p] z∉V)→
        (∀i:ℕ,0 < i→i < p→Disjoint (F^[i] ''U) V)→
        Z=(criticalIter d c)^[p] 0→
        (∀W:Set ℂ,IsOpen W→A⊆W→Linked d p c W a)→
        ∃D':AdmissibleSource d p c,D'.E=U∧D'.V=V∧
          D'.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D'.V) 0∧
          Linked d p c D'.E a∧
          ∃A₀:RecoveryDisk U 0,∃A₁:RecoveryDisk V Z,∃ω:ℂ,‖ω‖=1∧
          let f:ℂ→ℂ:=fun z=>A₀.φ z/Z
          let g:ℂ→ℂ:=fun z=>A₁.φ z/Z
          let H:ℂ→ℂ:=fun z=>((criticalIter d c)^[p]) (Z*z)/Z
          let L:=ball (0:ℂ) 1
          DifferentiableOn ℂ f L∧InjOn f L∧f 0=0∧b₀≤‖deriv f 0‖∧‖deriv f 0‖≤B∧
          DifferentiableOn ℂ g L∧InjOn g L∧g 0=1∧b₀≤‖deriv g 0‖∧‖deriv g 0‖≤B∧
          f '' L⊆g ''closedBall (0:ℂ) ρ∧K⊆f ''closedBall (0:ℂ) r∧
          (∀w∈L,H (f w)=g (ω*w^d))∧
          (∀i:ℕ,0 < i→i≤p→(criticalIter d c)^[i] ''U=F^[i] ''U):=by
  obtain ⟨b₀,B,ρ,r,hb₀,hB,hρ,hρ1,hr,hr1,hFrame⟩:=actual_uniform_recovery_frame_bounds hδ hC hD₀
  refine ⟨b₀,B,ρ,r,hb₀,hB,hρ,hρ1,hr,hr1,?_⟩
  intro d p hd hp c Z a hZ K hK hKc hK0 hK1 hDiam b e hb hbδ D T
  dsimp only
  intro U V hUJ hVJ hAU hUV hRoom hRoom' hVDiam hMap hFront hPhase hZret hLink
  let A:=(fun z:ℂ=>Z*z) ''K
  let F:=criticalIter d c∘T.φ
  have hAc:IsCompact A:=hK.image (by fun_prop)
  have hAconn:IsPreconnected A:=hKc.image _ (by fun_prop)
  have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
  have hA1:Z∈A:=⟨1,hK1,by simp⟩
  have hDScale:Metric.diam A=‖Z‖*D₀:=by
    change Metric.diam (Z • K)=‖Z‖*D₀
    rw[diam_smul₀,hDiam]
  have hApos:0<Metric.diam A:=by rw[hDScale];positivity
  have hSupp:∀z∈A,ball z (b*Metric.diam A)⊆U:=
    fun z hz=>(ball_subset_ball (mul_le_mul_of_nonneg_right hbδ hApos.le)).trans (hRoom z hz)
  have hNear:T.C⊆(fun z:ℂ=>Z*z) '' {w:ℂ|∃k∈K,dist w k<b}:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=T.close hz
    exact ⟨w,Metric.mem_thickening_iff.1 hw,rfl⟩
  have hCU:T.C⊆U:=actual_scaled_core_correction_inside hZ rfl hK0 hK1 hAc.isBounded hb hSupp hNear
  obtain ⟨D',hDU,hDV,hDE,hFr,hImg⟩:=actual_pseudo_recovered_domain hp
    (hAU hA0) hCU T.off hUJ.isOpen hUJ.isConnected.isPreconnected hVJ.isOpen hUV hPhase hMap hFront
  have hVfull:IsPreconnected Vᶜ:=bounded_simplyConnected_full hVJ.isOpen hVJ.isSimplyConnected hVJ.isBounded
  obtain ⟨A₀,A₁,ω,hω,hPow⟩:=actual_recovered_disk_power hd hp D' hDE
    (hDV.symm▸hVJ.isConnected.isPreconnected) (hDV.symm▸hVJ.isBounded) (hDV.symm▸hVfull)
    (hDU.symm▸hUJ.isCompact_closure) (by simpa[hDU,hDV] using hFr)
  let A₀':RecoveryDisk U 0:=hDU ▸ A₀
  let A₁':RecoveryDisk V Z:=hZret.symm ▸ (hDV ▸ A₁)
  have hP:∀w∈ball (0:ℂ) 1,(criticalIter d c)^[p] (A₀'.φ w)=A₁'.φ (ω*w^d):=by
    intro w hw
    have hG:=hPow w hw
    have hD:(criticalIter d c)^[p] (A₀.φ w)∈D'.V:=D'.ret (A₀.φb.mapsTo hw)
    have hW:ω*w^d∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)
    have he: (criticalIter d c)^[p] (A₀.φ w)=A₁.φ (ω*w^d):=by
      rw[←A₁.left _ hD,hG]
    have h0Eq:A₀'.φ=A₀.φ:=by subst U;rfl
    have h1Eq:A₁'.φ=A₁.φ:=by subst V;subst Z;rfl
    rw[h0Eq,h1Eq]
    exact he
  have h0V: (0:ℂ)∈V:=hUV (subset_closure (hAU hA0))
  have h1V: Z∈V:=hUV (subset_closure (hAU hA1))
  have hRad:∀z∈U,‖z‖≤C*Metric.diam A:=by
    intro z hz
    rw[←dist_zero_right]
    exact (Metric.dist_le_diam_of_mem hVJ.isBounded (hUV (subset_closure hz)) h0V).trans hVDiam
  have hRad':∀z∈V,dist z Z≤C*Metric.diam A:=fun z hz=>
    (Metric.dist_le_diam_of_mem hVJ.isBounded hz h1V).trans hVDiam
  have hAll:=hFrame (d:=d) (p:=p) (c:=c) hZ hAc hAconn hA0 hA1 hDScale
    hUJ.isOpen hVJ.isOpen hUJ.isConnected.isPreconnected.closure hAU hUV
    hRoom hRoom' hRad hRad' A₀' A₁' ω hω hP
  rcases hAll with ⟨hf,hi,hf0,hfLo,hfHi,hg,hgi,hg0,hgLo,hgHi,hNest,hCap,hPower⟩
  refine ⟨D',hDU,hDV,hDE,?_,A₀',A₁',ω,hω,hf,hi,hf0,hfLo,hfHi,hg,hgi,hg0,hgLo,hgHi,hNest,?_,hPower,hImg⟩
  · rw[hDU];exact hLink _ hUJ.isOpen hAU
  · intro z hz
    have h:=hCap (Z*z) (mem_image_of_mem _ hz)
    rwa[show Z*z/Z=z by field_simp] at h

end GeneralMultibrot.ActualPrimitiveRecoveredSampleFromFunnel
