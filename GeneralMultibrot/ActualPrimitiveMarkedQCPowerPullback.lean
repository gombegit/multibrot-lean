/- Marked degree-d QC pullback in true power coordinates. Deck
rotation is fixed by one literal nonzero marked fiber point, and
equality on any connected nonzero overlap follows from the finite
root census. The QC bound does NOT accumulate under lifting.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualAKLSGeneralPowerQC
public import GeneralMultibrot.ActualAKLSUnitDiskQCReflection
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.ActualUniformGRPrincipal
public import Mathlib.Topology.Separation.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.PowerCovering
open NoWanderingDomains GeneralMultibrot.ActualAKLSGeneralPowerQC
open GeneralMultibrot.ActualAKLSUnitDiskQCReflection
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualUniformGRPrincipal
namespace GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- Two lifts of the very same map differ by a constant deck root on
each connected noncritical overlap. A shared marked point forces
the lifts to agree everywhere on that overlap. -/
theorem actual_power_lifts_agree_on_connected {d:ℕ}(hd:0<d)
    {Z:Set ℂ}(hZ:IsPreconnected Z){F G:ℂ→ℂ}
    (hF:ContinuousOn F Z)(hG:ContinuousOn G Z)
    (hN:∀z∈Z,G z≠0)(hPow:∀z∈Z,(F z)^d=(G z)^d)
    {x:ℂ}(hx:x∈Z)(hFx:F x=G x):
    EqOn F G Z:=by
  let R(z:ℂ):ℂ:=F z/G z
  have hR:ContinuousOn R Z:=hF.div hG hN
  have hRP:∀z∈Z,(R z)^d=1:=by
    intro z hz
    change (F z/G z)^d=1
    rw[div_pow,hPow z hz,div_self (pow_ne_zero _ (hN z hz))]
  let A:=R '' Z
  have hAc:IsPreconnected A:=hZ.image R hR
  have hAf:A.Finite:=by
    apply (powerFiber_finite d hd (1:ℂ) one_ne_zero).subset
    rintro _ ⟨z,hz,rfl⟩
    exact hRP z hz
  have hAS:A.Subsingleton:=by
    by_contra hn
    exact hAf.not_infinite (IsPreconnected.infinite_of_nontrivial hAc (not_subsingleton_iff.1 hn))
  have hRx:R x=1:=by change F x/G x=1; rw[hFx,div_self (hN x hx)]
  intro z hz
  have he:R z=R x:=hAS (mem_image_of_mem R hz) (mem_image_of_mem R hx)
  rw[hRx] at he
  exact (div_eq_one_iff_eq (hN z hz)).1 he

/-- Actual global QC power lift with specified branch, preserving the
original distortion bound exactly. -/
theorem actual_marked_global_power_QC_lift {d:ℕ}(hd:2≤d)
    {H:ℂ→ℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    {w v:ℂ}(hw:w≠0)(hMark:v^d=H (w^d)):
    ∃J:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic J γ∧γ.K≤β.K∧
      J 0=0∧J w=v∧(∀z,(J z)^d=H (z^d))∧
      (∀z ζ,ζ^d=1→J (z*ζ)=J z*ζ):=by
  obtain ⟨J,b,hJ,hBK,hJ0,hPow,hDeck⟩:=actual_general_power_qc_lift hd hH hH0
  have hJw:J w≠0:=fun he=>hw (hJ.1.1.injective (he.trans hJ0.symm))
  let ζ:=v/J w
  have hζ:ζ^d=1:=by
    change (v/J w)^d=1
    rw[div_pow,hMark,←hPow w,div_self (pow_ne_zero _ hJw)]
  have hζ0:ζ≠0:=by intro he;rw[he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
  obtain ⟨δ,hδ,hδK⟩:=actual_affine_K_one hζ0 0
  obtain ⟨γ,hγ,hγK⟩:=actual_qc_comp_bound hδ hJ
  let L(z:ℂ):ℂ:=ζ*J z
  have hγ':IsQCAnalytic ((fun z:ℂ=>ζ*z)∘J) γ:=by simpa only[add_zero] using hγ
  have hEqL:((fun z:ℂ=>ζ*z)∘J)=L:=funext fun z=>rfl
  have hL:IsQCAnalytic L γ:=hEqL ▸ hγ'
  refine ⟨L,γ,hL,hγK.trans ?_,?_,?_,?_,?_⟩
  · rw[hδK,one_mul];exact hBK
  · simp[L,hJ0]
  · dsimp[L,ζ];field_simp[hJw]
  · intro z;change (ζ*J z)^d=H (z^d);rw[mul_pow,hζ,one_mul,hPow]
  · intro z ξ hξ;change ζ*J (z*ξ)=(ζ*J z)*ξ;rw[hDeck z ξ hξ,mul_assoc]

/-- Closed disk lift with compatible marked boundary branch. The
global reflection and marked power lift are genuine checked QC
construction, not an assumed uniform lift. -/
theorem actual_marked_round_disk_QC_lift {d:ℕ}(hd:2≤d)
    (D:closedBall (0:ℂ) 1≃ₜclosedBall (0:ℂ) 1)
    (hDint:∀z:closedBall (0:ℂ) 1,(z:ℂ)∈ball (0:ℂ) 1↔(D z:ℂ)∈ball (0:ℂ) 1)
    (hD0:(D ⟨0,mem_closedBall_self zero_le_one⟩:ℂ)=0)
    {T:ℂ→ℂ}(hT:∀z:closedBall (0:ℂ) 1,T z=D z)
    {K:ℝ}(hK:1≤K)
    (hAE:∀ᵐ z:ℂ,z∈ball (0:ℂ) 1→DifferentiableAt ℝ T z∧
      GeneralMultibrot.RigidityBeltrami.dz T z≠0∧
      GeneralMultibrot.ActualAKLSQCLocalDistortion.ratio T z≤(K-1)/(K+1))
    (hLocal:∀z∈ball (0:ℂ) 1,∃g:ℂ→ℂ,∃b:BeltramiCoeff,
      IsQCAnalytic g b∧g=ᶠ[𝓝 z]T)
    {w v:ℂ}(hw:‖w‖=1)(hMark:v^d=T (w^d)):
    ∃J:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic J γ∧γ.K≤K∧
      J 0=0∧J w=v∧
      (∀z∈closedBall (0:ℂ) 1,(J z)^d=T (z^d))∧
      (∀z,‖J z‖<1↔‖z‖<1)∧
      (∀z,‖J z‖≤1↔‖z‖≤1):=by
  obtain ⟨H,β,hH,hBK,hHB,hHT⟩:=actual_reflect_unit_disk_QC D hDint hD0 hT hK hAE hLocal
  have hH0:H 0=0:=(hHT ⟨0,mem_closedBall_self zero_le_one⟩).trans
    ((hT ⟨0,mem_closedBall_self zero_le_one⟩).trans hD0)
  have hwPow:w^d∈closedBall (0:ℂ) 1:=by
    rw[mem_closedBall_zero_iff,norm_pow,hw,one_pow]
  have hMarkH:v^d=H (w^d):=hMark.trans (hHT ⟨w^d,hwPow⟩).symm
  obtain ⟨J,γ,hJ,hJK,hJ0,hJw,hPow,hDeck⟩:=actual_marked_global_power_QC_lift hd hH hH0
    (norm_ne_zero_iff.1 (by rw[hw];exact one_ne_zero)) hMarkH
  have hHB':∀z,‖H z‖<1↔‖z‖<1:=by
    intro z
    rw[←mem_ball_zero_iff,←mem_ball_zero_iff]
    exact ⟨fun hz=>by
      obtain ⟨x,hx,he⟩:=hHB.surjOn hz
      exact H.injective he ▸ hx,fun hz=>hHB.mapsTo hz⟩
  have hHC:H '' closedBall (0:ℂ) 1=closedBall (0:ℂ) 1:=by
    rw[←closure_ball _ one_ne_zero,H.image_closure, hHB.image_eq]
  have hHC':∀z,‖H z‖≤1↔‖z‖≤1:=by
    intro z
    rw[←mem_closedBall_zero_iff,←mem_closedBall_zero_iff]
    constructor
    · intro hz
      obtain ⟨x,hx,he⟩ : H z∈H '' closedBall (0:ℂ) 1 := hHC.symm ▸ hz
      exact H.injective he ▸ hx
    · intro hz
      exact hHC ▸ mem_image_of_mem H hz
  refine ⟨J,γ,hJ,hJK.trans hBK,hJ0,hJw,?_,?_,?_⟩
  · intro z hz
    rw[hPow,hHT ⟨z^d,?_⟩]
    rw[mem_closedBall_zero_iff,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  · intro z
    have he:‖J z‖^d=‖H (z^d)‖:=by rw[←norm_pow,hPow]
    calc
      ‖J z‖<1↔‖J z‖^d<1:=(pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega:d≠0)).symm
      _ ↔ ‖H (z^d)‖<1:=by rw[he]
      _ ↔ ‖z‖^d<1:=by rw[hHB',norm_pow]
      _ ↔ ‖z‖<1:=pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega:d≠0)
  · intro z
    have he:‖J z‖^d=‖H (z^d)‖:=by rw[←norm_pow,hPow]
    calc
      ‖J z‖≤1↔‖J z‖^d≤1:=(pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega:d≠0)).symm
      _ ↔ ‖H (z^d)‖≤1:=by rw[he]
      _ ↔ ‖z‖^d≤1:=by rw[hHC',norm_pow]
      _ ↔ ‖z‖≤1:=pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega:d≠0)

end GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
