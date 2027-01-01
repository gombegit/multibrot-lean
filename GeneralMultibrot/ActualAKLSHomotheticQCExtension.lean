/- A genuine local QC conjugacy of two repelling linear maps
globalizes by exact dilation continuation, with no increase in
maximal dilatation. All consistency and local/global topology are
proved; this prepares the actual Koenigs dynamical cylinder. -/
module
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import GeneralMultibrot.ActualAKLSPolynomialQCLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSPolynomialQCLift
namespace GeneralMultibrot.ActualAKLSHomotheticQCExtension
set_option maxHeartbeats 4000000

theorem actual_homothetic_QC_extension {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {a b:ℂ}(ha:1<‖a‖)(hb:1<‖b‖)
    {r:ℝ}(hr:0<r)(hConj:∀z∈ball (0:ℂ) r,H (a*z)=b*H z):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧bG.K≤bH.K∧G 0=0∧
      EqOn G H (ball 0 r)∧∀z:ℂ,G (a*z)=b*G z:=by
  have ha0:a≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans ha).ne')
  have hb0:b≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hb).ne')
  have hai:‖a⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_of_one_lt₀ ha
  have hbi:‖b⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hb
  have hA(z:ℂ):Tendsto (fun n:ℕ=>(a⁻¹)^n*z) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hai).mul_const z
  have hN(z:ℂ):∃n:ℕ,(a⁻¹)^n*z∈ball (0:ℂ) r:=
    ((hA z).eventually (ball_mem_nhds 0 hr)).exists
  classical
  choose N hN using hN
  let G:ℂ→ℂ:=fun z=>b^(N z)*H ((a⁻¹)^(N z)*z)
  have hSmall(z:ℂ)(n:ℕ)(hz:(a⁻¹)^n*z∈ball (0:ℂ) r):
      (a⁻¹)^(n+1)*z∈ball (0:ℂ) r:=by
    rw [mem_ball_zero_iff,pow_succ',mul_assoc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hai.le).trans_lt (mem_ball_zero_iff.1 hz)
  have hProp(z:ℂ)(m k:ℕ)(hz:(a⁻¹)^m*z∈ball (0:ℂ) r):
      (a⁻¹)^(m+k)*z∈ball (0:ℂ) r ∧
      b^(m+k)*H ((a⁻¹)^(m+k)*z)=b^m*H ((a⁻¹)^m*z):=by
    induction k with
    | zero=>simpa using hz
    | succ k ih=>
      have hSm:=hSmall z (m+k) ih.1
      have hPre:a*((a⁻¹)^(m+k+1)*z)=(a⁻¹)^(m+k)*z:=by
        rw [pow_succ',mul_assoc,←mul_assoc a, mul_inv_cancel₀ ha0,one_mul]
      have he:=hConj _ hSm
      rw [hPre] at he
      refine ⟨hSm,?_⟩
      rw [show m+k.succ=m+k+1 by omega,pow_succ, mul_assoc,←he]
      exact ih.2
  have hForm(z:ℂ)(n:ℕ)(hz:(a⁻¹)^n*z∈ball (0:ℂ) r):
      G z=b^n*H ((a⁻¹)^n*z):=by
    by_cases hn:n≤N z
    · have h:= (hProp z n (N z-n) hz).2
      rw [Nat.add_sub_of_le hn] at h
      exact h
    · have hn':N z≤n:=le_of_not_ge hn
      have h:= (hProp z (N z) (n-N z) (hN z)).2
      rw [Nat.add_sub_of_le hn'] at h
      exact h.symm
  have hGnear:EqOn G H (ball 0 r):=by
    intro z hz
    simpa using hForm z 0 (by simpa using hz)
  have hG0:G 0=0:=(hGnear (mem_ball_self hr)).trans hH0
  have hLocal(z:ℂ):∃Q:ℂ→ℂ,∃bQ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Q bQ∧bQ.K≤bH.K∧Q=ᶠ[𝓝 z]G:=by
    let n:=N z
    let P:ℂ→ℂ:=fun w=>(a⁻¹)^n*w
    let R:ℂ→ℂ:=fun w=>b^n*w
    obtain ⟨bP,hP,hPK⟩:=actual_affine_QC_one (pow_ne_zero n (inv_ne_zero ha0)) 0
    obtain ⟨bR,hR,hRK⟩:=actual_affine_QC_one (pow_ne_zero n hb0) 0
    have hP':NoWanderingDomains.IsQCAnalytic P bP:=by simpa [P] using hP
    have hR':NoWanderingDomains.IsQCAnalytic R bR:=by simpa using hR
    obtain ⟨bHP,hHP,hHPK⟩:=actual_qc_comp_bound hH hP'
    obtain ⟨bQ,hQ,hQK⟩:=actual_qc_comp_bound hR' hHP
    let Q:=R∘H∘P
    have hQbound:bQ.K≤bH.K:=by
      calc
        _ ≤ bR.K*bHP.K:=hQK
        _ ≤ 1*bHP.K:=mul_le_mul_of_nonneg_right hRK (by linarith [bHP.one_le_K])
        _ ≤ bH.K:=by rw [one_mul];exact hHPK.trans (by
          simpa using mul_le_mul_of_nonneg_left hPK (by linarith [bH.one_le_K]))
    refine ⟨Q,bQ,hQ,hQbound,?_⟩
    filter_upwards [((isOpen_ball.preimage hP'.1.1.continuous).mem_nhds (hN z))] with w hw
    exact (hForm w n hw).symm
  have hGc:Continuous G:=by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨Q,bQ,hQ,_,he⟩:=hLocal z
    exact hQ.1.1.continuous.continuousAt.congr he
  have hGi:Injective G:=by
    intro z w he
    let n:=max (N z) (N w)
    have hz:(a⁻¹)^n*z∈ball (0:ℂ) r:=by
      have h:=(hProp z (N z) (n-N z) (hN z)).1
      rwa [Nat.add_sub_of_le (le_max_left _ _)] at h
    have hw:(a⁻¹)^n*w∈ball (0:ℂ) r:=by
      have h:=(hProp w (N w) (n-N w) (hN w)).1
      rwa [Nat.add_sub_of_le (le_max_right _ _)] at h
    rw [hForm z n hz,hForm w n hw] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero ha0))
      (hH.1.1.injective (mul_left_cancel₀ (pow_ne_zero _ hb0) he))
  have hGs:Surjective G:=by
    intro y
    have hV:IsOpen (H '' ball (0:ℂ) r):=hH.1.1.isOpenMap _ isOpen_ball
    have h0:(0:ℂ)∈H '' ball (0:ℂ) r:=⟨0,mem_ball_self hr,hH0⟩
    have hLy:Tendsto (fun n:ℕ=>(b⁻¹)^n*y) atTop (𝓝 0):=by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hbi).mul_const y
    obtain ⟨n,hny⟩:∃n:ℕ,(b⁻¹)^n*y∈H '' ball (0:ℂ) r:=
      (hLy.eventually (hV.mem_nhds h0)).exists
    obtain ⟨w,hw,he⟩:=hny
    let z:=a^n*w
    have hz:(a⁻¹)^n*z=w:=by
      dsimp [z]
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ ha0,one_pow,one_mul]
    refine ⟨z,?_⟩
    rw [hForm z n (hz.symm ▸ hw),hz,he,←mul_assoc,←mul_pow,mul_inv_cancel₀ hb0,one_pow,one_mul]
  have hGhomeo:IsHomeomorph G:=⟨hGc,(fun U hU=>hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) hGc.continuousOn hGi.injOn rfl),hGi,hGs⟩
  obtain ⟨bG,hG,hGK⟩:=actual_qc_of_local_global_comparisons hGhomeo bH.one_le_K hLocal
  refine ⟨G,bG,hG,hGK,hG0,hGnear,?_⟩
  intro z
  let n:=N z
  have he:(a⁻¹)^(n+1)*(a*z)=(a⁻¹)^n*z:=by
    rw [pow_succ,mul_assoc,←mul_assoc a⁻¹ a,inv_mul_cancel₀ ha0,one_mul]
  rw [hForm _ (n+1) (he.symm ▸ hN z),hForm z n (hN z),he,pow_succ',mul_assoc]

end GeneralMultibrot.ActualAKLSHomotheticQCExtension
