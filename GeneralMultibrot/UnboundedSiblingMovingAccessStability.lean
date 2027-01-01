/- Local stability of the actual physical boundary mark under
moving internal holomorphic returns. The only chart convergence
used is local uniform convergence on the interior disk. -/
module
public import GeneralMultibrot.UnboundedSiblingMovingAccessSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingMovingAccess
open UnboundedSiblingLocalDiskInverse UnboundedSiblingPhysicalPathTrap
open UnboundedSiblingInverseAccessLimit
set_option maxHeartbeats 4000000

theorem moving_access_stable {ι:Type*} {l:Filter ι} [l.NeBot]
    (D:ι→Access) (D₀:Access) {Z:ι→ℂ}
    (hb:Tendsto (fun i=>(D i).b) l (𝓝 D₀.b))
    (hZ:Tendsto Z l (𝓝 D₀.z))
    (hGval:∀ w∈ball (0:ℂ) 1,Tendsto (fun i=>(D i).G w) l (𝓝 (D₀.G w)))
    (hChart:TendstoLocallyUniformlyOn (fun i=>(D i).ψ) D₀.ψ l (ball 0 1))
    {R δ:ℝ} (hR:0<R) (hDel:1<D₀.β-δ)
    (hNear:∀ᶠ i in l,DifferentiableOn ℂ (D i).G (ball (D i).b R) ∧
      (∀ w∈ball (D i).b R,‖deriv (D i).G w-(D₀.β:ℂ)‖≤δ) ∧
      (∀ w∈ball (D i).b R,(D i).G w∈ball (0:ℂ) 1→w∈ball 0 1))
    {Rphys Lphys:ℝ} (hRphys:0<Rphys) (hLphys:1<Lphys)
    (hExpand:∀ᶠ i in l,∀ w∈closedBall (Z i) Rphys,
      Lphys*dist w (Z i)≤dist ((D i).physical w) (Z i)):
    ∀ᶠ i in l,(D i).z=Z i := by
  have hβ:0<D₀.β:=zero_lt_one.trans D₀.βgt
  have hE:0<D₀.β-δ:=zero_lt_one.trans hDel
  let r:=min (R/2) (R*(D₀.β-δ)/8)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrR:r<R:=(min_le_left _ _).trans_lt (by linarith)
  obtain ⟨γ,hγ,hγIn,hEnd,hPhy⟩:=D₀.seed hr hRphys
  let J:Set ℂ:=γ '' Icc (0:ℝ) 1
  have hJc:IsCompact J:=isCompact_Icc.image_of_continuousOn hγ
  have hJn:J.Nonempty:=⟨γ 0,⟨0,by simp,rfl⟩⟩
  obtain ⟨w,hw,hMax⟩:=hJc.exists_isMaxOn hJn continuous_norm.continuousOn
  let M:=‖w‖
  have hM0:0≤M:=norm_nonneg _
  have hM1:M<1:=by
    obtain ⟨u,hu,rfl⟩:=hw
    exact mem_ball_zero_iff.1 (hγIn u hu).2
  have hM(u:ℝ)(hu:u∈Icc 0 1):‖γ u‖≤M:=hMax (show γ u∈J from ⟨u,hu,rfl⟩)
  let T:ℝ:=(1+M)/2
  have hTM:M<T:=by dsimp [T];linarith
  have hT1:T<1:=by dsimp [T];linarith
  have hKsub:closedBall (0:ℂ) T⊆ball 0 1:=closedBall_subset_ball hT1
  have hUC:UniformContinuousOn D₀.ψ (closedBall (0:ℂ) T):=
    (isCompact_closedBall (0:ℂ) T).uniformContinuousOn_of_continuous (D₀.holo.continuousOn.mono hKsub)
  obtain ⟨ε,he,hUC'⟩:=Metric.uniformContinuousOn_iff.1 hUC (Rphys/4) (by positivity)
  let η:ℝ:=min (r/8) (min (T-M) ε)/2
  have hη:0<η:=div_pos (lt_min (by positivity) (lt_min (sub_pos.2 hTM) he)) (by norm_num)
  have hηr:η<r/8:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    ((min_le_left _ _).trans_lt (by linarith))
  have hηT:η<T-M:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    (((min_le_right (r/8) (min (T-M) ε)).trans (min_le_left (T-M) ε)).trans_lt (by linarith [hTM]))
  have hηe:η<ε:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    (((min_le_right (r/8) (min (T-M) ε)).trans (min_le_right (T-M) ε)).trans_lt (by linarith))
  have hG1:Tendsto (fun i=>(D i).G (γ 1)) l (𝓝 (γ 0)):=by
    simpa [hEnd] using hGval (γ 1) (hγIn 1 (by simp)).2
  have hGev:∀ᶠ i in l,dist ((D i).G (γ 1)) (γ 0)<η*(D₀.β-δ):=
    Metric.tendsto_nhds.1 hG1 _ (mul_pos hη hE)
  have hbev:∀ᶠ i in l,dist (D i).b D₀.b<r/8:=Metric.tendsto_nhds.1 hb _ (by positivity)
  have hZev:∀ᶠ i in l,dist (Z i) D₀.z<Rphys/4:=Metric.tendsto_nhds.1 hZ _ (by positivity)
  have hChartEv:∀ᶠ i in l,∀ w∈closedBall (0:ℂ) T,dist ((D i).ψ w) (D₀.ψ w)<Rphys/4:=
    (Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hChart
      _ hKsub (isCompact_closedBall (0:ℂ) T)) (Rphys/4) (by positivity)).mono fun i hi w hw=>by simpa only [dist_comm] using hi w hw
  filter_upwards [hNear,hExpand,hGev,hbev,hZev,hChartEv] with i hN hX hGev' hbev' hZev' hChart'
  let C:=D i
  obtain ⟨A,hAc,hA0,hAm,hInv,hAL,hAR⟩:=local_disk_inverse hR hβ hDel hN.1 hN.2.1 C.fix
  have hAIn:MapsTo A (ball C.b r∩ball 0 1) (ball C.b r∩ball 0 1):=by
    intro x hx
    exact ⟨hAm hx.1,hN.2.2 (A x) (hAR x hx.1) (by rw [hInv x hx.1];exact hx.2)⟩
  have hγNear(u:ℝ)(hu:u∈Icc 0 1):γ u∈ball C.b r:=by
    have hh:=dist_triangle (γ u) D₀.b C.b
    rw [dist_comm D₀.b C.b] at hh
    exact mem_ball.2 (by linarith [mem_ball.1 (hγIn u hu).1])
  have hLow:=derivative_close_lower hN.1 hβ hN.2.1
  have hdEnd:‖A (γ 0)-γ 1‖<η:=by
    have hV:=hγNear 0 (by simp)
    have hV1:=ball_subset_ball hrR.le (hγNear 1 (by simp))
    have h:=hLow (A (γ 0)) (hAR _ hV) (γ 1) hV1
    rw [hInv _ hV] at h
    rw [dist_eq_norm,norm_sub_rev] at hGev'
    have he:=h.trans_lt hGev'
    exact (mul_lt_mul_iff_of_pos_left hE).1 (by simpa [mul_comm η] using he)
  let γi:ℝ→ℂ:=fun u=>γ u+(u:ℂ)*(A (γ 0)-γ 1)
  have hγic:ContinuousOn γi (Icc 0 1):=hγ.add (show Continuous (fun u:ℝ=>(u:ℂ)*(A (γ 0)-γ 1)) by fun_prop).continuousOn
  have hγClose(u:ℝ)(hu:u∈Icc 0 1):dist (γi u) (γ u)<η:=by
    rw [dist_eq_norm]
    have he:γi u-γ u=(u:ℂ)*(A (γ 0)-γ 1):=by dsimp [γi];ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hdEnd
  have hγiNorm(u:ℝ)(hu:u∈Icc 0 1):‖γi u‖<T:=by
    have hh:=norm_add_le (γi u-γ u) (γ u)
    rw [sub_add_cancel] at hh
    have he:=hγClose u hu
    rw [dist_eq_norm] at he
    linarith [hM u hu]
  have hγiIn:MapsTo γi (Icc 0 1) (ball C.b r∩ball 0 1):=by
    intro u hu
    have hh:=dist_triangle (γi u) (γ u) C.b
    have hh':=dist_triangle (γ u) D₀.b C.b
    rw [dist_comm D₀.b C.b] at hh'
    refine ⟨mem_ball.2 (by linarith [hγClose u hu,mem_ball.1 (hγIn u hu).1]),?_⟩
    exact mem_ball_zero_iff.2 ((hγiNorm u hu).trans hT1)
  have hγiEnd:γi 1=A (γi 0):=by simp [γi]
  have hσ:∀ w∈ball C.b r∩ball 0 1,C.physical (C.ψ (A w))=C.ψ w:=by
    intro w hw
    rw [C.semi _ (hAIn hw).2,hInv _ hw.1]
  have hFirst(u:ℝ)(hu:u∈Icc 0 1):dist (C.ψ (γi u)) (Z i)<Rphys:=by
    have hK1:γi u∈closedBall (0:ℂ) T:=mem_closedBall_zero_iff.2 (hγiNorm u hu).le
    have hK2:γ u∈closedBall (0:ℂ) T:=mem_closedBall_zero_iff.2 ((hM u hu).trans hTM.le)
    have h1:=hChart' _ hK1
    have h2:=hUC' (γi u) hK1 (γ u) hK2 ((hγClose u hu).trans hηe)
    have h3:=hPhy u hu
    have hh:=dist_triangle (C.ψ (γi u)) (D₀.ψ (γi u)) (Z i)
    have hh':=dist_triangle (D₀.ψ (γi u)) (D₀.ψ (γ u)) (Z i)
    have hh'':=dist_triangle (D₀.ψ (γ u)) D₀.z (Z i)
    rw [dist_comm D₀.z (Z i)] at hh''
    linarith
  have hAA:ContinuousOn A (ball C.b r∩ball 0 1):=hAc.mono inter_subset_left
  have hΨ:ContinuousOn C.ψ (ball C.b r∩ball 0 1):=C.holo.continuousOn.mono inter_subset_right
  have hTrap:=inverse_segment_converges hRphys hLphys hAIn hAA hΨ hγic hγiIn hγiEnd hσ hX hFirst
  obtain ⟨B,hB⟩:=C.bound
  have hρ0:0≤(D₀.β-δ)⁻¹:=inv_nonneg.2 hE.le
  have hρ1:(D₀.β-δ)⁻¹<1:=inv_lt_one_of_one_lt₀ hDel
  have hAlmost:=inverse_orbit_access_limit hr C.βgt hρ0 hρ1 C.LA C.L0 C.LD C.lin C.sign
    hA0 hAm hAIn
    (fun w hw=>by have hh:=hAL w hw C.b (mem_ball_self hr);rw [hA0,div_eq_inv_mul] at hh;exact hh)
    hInv C.holo hB C.land (hγiIn (by simp: (0:ℝ)∈Icc 0 1))
  exact tendsto_nhds_unique hAlmost hTrap

end GeneralMultibrot.UnboundedSiblingMovingAccess
