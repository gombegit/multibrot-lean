/- Genuine full named satellite data with actual marked rays and covers. -/
module
public import GeneralMultibrot.UnboundedActualDualDiskMarks
public import GeneralMultibrot.UnboundedActualDiskParentContact
public import GeneralMultibrot.UnboundedActualDiskContactPortrait
public import GeneralMultibrot.UnboundedActualPhysicalPortraitRays
public import GeneralMultibrot.UnboundedActualPortraitDisks
public import GeneralMultibrot.UnboundedActualNamedSatelliteVertices
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualPhysicalFull
open UnboundedCuspTheory (CuspDegree Univ)
open UnboundedActualCycLabels UnboundedActualVertexFromParent
open UnboundedActualDualDiskMarks UnboundedActualDiskParentContact UnboundedActualDiskContactPortrait
open UnboundedActualPhysicalPortraitRays UnboundedActualPortraitDisks
open UnboundedActualCenterFrame UnboundedActualCenterWind CenterContactDynamics CenterContactClassification
open UnboundedNearRoot UnboundedNearRoot.Cyc
open ActualDynamicalBoettcher ActualDynamicalRayOrder ActualRayReturnOrder
open ActualParameterBoettcher ParameterRaysCore ActualShortestPortraitSector ParamRays ActualLogRayDepth
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000

def periodChartCast {d n m : ℕ} {c : ℂ} (h : n=m) (A : HyperbolicMultiplierChart d n c) :
    HyperbolicMultiplierChart d m c := h ▸ A
@[simp] lemma periodChartCast_ψ {d n m : ℕ} {c : ℂ} (h : n=m) (A : HyperbolicMultiplierChart d n c) :
    (periodChartCast h A).ψ=A.ψ := by cases h;rfl
@[simp] lemma periodChartCast_χ {d n m : ℕ} {c : ℂ} (h : n=m) (A : HyperbolicMultiplierChart d n c) :
    (periodChartCast h A).χ=A.χ := by cases h;rfl

lemma diskRad_mem {J : ℝ} (hJ : 0<J) : (diskRad J:ℂ)∈ball (0:ℂ) 1 := by
  unfold diskRad
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
  have hd : 0<((Deg.d-1:ℕ):ℝ) := Nat.cast_pos.2 (by have := Deg.hd;omega)
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hd hJ)

lemma real_capTime_sJ {J : ℝ} (hJ : 0<J) :
    capTime (Real.exp (-1/J):ℝ)=sJ J := by
  unfold capTime sJ
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_log (kap_pos hJ).le]

/-- Actual marked cycles and periodic dynamic rays over the conformal
disk, with the exact physical center covers shifted by their genuine
parent contact. The scale U is a free input to be fixed by the
subsequent genuine center entry estimate. -/
theorem actual_full_disks_from_named_vertices {K ε C₁ σ : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) (hσ : 0<σ)
    {p k : ℕ} (hp : 0<p) (hk : 2≤k)
    (E : ExteriorData Deg.d) (hE : ∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {c r : ℂ} (hc : IsCenter Deg.d c (p*k)) (hr : r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (A : HyperbolicMultiplierChart Deg.d (p*k) c) {F : ℂ→ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hEq : EqOn F A.ψ (ball 0 1))
    (hInj : InjOn F (closedBall 0 1)) (hF1 : F 1=r)
    (Y : Visits.Sat K (Real.log ε)) (hYn : Y.n=p*k) (V : Vert Y.toCyc)
    (hYcont : ContinuousOn Y.ψ (ball 0 1)) (hYimage : Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1)
    (hY1 : Y.ψ 1=r) (hY0 : Y.ψ 0=A.ψ 0)
    {P β : ℂ→ℂ} (hYP : EqOn Y.ψ P (ball 1 ε))
    (hPow : EqOn (fun ζ : ℂ=>P (ζ^(Deg.d-1))) A.ψ (ball 1 σ∩ball 0 1))
    (hβ : AnalyticOnNhd ℂ β (ball 1 ε))
    (hβP : ∀ μ∈ball (1:ℂ) ε,ExactPeriodicPoint Deg.d (Y.ψ μ) (β μ) p)
    (hPrim : IsPrimitiveRoot (cycleMultiplier Deg.d r (β 1) p) k)
    (hα0 : ∀ s : ℂ,s.re<Real.log ε→V.α 0 s=β (1+Complex.exp s))
    (hSame : ∀ i j,Y.Same i j↔(p:ℤ)∣j-i)
    (hRad : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))
    (Fm : Frame C₁) (hS : (Fm.S:Set ℂ)=centerMarks Deg.d c)
    (hContacts : ∀ i : ℤ,Fm.P i 0∈phaseContacts Deg.d c (p*k) (idx (p*k) i))
    (U : ℝ) (hU : 1≤U) :
    ∃ X : Full K (Real.log ε),X.Y=Y∧X.U=U∧
      ∃ D : Disks X.sat, ∃ j : ℕ,j<p*k ∧
        (∀ i : ℤ,D.cov i=Fm.P (i+j)) ∧
        (∀ i : ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx (p*k) i)) ∧
        (∀ i : ℤ,D.B i 0∈phaseContacts Deg.d c (p*k) (idx (p*k) (i+j))) ∧
        (∀ i,X.θ i∈landingAngles Deg.d Deg.hd c (D.B i 0)) ∧
        ∀ i τ ζ,X.R.diskPt i τ ζ=logRay Deg.d Deg.hd (A.ψ ζ) (dp (X.θ i) τ) := by
  have hn : 0<p*k := Nat.mul_pos hp (by omega)
  have hn2 : 2≤p*k := by nlinarith
  have hψ0 : A.ψ 0=c := by
    rw [A.ψ_zero]
    exact (A.center_unique Deg.hd (mem_connectedComponentIn (hc.hasAttractingCycle Deg.hd))
      ((attractingMultiplier_eq_of_exact_attracting Deg.hd hc (by rw [hc.multiplier_zero Deg.hd,norm_zero];norm_num)).trans
        (hc.multiplier_zero Deg.hd))).symm
  let A' := periodChartCast hYn.symm A
  have hAψ : A'.ψ=A.ψ := periodChartCast_ψ _ _
  have hAχ : A'.χ=A.χ := periodChartCast_χ _ _
  obtain ⟨OW,OB,hOW,hOB,hOWp,hOBp,hOW0,hOWg,hOBg,hOBLog⟩ :=
    actual_dual_disk_marks hε hε1 Y V hp A' hYcont (by rw [hAψ];exact hYimage) hβ hβP hα0
  have hOBp' : ∀ w∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ w) (OB w) p := by rw [←hAψ];exact hOBp
  have hExact : ExactPeriodicPoint Deg.d r (β 1) p := by rw [←hY1];exact hβP 1 (mem_ball_self hε)
  have hContact : (phaseContacts Deg.d c (p*k) 0).Nonempty := by
    refine ⟨Fm.P 0 0,?_⟩
    exact (by simpa [idx] using hContacts 0)
  have hLimit : Tendsto OB (𝓝[ball (0:ℂ) 1] 1) (𝓝 (β 1)) := by
    have hT : Tendsto (fun w : ℂ=>w^(Deg.d-1)) (𝓝[ball (0:ℂ) 1] 1) (𝓝 1) := by
      have hC : Continuous (fun w : ℂ=>w^(Deg.d-1)) := by fun_prop
      have hT := (hC.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[ball (0:ℂ) 1] 1≤𝓝 1)
      simpa using hT
    have hEv1 : ∀ᶠ w in 𝓝[ball (0:ℂ) 1] 1,w∈ball 1 σ∩ball 0 1 :=
      ((show ∀ᶠ w in 𝓝 (1:ℂ),w∈ball 1 σ from ball_mem_nhds (1:ℂ) hσ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    have hEv2 : ∀ᶠ w in 𝓝[ball (0:ℂ) 1] 1,w^(Deg.d-1)∈ball 1 ε∩ball 0 1 := by
      filter_upwards [hT.eventually (ball_mem_nhds (1:ℂ) hε),self_mem_nhdsWithin] with w hw hw'
      refine ⟨hw,mem_ball_zero_iff.2 ?_⟩
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw') (by have := Deg.hd;omega)
    refine ((hβ 1 (mem_ball_self hε)).continuousAt.tendsto.comp hT).congr' ?_
    filter_upwards [hEv1,hEv2] with w hw hu
    have hParam := (hYP hu.1).trans (hPow hw)
    have h := hOBg _ hu
    rw [hAχ,hParam,A.left_inverse hw.2] at h
    exact h.symm
  obtain ⟨j,hj,hOld⟩ := actual_parent_disk_starts_contact Deg.hd hk E hE hc hContact hr hExact hPrim A hF hEq hInj hF1
    hOB.continuousOn hOBp' (a:=0) (by simpa using hLimit)
  obtain ⟨a,hAL,hAP⟩ := actual_contact_periodic_ray Deg.hd hn2 hc hContact hj hOld
  have hAL' : a∈landingAngles Deg.d Deg.hd (A.ψ 0) (OB 0) := hψ0.symm ▸ hAL
  obtain ⟨θ,hθP,hθD,hRay⟩ := actual_disk_contact_portrait Deg.hd hn E hE A hOB hOBp' (dvd_mul_right _ _) hAL' hAP
  have hμCap : ∀ s : ℂ,s.re<Real.log ε→1+Complex.exp s∈ball (1:ℂ) ε := by
    intro s hs
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_exp]
    exact (Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε)
  have hLand : ∀ i s,s.re<Real.log ε→‖1+Complex.exp s‖<1→
      Tendsto (fun τ : ℝ=>logRay Deg.d Deg.hd (Y.c s) (dp (θ i) τ)) atTop (𝓝 (V.α i s)) := by
    intro i s hs hs'
    have hμ := mem_ball_zero_iff.2 hs'
    have hAimg : Y.c s∈connectedComponentIn (hyperbolicLocus Deg.d) c := by
      rw [Y.c_eq _ hs]
      obtain ⟨ζ,hζ,hze⟩ := hYimage (mem_image_of_mem Y.ψ hμ)
      rw [←hze]
      exact A.ψ_maps hζ
    let ζ := A.χ (Y.c s)
    have hζ := A.χ_maps hAimg
    have hζC : A.ψ ζ=Y.c s := A.right_inverse hAimg
    have hζB : OB ζ=V.α 0 s := by have h:=hOBLog _ hs hs';rwa [hAχ] at h
    have hEqB := actual_vertex_mark_eq Y V hp hSame hs hζC hζB i
    have h := hRay i ζ hζ
    rw [hζC,hEqB] at h
    exact log_depth_tendsto_landing h
  have hRad' : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→Y.ψ (Real.exp (-1/J))=A'.ψ (diskRad J) := by rwa [hAψ]
  obtain ⟨R,hRpt,hRdisk⟩ := actual_dual_coordinate_portrait_rays Y V A' hYcont (by rwa [hAψ])
    (by rwa [hAψ]) hRad' θ (by rwa [hYn]) hθD hLand
  let X : Full K (Real.log ε) := ⟨Y,V,R,U,hU,θ,fun i τ v _ _=>hRpt i τ (exp v)⟩
  have hmuJ : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→
      (Real.exp (-1/J):ℂ)∈ball 1 ε∩ball 0 1 := by
    intro J hJ hs
    have hU0 := Real.exp_pos (-1/J)
    have hU1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hJ)
    refine ⟨?_,?_⟩
    · rw [mem_ball_iff_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (by linarith : Real.exp (-1/J)-1≤0)]
      rw [sJ_re] at hs
      have h := (Real.log_lt_log_iff (sub_pos.2 hU1) hε).1 hs
      linarith
    · rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hU0.le]
      exact hU1
  have hμs : ∀ J : ℝ,0<J→1+Complex.exp (sJ J)=(Real.exp (-1/J):ℝ) := by
    intro J hJ
    rw [exp_sJ hJ]
    push_cast
    ring
  have hC : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→A'.ψ (diskRad J)=Y.c (sJ J) := by
    intro J hJ hs
    rw [Y.c_eq _ hs,hμs J hJ,←hRad' J hJ hs]
  have hW : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→OW (diskRad J)=Y.w 0 (sJ J) := by
    intro J hJ hs
    have h := hOWg _ (hmuJ J hJ hs)
    rw [hRad' J hJ hs,A'.left_inverse (diskRad_mem hJ),real_capTime_sJ hJ] at h
    exact h
  have hB : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→OB (diskRad J)=V.α 0 (sJ J) := by
    intro J hJ hs
    rw [hα0 _ hs,hμs J hJ]
    have h := hOBg _ (hmuJ J hJ hs)
    rwa [hRad' J hJ hs,A'.left_inverse (diskRad_mem hJ)] at h
  have hW0 : ∀ i : ℤ,mark Deg.d Y.n A'.ψ OW i 0=orbitPoint Deg.d c 0 (idx (p*k) i) := by
    intro i
    unfold mark
    rw [hAψ,hψ0,hOW0,hYn]
  have hRange : (range fun i:ℤ=>mark Deg.d Y.n A'.ψ OW i 0)=centerMarks Deg.d c := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨idx (p*k) i,(hW0 i).symm⟩
    · rintro ⟨m,rfl⟩
      refine ⟨(m:ℤ),?_⟩
      change mark Deg.d Y.n A'.ψ OW (m:ℤ) 0=orbitPoint Deg.d c 0 m
      rw [hW0]
      have hi : idx (p*k) (m:ℤ)=m%(p*k) := by
        exact_mod_cast (idx_cast hn (m:ℤ))
      rw [hi]
      exact (orbitPoint_mod_period hc.periodic m).symm
  obtain ⟨q₀,g,hq₀,hg,hgN,hRep,hCt,_⟩ := actual_center_contact_classification Deg.hd hc hContact
  have hOB0 : OB 0=orbitPoint Deg.d c q₀ j := mem_singleton_iff.1 (hCt j ▸ hOld)
  have hgP : g=p := by
    have hP := hOBp' 0 (mem_ball_self one_pos)
    rw [hψ0,hOB0] at hP
    exact (exact_periodic_shift hq₀ j).2.symm.trans hP.2
  have hqP : ExactPeriodicPoint Deg.d c q₀ p := hgP ▸ hq₀
  have hCovEq : ∀ i : ℤ,Fm.P (i+j) 0=mark Deg.d p A'.ψ OB i 0 := by
    intro i
    have hL : Fm.P (i+j) 0=orbitPoint Deg.d c q₀ (idx (p*k) (i+j)) :=
      mem_singleton_iff.1 (hCt _ ▸ hContacts _)
    rw [hL,hAψ]
    unfold mark
    rw [hψ0,hOB0,←orbitPoint_add,orbitPoint_mod_period hqP.periodic (idx (p*k) (i+j)),
      orbitPoint_mod_period hqP.periodic (idx p i+j),idx_factor hp (by omega),idx_add_nat hp i j]
  let cov := fun i : ℤ=>Fm.P (i+j)
  have hCov : ∀ i,Univ (range fun l:ℤ=>mark Deg.d Y.n A'.ψ OW l 0)ᶜ (cov i) ∧
      cov i 0=mark Deg.d p A'.ψ OB i 0 := by
    intro i
    rw [hRange,←hS]
    exact ⟨Fm.P_univ _,hCovEq i⟩
  obtain ⟨D,hDW,hDB,hDcov⟩ := actual_portrait_disks X hp (by rw [hYn];nlinarith)
    hSame A' hOW hOB hOWp hOBp hC hW hB hRdisk cov hCov
  refine ⟨X,rfl,rfl,D,j,hj,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hDcov]
  · intro i
    rw [hDW]
    exact hW0 i
  · intro i
    rw [hDB,←hCovEq]
    exact hContacts _
  · intro i
    rw [hDB,hAψ]
    have h := hRay i 0 (mem_ball_self one_pos)
    rw [hψ0] at h
    exact h
  · intro i τ ζ
    rw [hRdisk,hAψ]

end GeneralMultibrot.UnboundedActualPhysicalFull
