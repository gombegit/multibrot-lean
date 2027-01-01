/- SPDX-License-Identifier: Apache-2.0
Actual positive-side periodic real access coordinates from the genuine
hyperbolic Jordan Fatou boundary, without assuming a closed chart at
the parabolic limit. All marked orbit points stay finite and nonpoles
because infinity is fixed on this positive side. -/
module
public import GeneralMultibrot.SatelliteActualOrbitCorrection
public import GeneralMultibrot.ActualMotionClosedBasinCharts

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteComplexDiskNormalization
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteBoundaryReturn
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteFinalMarkQuantitative
open GeneralMultibrot.SatelliteRotatedReturnRegularization GeneralMultibrot.SatelliteRealOrbitCompactness
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.SatellitePositiveBoundaryCoordinates
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000

lemma width_to_half_holo {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    DifferentiableOn ℂ (toHalfPlane t) (ball 0 1) := by
  unfold toHalfPlane
  exact ((cay_diff.comp (show DifferentiableOn ℂ (fun z:ℂ=>-z) (ball 0 1) by fun_prop)
    (by intro z hz;simpa [mem_ball_zero_iff] using hz)).div_const _)

lemma closed_disk_return_maps {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    MapsTo (complexDiskReturn d t) (closedBall 0 1) (closedBall 0 1) := by
  intro w hw
  have hW : ‖w‖≤1 := mem_closedBall_zero_iff.mp hw
  rcases lt_or_eq_of_le hW with hlt|he
  · exact ball_subset_closedBall (complexDiskReturn_maps hd ht ht' (mem_ball_zero_iff.mpr hlt))
  · exact mem_closedBall_zero_iff.mpr (diskReturn_unit hd ht ht' he).le

lemma closed_disk_return_cont {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    ContinuousOn (complexDiskReturn d t) (closedBall 0 1) := by
  have hM (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : 1-(t:ℂ)*w≠0 :=
    norm_pos_iff.mp ((show 0<1-t by linarith).trans_le (ratio_den_lower ht (mem_closedBall_zero_iff.mp hw)))
  have hR : ContinuousOn (ratio (t:ℂ)) (closedBall 0 1) :=
    (show ContinuousOn (fun w:ℂ=>(t:ℂ)-w) (closedBall 0 1) by fun_prop).div (by fun_prop) hM
  have hP := hR.pow d
  have hT : ‖(t:ℂ)^d‖<1 := by
    rw [norm_pow,norm_real,Real.norm_of_nonneg ht]
    exact pow_lt_one₀ ht ht' hd.ne'
  have hD (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) :
      1-(t:ℂ)^d*(ratio (t:ℂ) w)^d≠0 := by
    apply norm_ne_prod_one hT
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ratio_norm_le_one ht ht'.le (mem_closedBall_zero_iff.mp hw))
  exact (continuousOn_const.sub hP).div (continuousOn_const.sub (continuousOn_const.mul hP)) hD

lemma disk_return_fixed_negone {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    complexDiskReturn d t (-1)=-1 := by
  have hT : 1+(t:ℂ)≠0 := by exact_mod_cast (show 1+t≠0 by linarith)
  have hD : 1-(t:ℂ)^d≠0 := by exact_mod_cast (show 1-t^d≠0 by linarith [pow_lt_one₀ ht ht' hd.ne'])
  have he : ratio (t:ℂ) (-1)=1 := by
    unfold ratio
    rw [sub_neg_eq_add,mul_neg,mul_one,sub_neg_eq_add,add_comm (t:ℂ) 1,div_self hT]
  change ((t:ℂ)^d-(ratio (t:ℂ) (-1))^d)/(1-(t:ℂ)^d*(ratio (t:ℂ) (-1))^d)=-1
  rw [he,one_pow,mul_one,div_eq_iff hD]
  ring

/-- Every iterate of the genuine open normalized chart has a unique
closed disk parameter in the actual positive hyperbolic Fatou basin.
The physical conjugacy extends to the genuine Jordan boundary. -/
theorem actual_closed_normalized_disk {d n : ℕ} (hd : 2≤d) {c : ℂ}
    {t : ℝ} (ht : 0<t) (ht' : t<1) {Φ : ℂ→ℂ}
    (A : Conf Φ (fatouComponent d c 0))
    (hJ : TauCeti.IsJordanCurve (frontier (fatouComponent d c 0)))
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (normalizedReturn d 1 t z)) :
    ∃ D : ℂ→ℂ,ContinuousOn D (closedBall 0 1) ∧
      BijOn D (closedBall 0 1) (closure (fatouComponent d c 0)) ∧
      EqOn D (fun w=>Φ (toHalfPlane t w)) (ball 0 1) ∧
      ∀ w∈closedBall (0:ℂ) 1,(criticalIter d c)^[n] (D w)=D (complexDiskReturn d t w) := by
  let U:=fatouComponent d c 0
  let G:=fun w:ℂ=>Φ (toHalfPlane t w)
  let F:=(criticalIter d c)^[n]
  let B:=complexDiskReturn d t
  have hW:=width_to_half_maps ht.le ht'
  have hGd : DifferentiableOn ℂ G (ball 0 1) := A.diff.comp (width_to_half_holo ht.le ht') hW
  have hGi : InjOn G (ball 0 1) := A.inj.comp (fun w hw v hv h=>by rw [←width_from_to ht.le ht' hw,h,width_from_to ht.le ht' hv]) hW
  have hImg : G '' ball (0:ℂ) 1=U := by
    apply subset_antisymm (image_subset_iff.mpr (fun w hw=>A.mem (hW hw)))
    intro z hz
    obtain ⟨v,hv,hΦv⟩ : z∈Φ '' Hp := A.img.symm ▸ hz
    refine ⟨fromHalfPlane t v,width_from_half_maps ht.le ht' hv,?_⟩
    dsimp [G]
    rw [width_to_from ht.le ht' hv,hΦv]
  have hUb : Bornology.IsBounded U := (isCompact_filledJuliaSet hd _).isBounded.subset
    ((connectedComponentIn_subset _ _).trans interior_subset)
  haveI : LocallyConnectedSpace (frontier (G '' ball (0:ℂ) 1)):=hImg.symm ▸ hJ.locallyConnectedSpace
  obtain ⟨D,hcD,hEq⟩:=TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier hGd hGi (hImg.symm ▸ hUb)
  have hDinj:=TauCeti.injOn_closedBall_of_isJordanCurve_frontier hGd hGi (hImg.symm ▸ hUb) (hImg.symm ▸ hJ) hcD hEq
  have hcD':ContinuousOn D (closure (ball (0:ℂ) 1)):=by rwa [closure_ball _ one_ne_zero]
  have hDimg:=TauCeti.image_closure_eq_closure_image isBounded_ball hcD' hEq
  rw [hImg,closure_ball _ one_ne_zero] at hDimg
  have hDj : BijOn D (closedBall 0 1) (closure U) := ⟨hDimg ▸ mapsTo_image _ _,hDinj,hDimg ▸ surjOn_image _ _⟩
  have hBmap := complexDiskReturn_maps (by omega : 0<d) ht.le ht'
  have hBd := closed_disk_return_cont (by omega : 0<d) ht.le ht'
  have hBm := closed_disk_return_maps (by omega : 0<d) ht.le ht'
  have hOpenConj : EqOn (F∘D) (D∘B) (ball (0:ℂ) 1) := by
    intro w hw
    change F (D w)=D (B w)
    rw [hEq hw,hEq (hBmap hw)]
    change (criticalIter d c)^[n] (Φ (toHalfPlane t w))=Φ (toHalfPlane t (B w))
    rw [hConj _ (hW hw)]
    unfold normalizedReturn B
    rw [width_from_to ht.le ht' hw,one_mul]
  have hClosedConj : EqOn (F∘D) (D∘B) (closedBall (0:ℂ) 1) := by
    exact hOpenConj.of_subset_closure ((iterate_holo d c n).continuous.continuousOn.comp hcD (mapsTo_univ _ _))
      (hcD.comp hBd hBm) ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact ⟨D,hcD,hDj,hEq,hClosedConj⟩

/-- From any true nontrivial periodic boundary orbit in the positive
attracting basin, obtain its finite real periodic scaled-root
coordinate and genuine physical landing. All iterates avoid poles.
The first-return nonfixation is preserved exactly. -/
theorem actual_positive_boundary_coordinate {d n m : ℕ} (hd : 2≤d) (hm : 0<m)
    {c : ℂ} {t : ℝ} (ht : 0<t) (ht' : t<1) {Φ : ℂ→ℂ}
    (A : Conf Φ (fatouComponent d c 0))
    (hJ : TauCeti.IsJordanCurve (frontier (fatouComponent d c 0)))
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (normalizedReturn d 1 t z))
    {x : ℂ} (hx : x∈frontier (fatouComponent d c 0))
    (hxPer : ((criticalIter d c)^[n])^[m] x=x) (hxNot : (criticalIter d c)^[n] x≠x) :
    ∃ v : ℂ,v.im=0 ∧
      (∀ j:ℕ,(modelDen d).eval ((scaledRoot d (positiveScale d t))^[j] v)≠0) ∧
      (scaledRoot d (positiveScale d t))^[m] v=v ∧ scaledRoot d (positiveScale d t) v≠v ∧
      Tendsto Φ (𝓝[Hp] v) (𝓝 x) := by
  let U:=fatouComponent d c 0
  let F:=(criticalIter d c)^[n]
  let B:=complexDiskReturn d t
  let R:=scaledRoot d (positiveScale d t)
  have hUo : IsOpen U:=fatouComponent_isOpen _ _ _
  obtain ⟨D,hDc,hDj,hDO,hC⟩:=actual_closed_normalized_disk hd ht ht' A hJ hConj
  obtain ⟨w,hw,hDw⟩ := hDj.surjOn hx.1
  have hwN : ‖w‖=1 := by
    have h := mem_closedBall_zero_iff.mp hw
    apply le_antisymm h
    by_contra! he
    have hwB := mem_ball_zero_iff.mpr he
    have hV : D w∈U := by rw [hDO hwB];exact A.mem (width_to_half_maps ht.le ht' hwB)
    rw [hDw] at hV
    exact hx.2 (hUo.interior_eq.symm ▸ hV)
  have hBm := closed_disk_return_maps (by omega : 0<d) ht.le ht'
  have hOrb (j : ℕ) : F^[j] (D w)=D (B^[j] w) := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hC _ (hBm.iterate j hw)
  have hFix : B^[m] w=w := by
    apply hDj.injOn (hBm.iterate m hw) hw
    rw [←hOrb m,hDw]
    exact hxPer
  have hNotFix : B w≠w := by
    intro he;apply hxNot;change F x=x
    rw [←hDw]
    change (criticalIter d c)^[n] (D w)=D w
    rw [hC w hw]
    change D (B w)=D w
    rw [he]
  have hNegFix : B (-1)=-1:=disk_return_fixed_negone (by omega) ht.le ht'
  have hInfFree (j : ℕ) : B^[j] w≠-1 := by
    intro he
    have hPeriod : IsPeriodicPt B m w:=hFix
    have hMult := hPeriod.mul_const (j+1)
    have hlt : j≤m*(j+1) := (Nat.le_succ j).trans (Nat.le_mul_of_pos_left (j+1) hm)
    have hL : B^[m*(j+1)] w=w:=hMult
    rw [←Nat.sub_add_cancel hlt,Function.iterate_add_apply,he,Function.iterate_fixed hNegFix] at hL
    apply hNotFix
    rw [←hL,hNegFix]
  have hUnit (j : ℕ) : ‖B^[j] w‖=1 := by
    induction j with
    | zero=>exact hwN
    | succ j ih=>rw [Function.iterate_succ_apply'];exact diskReturn_unit (by omega) ht.le ht' ih
  let vj:=fun j:ℕ=>toHalfPlane t (B^[j] w)
  have hvj (j : ℕ) : (vj j).im=0:=toHP_unit_real t (hUnit j)
  have hBack (j : ℕ) : fromHalfPlane t (vj j)=B^[j] w:=from_to_finite_unit ht.le ht' (hInfFree j)
  have hPole (j : ℕ) : (modelDen d).eval (vj j)≠0 := by
    intro he
    have h := (positive_disk_pole_iff (by omega : 0<d) ht.le ht' (hvj j)).mpr he
    change B (fromHalfPlane t (vj j))= -1 at h
    rw [hBack j] at h
    exact hInfFree (j+1) (by simpa only [Function.iterate_succ_apply'] using h)
  have hStep (j : ℕ) : R (vj j)=vj (j+1) := by
    have h := positive_finite_real_return (by omega : 0<d) ht.le ht' (hvj j) (hPole j)
    change B (fromHalfPlane t (vj j))=fromHalfPlane t (positiveReg d (t:ℂ) (vj j)) at h
    rw [hBack j,←(Function.iterate_succ_apply' B j w),positiveReg_real] at h
    have he := congrArg (toHalfPlane t) h
    rw [to_from_real ht.le ht' (scaledRoot_real d _ (hvj j))] at he
    exact he.symm
  have hIt (j : ℕ) : R^[j] (vj 0)=vj j := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',ih,hStep]
  have hRper : R^[m] (vj 0)=vj 0:=by rw [hIt];dsimp [vj];rw [hFix]
  have hRnot : R (vj 0)≠vj 0 := by
    intro he
    have h := hStep 0
    rw [he] at h
    have hh := congrArg (fromHalfPlane t) h
    rw [hBack 0,hBack 1,Function.iterate_zero_apply,Function.iterate_one] at hh
    exact hNotFix hh.symm
  have hv0 : fromHalfPlane t (vj 0)=w:=hBack 0
  have hWc : ContinuousAt (fromHalfPlane t) (vj 0) := by
    have hden := fromHP_real_den (t:=t) (hvj 0)
    unfold fromHalfPlane chi
    fun_prop (disch := assumption)
  have hWl : Tendsto (fromHalfPlane t) (𝓝[Hp] (vj 0)) (𝓝[closedBall (0:ℂ) 1] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hv0 ▸ hWc.continuousWithinAt.tendsto,?_⟩
    exact (show ∀ᶠ z in 𝓝[Hp] (vj 0),z∈Hp from self_mem_nhdsWithin).mono fun z hz=>ball_subset_closedBall (width_from_half_maps ht.le ht' hz)
  have hLim := (hDc w hw).tendsto.comp hWl
  rw [hDw] at hLim
  refine ⟨vj 0,hvj 0,fun j=>by rw [hIt];exact hPole j,hRper,hRnot,?_⟩
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply,hDO (width_from_half_maps ht.le ht' hz)]
  change Φ (toHalfPlane t (fromHalfPlane t z))=Φ z
  rw [width_to_from ht.le ht' hz]

end
end GeneralMultibrot.SatellitePositiveBoundaryCoordinates
