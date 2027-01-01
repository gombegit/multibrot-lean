/- Actual finite multiplier-cylinder contour geometry. Each contour
is the literal sphere image under its planar homeomorphism; its
closed disk and strict interior are the actual corresponding images.
No nesting is inferred from symbolic angles alone. -/
module
public import GeneralMultibrot.ActualMovingFilledHull
public import GeneralMultibrot.RigidityLocalQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualAKLSContactContourNesting
set_option maxHeartbeats 3800000

def disk (F:ℂ≃ₜℂ):Set ℂ:=F '' ball 0 1
def closedDisk (F:ℂ≃ₜℂ):Set ℂ:=F '' closedBall 0 1
def contour (F:ℂ≃ₜℂ):Set ℂ:=F '' sphere 0 1

lemma disk_open (F:ℂ≃ₜℂ):IsOpen (disk F):=F.isOpenMap _ isOpen_ball
lemma closedDisk_compact (F:ℂ≃ₜℂ):IsCompact (closedDisk F):=
  (isCompact_closedBall _ _).image F.continuous
lemma closure_disk (F:ℂ≃ₜℂ):closure (disk F)=closedDisk F:=by
  rw [disk,←F.image_closure,closure_ball _ one_ne_zero]
  rfl
lemma frontier_disk (F:ℂ≃ₜℂ):frontier (disk F)=contour F:=by
  rw [disk,←F.image_frontier,frontier_ball _ one_ne_zero]
  rfl
lemma disk_subset_closedDisk (F:ℂ≃ₜℂ):disk F⊆closedDisk F:=image_mono ball_subset_closedBall
lemma disk_mem (F:ℂ≃ₜℂ)(z:ℂ):z∈disk F↔‖F.symm z‖<1:=by
  change z∈F '' ball (0:ℂ) 1↔_
  rw [←F.preimage_symm]
  exact mem_ball_zero_iff
lemma closedDisk_mem (F:ℂ≃ₜℂ)(z:ℂ):z∈closedDisk F↔‖F.symm z‖≤1:=by
  change z∈F '' closedBall (0:ℂ) 1↔_
  rw [←F.preimage_symm]
  exact mem_closedBall_zero_iff
lemma contour_mem (F:ℂ≃ₜℂ)(z:ℂ):z∈contour F↔‖F.symm z‖=1:=by
  change z∈F '' sphere (0:ℂ) 1↔_
  rw [←F.preimage_symm]
  exact mem_sphere_zero_iff_norm
lemma contour_preconnected (F:ℂ≃ₜℂ):IsPreconnected (contour F):=
  (isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) (0:ℂ) 1).image _ F.continuous.continuousOn
lemma closedDisk_preconnected (F:ℂ≃ₜℂ):IsPreconnected (closedDisk F):=
  isPreconnected_closedBall.image _ F.continuous.continuousOn
lemma disk_compl_preconnected (F:ℂ≃ₜℂ):IsPreconnected (disk F)ᶜ:=by
  rw [disk,←F.image_compl]
  exact (GeneralMultibrot.ActualMovingFilledHull.compl_ball_preconnected one_pos).image _ F.continuous.continuousOn
lemma contour_nonempty (F:ℂ≃ₜℂ):(contour F).Nonempty:=
  ⟨F 1,mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_one))⟩
lemma contour_subset_closedDisk (F:ℂ≃ₜℂ):contour F⊆closedDisk F:=
  image_mono sphere_subset_closedBall
lemma contour_disjoint_disk (F:ℂ≃ₜℂ):Disjoint (contour F) (disk F):=by
  apply disjoint_left.2
  intro z hz hw
  exact (not_lt_of_ge ((contour_mem F z).1 hz).ge) ((disk_mem F z).1 hw)

/-- A connected physical set avoiding an actual contour is either
inside that Jordan disk, or entirely in its exterior. -/
lemma actual_connected_contour_side (F:ℂ≃ₜℂ){S:Set ℂ}(hS:IsPreconnected S)
    (hAvoid:Disjoint S (contour F)):S⊆disk F∨S⊆(closedDisk F)ᶜ:=by
  have hNorm:Continuous (fun z:ℂ=>‖F.symm z‖):=continuous_norm.comp F.symm.continuous
  have hNe(z:ℂ)(hz:z∈S):‖F.symm z‖≠1:=fun he=>disjoint_left.1 hAvoid hz ((contour_mem F z).2 he)
  rcases hS.mapsTo_Ioi_or_Iio hNorm.continuousOn hNe with h|h
  · right
    intro z hz hZ
    exact (not_lt_of_ge ((closedDisk_mem F z).1 hZ)) (h hz)
  · left
    exact fun z hz=>(disk_mem F z).2 (h hz)

/-- True contour nesting, proved in the actual plane: first separate
the connected contour, then separate the entire interior or the
entire unbounded complementary component. -/
theorem actual_disjoint_contours_strictly_nested {F G:ℂ≃ₜℂ}
    (hF0:(0:ℂ)∈disk F)(hG0:(0:ℂ)∈disk G)
    (hDis:Disjoint (contour F) (contour G)):
    closedDisk F⊆disk G∨closedDisk G⊆disk F:=by
  rcases actual_connected_contour_side G (contour_preconnected F) hDis with hf|hf
  · have hAvoid:Disjoint (disk G)ᶜ (contour F):=disjoint_left.2 (fun z hz hw=>hz (hf hw))
    rcases actual_connected_contour_side F (disk_compl_preconnected G) hAvoid with h|h
    · exfalso
      have hB:Bornology.IsBounded ((disk G)ᶜ):=(closedDisk_compact F).isBounded.subset
        (h.trans (disk_subset_closedDisk F))
      have hU:=hB.union ((closedDisk_compact G).isBounded.subset (disk_subset_closedDisk G))
      rw [compl_union_self] at hU
      exact NormedSpace.unbounded_univ ℝ ℂ hU
    · left
      intro z hz
      by_contra hn
      exact h hn hz
  · right
    have hAvoid:Disjoint (closedDisk G) (contour F):=disjoint_left.2 (fun z hz hw=>hf hw hz)
    rcases actual_connected_contour_side F (closedDisk_preconnected G) hAvoid with h|h
    · exact h
    · exact False.elim (h (disk_subset_closedDisk G hG0) (disk_subset_closedDisk F hF0))

def scale (a:ℂ)(m:ℤ)(S:Set ℂ):Set ℂ:=(fun z:ℂ=>a^m*z) '' S

def scaledHomeo (a:ℂ)(ha:a≠0)(m:ℤ)(F:ℂ≃ₜℂ):ℂ≃ₜℂ:=
  F.trans (Homeomorph.mulLeft₀ (a^m) (zpow_ne_zero _ ha))

lemma scaled_disk (a:ℂ)(ha:a≠0)(m:ℤ)(F:ℂ≃ₜℂ):disk (scaledHomeo a ha m F)=scale a m (disk F):=by
  rw [disk,scale,disk,←image_comp];rfl
lemma scaled_closedDisk (a:ℂ)(ha:a≠0)(m:ℤ)(F:ℂ≃ₜℂ):closedDisk (scaledHomeo a ha m F)=scale a m (closedDisk F):=by
  rw [closedDisk,scale,closedDisk,←image_comp];rfl
lemma scaled_contour (a:ℂ)(ha:a≠0)(m:ℤ)(F:ℂ≃ₜℂ):contour (scaledHomeo a ha m F)=scale a m (contour F):=by
  rw [contour,scale,contour,←image_comp];rfl
lemma scale_zero (a:ℂ)(S:Set ℂ):scale a 0 S=S:=by simp [scale]
lemma scale_add {a:ℂ}(ha:a≠0)(m n:ℤ)(S:Set ℂ):
    scale a (m+n) S=scale a m (scale a n S):=by
  rw [scale,scale,scale,←image_comp]
  congr 1;funext z
  simp only [Function.comp_apply,zpow_add₀ ha,mul_assoc]
lemma scale_mem {a:ℂ}(ha:a≠0)(m:ℤ){S:Set ℂ}{z:ℂ}:
    a^m*z∈scale a m S↔z∈S:=by
  constructor
  · rintro ⟨w,hw,he⟩
    exact mul_left_cancel₀ (zpow_ne_zero _ ha) he ▸ hw
  · exact mem_image_of_mem _
lemma scale_image_zero {a:ℂ}(ha:a≠0)(m:ℤ){S:Set ℂ}(h:0∈S):0∈scale a m S:=by
  simpa using (scale_mem ha m (z:=0)).2 h
lemma scale_mono (a:ℂ)(m:ℤ){S T:Set ℂ}(h:S⊆T):scale a m S⊆scale a m T:=image_mono h

/-- A contour disjoint from its contracting translate bounds a disk
strictly containing the closed translated disk. The opposite nesting
would force the positive maximum radius to be no larger than its
strictly contracted value. -/
theorem actual_contracting_contour_nests {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {F:ℂ≃ₜℂ}(hF0:(0:ℂ)∈disk F)
    (hDis:Disjoint (contour F) (scale a 1 (contour F))):
    scale a 1 (closedDisk F)⊆disk F:=by
  let G:=scaledHomeo a ha0 1 F
  have hG0:0∈disk G:=by rw [scaled_disk];exact scale_image_zero ha0 1 hF0
  have hFG:Disjoint (contour F) (contour G):=by rw [scaled_contour];exact hDis
  rcases actual_disjoint_contours_strictly_nested hF0 hG0 hFG with h|h
  · exfalso
    have hF1:F 1∈closedDisk F:=contour_subset_closedDisk F
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one))
    have hF1ne:F 1≠0:=fun he=>disjoint_left.1 (contour_disjoint_disk F)
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)) (he.symm ▸ hF0)
    obtain ⟨z,hz,hmax⟩:=(closedDisk_compact F).exists_isMaxOn ⟨F 1,hF1⟩ continuous_norm.continuousOn
    have hzpos:0<‖z‖:=(norm_pos_iff.2 hF1ne).trans_le (hmax hF1)
    have hzG:=h hz
    rw [scaled_disk] at hzG
    obtain ⟨w,hw,he⟩:=hzG
    have hNorm:‖z‖=‖a‖*‖w‖:=by rw [←he,norm_mul,zpow_one]
    have hB:‖w‖≤‖z‖:=hmax (disk_subset_closedDisk F hw)
    nlinarith [mul_le_mul_of_nonneg_left hB (norm_nonneg a)]
  · rw [scaled_closedDisk] at h;exact h

end GeneralMultibrot.ActualAKLSContactContourNesting
