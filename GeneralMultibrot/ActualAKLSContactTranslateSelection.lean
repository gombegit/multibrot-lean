/- The actual integer translate of any physical contour in a
fundamental contracting shell is unique.  The same real radial
threshold argument selects each physical non-boundary point.
No symbolic circle order or unproved finiteness of translates. -/
module
public import GeneralMultibrot.ActualAKLSContactContourNesting
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualAKLSContactContourNesting
namespace GeneralMultibrot.ActualAKLSContactTranslateSelection
set_option maxHeartbeats 4500000

lemma actual_positive_scale_subset {a:ℂ}(ha:a≠0){D:Set ℂ}
    (hNest:scale a 1 D⊆D)(m:ℤ)(hm:0≤m):scale a m D⊆D:=by
  have he:(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm
  rw [←he]
  generalize m.toNat=n
  induction n with
  | zero=>simpa only [Int.natCast_zero,scale_zero] using (Subset.rfl : D⊆D)
  | succ n ih=>
    rw [Int.natCast_succ,add_comm,scale_add ha]
    exact (scale_mono a 1 ih).trans hNest

lemma actual_scale_inside_exists {a:ℂ}(ha:‖a‖<1)
    {D C:Set ℂ}(hD:IsOpen D)(h0:0∈D)(hC:Bornology.IsBounded C):
    ∃m:ℤ,scale a m C⊆D:=by
  obtain ⟨r,hr,hrD⟩:=Metric.isOpen_iff.1 hD 0 h0
  obtain ⟨R,hR⟩:=hC.subset_ball (0:ℂ)
  let S:=max R 1
  have hS:0<S:=one_pos.trans_le (le_max_right _ _)
  have hBound(z:ℂ)(hz:z∈C):‖z‖≤S:=((mem_ball_zero_iff.1 (hR hz)).le.trans (le_max_left _ _))
  have hT:Tendsto (fun n:ℕ=>‖a‖^n*S) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).mul_const S
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hT.eventually (Iio_mem_nhds hr))
  refine ⟨(N:ℤ),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply hrD
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_zpow,zpow_natCast]
  exact (mul_le_mul_of_nonneg_left (hBound z hz) (by positivity)).trans_lt (hN N le_rfl)

lemma actual_scale_inside_lower_bound {a:ℂ}(ha0:0<‖a‖)(ha:‖a‖<1)
    {D C:Set ℂ}(hD:Bornology.IsBounded D){w:ℂ}(hw:w∈C)(hw0:w≠0):
    ∃b:ℤ,∀m:ℤ,scale a m C⊆D→b≤m:=by
  obtain ⟨R,hR⟩:=hD.subset_ball (0:ℂ)
  let S:=max R 1
  have hS:0<S:=one_pos.trans_le (le_max_right _ _)
  have hBound(z:ℂ)(hz:z∈D):‖z‖≤S:=((mem_ball_zero_iff.1 (hR hz)).le.trans (le_max_left _ _))
  have hT:Tendsto (fun n:ℕ=>‖a‖^n*S) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha).mul_const S
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hT.eventually (Iio_mem_nhds (norm_pos_iff.2 hw0)))
  refine ⟨-(N:ℤ),?_⟩
  intro m hm
  by_contra! hbad
  have hMem:a^m*w∈D:=hm (mem_image_of_mem _ hw)
  have hB:=hBound _ hMem
  rw [norm_mul,Complex.norm_zpow] at hB
  have hPow:‖a‖^(-m)≤‖a‖^(N:ℤ):=
    zpow_le_zpow_right_of_le_one₀ ha0 ha.le (by omega)
  rw [zpow_natCast] at hPow
  have hRe:‖a‖^(-m)*(‖a‖^m*‖w‖)=‖w‖:=by
    rw [←mul_assoc,←zpow_add₀ ha0.ne',neg_add_cancel,zpow_zero,one_mul]
  have hContr:‖w‖<‖w‖:=calc
    ‖w‖=‖a‖^(-m)*(‖a‖^m*‖w‖):=hRe.symm
    _≤‖a‖^(-m)*S:=mul_le_mul_of_nonneg_left hB (by positivity)
    _≤‖a‖^N*S:=mul_le_mul_of_nonneg_right hPow hS.le
    _<‖w‖:=hN N le_rfl
  exact (lt_irrefl _ hContr).elim

lemma actual_first_scale_inside {a:ℂ}(ha0:0<‖a‖)(ha:‖a‖<1)
    {D C:Set ℂ}(hD:IsOpen D)(hDb:Bornology.IsBounded D)(h0:0∈D)
    (hCb:Bornology.IsBounded C){w:ℂ}(hw:w∈C)(hw0:w≠0):
    ∃m:ℤ,scale a m C⊆D∧∀n:ℤ,scale a n C⊆D→m≤n:=
  Int.exists_least_of_bdd
    (actual_scale_inside_lower_bound ha0 ha hDb hw hw0)
    (actual_scale_inside_exists ha hD h0 hCb)

lemma actual_later_scale_inside {a:ℂ}(ha:a≠0){D C:Set ℂ}
    (hNest:scale a 1 D⊆D){m n:ℤ}(hm:scale a m C⊆D)(hmn:m<n):
    scale a n C⊆scale a 1 D:=by
  have he:n=1+((n-m-1)+m):=by omega
  calc
    scale a n C=scale a 1 (scale a (n-m-1) (scale a m C)):=by
      rw [←scale_add ha,←scale_add ha]
      congr 1;omega
    _⊆scale a 1 (scale a (n-m-1) D):=scale_mono a 1 (scale_mono a _ hm)
    _⊆scale a 1 D:=scale_mono a 1 (actual_positive_scale_subset ha hNest _ (by omega))

/-- True unique translate of each nonbase physical contour between
the closed inner copy of the base disk and the open outer base disk. -/
theorem actual_unique_contour_translate {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {F G:ℂ≃ₜℂ}(hF0:0∈disk F)(hG0:0∈disk G)
    (hNest:scale a 1 (closedDisk F)⊆disk F)
    (hDis:∀m:ℤ,Disjoint (contour F) (scale a m (contour G))):
    ∃!m:ℤ,scale a 1 (closedDisk F)⊆scale a m (disk G)∧
      scale a m (closedDisk G)⊆disk F:=by
  have hG1:G 1∈closedDisk G:=contour_subset_closedDisk G
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one))
  have hG1ne:G 1≠0:=fun he=>disjoint_left.1 (contour_disjoint_disk G)
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)) (he.symm ▸ hG0)
  obtain ⟨m,hm,hMin⟩:=actual_first_scale_inside (norm_pos_iff.2 ha0) ha (disk_open F)
    ((closedDisk_compact F).isBounded.subset (disk_subset_closedDisk F)) hF0
    (closedDisk_compact G).isBounded hG1 hG1ne
  let Gprev:=scaledHomeo a ha0 (m-1) G
  have hPrev0:0∈disk Gprev:=by rw [scaled_disk];exact scale_image_zero ha0 _ hG0
  have hPrevDis:Disjoint (contour F) (contour Gprev):=by rw [scaled_contour];exact hDis _
  have hPrev:closedDisk F⊆disk Gprev:=by
    rcases actual_disjoint_contours_strictly_nested hF0 hPrev0 hPrevDis with h|h
    · exact h
    · rw [scaled_closedDisk] at h
      exact False.elim ((show ¬m≤m-1 by omega) (hMin _ h))
  rw [scaled_disk] at hPrev
  have hIn:scale a 1 (closedDisk F)⊆scale a m (disk G):=by
    have h:=scale_mono a 1 hPrev
    rw [←scale_add ha0,show 1+(m-1)=m by omega] at h
    exact h
  have hSmall:scale a 1 (disk F)⊆disk F:=(scale_mono a 1 (disk_subset_closedDisk F)).trans hNest
  refine ⟨m,⟨hIn,hm⟩,?_⟩
  intro n hn
  have hmn:=hMin n hn.2
  by_contra hne
  have hlt:m<n:=lt_of_le_of_ne hmn (Ne.symm hne)
  have hLate:=actual_later_scale_inside ha0 hSmall hm hlt
  have hBad:scale a 1 (closedDisk F)⊆scale a 1 (disk F):=hn.1.trans
    ((scale_mono a n (disk_subset_closedDisk G)).trans hLate)
  have hno:closedDisk F⊆disk F:=fun z hz=>(scale_mem ha0 1).1 (hBad ((scale_mem ha0 1).2 hz))
  obtain ⟨z,hz⟩:=contour_nonempty F
  exact disjoint_left.1 (contour_disjoint_disk F) hz (hno (contour_subset_closedDisk F hz))

/-- The actual open fundamental shell contains exactly one point of
each multiplicative orbit omitting the full translated contour. -/
theorem actual_unique_point_fundamental_translate {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {D:Set ℂ}(hD:IsOpen D)(hDb:Bornology.IsBounded D)(hD0:0∈D)
    (hNest:scale a 1 (closure D)⊆D){w:ℂ}(hw:w≠0)
    (hAvoid:∀m:ℤ,a^m*w∉frontier D):
    ∃!m:ℤ,a^m*w∈D\scale a 1 (closure D):=by
  obtain ⟨m,hm,hMin⟩:=actual_first_scale_inside (norm_pos_iff.2 ha0) ha hD hDb hD0
    (isBounded_singleton : Bornology.IsBounded ({w}:Set ℂ)) (mem_singleton w) hw
  have hm':a^m*w∈D:=hm (mem_image_of_mem _ (mem_singleton w))
  have hPrev:a^(m-1)*w∉D:=by
    intro hz
    have he:scale a (m-1) ({w}:Set ℂ)⊆D:=by simpa [scale] using hz
    exact (show ¬m≤m-1 by omega) (hMin _ he)
  have hOut:a^m*w∉scale a 1 (closure D):=by
    rintro ⟨z,hz,he⟩
    rw [zpow_one] at he
    have heA:a*(a^(m-1)*w)=a^m*w:=by
      have heP:a*a^(m-1)=a^m:=calc
        _=a^(1:ℤ)*a^(m-1):=by rw [zpow_one]
        _=a^(1+(m-1)):= (zpow_add₀ ha0 _ _).symm
        _=a^m:=by congr 1;omega
      rw [←mul_assoc,heP]
    have hZ:z=a^(m-1)*w:=mul_left_cancel₀ ha0 (he.trans heA.symm)
    rw [hZ] at hz
    exact hAvoid (m-1) ⟨hz,by rwa [hD.interior_eq]⟩
  have hSmall:scale a 1 D⊆D:=(scale_mono a 1 subset_closure).trans hNest
  refine ⟨m,⟨hm',hOut⟩,?_⟩
  intro n hn
  have hn':scale a n ({w}:Set ℂ)⊆D:=by simpa [scale] using hn.1
  have hmn:=hMin n hn'
  by_contra hne
  have hlt:m<n:=lt_of_le_of_ne hmn (Ne.symm hne)
  have hLate:=actual_later_scale_inside ha0 hSmall hm hlt
  have hMem:a^n*w∈scale a 1 D:=hLate (mem_image_of_mem _ (mem_singleton w))
  exact hn.2 ((scale_mono a 1 subset_closure) hMem)

end GeneralMultibrot.ActualAKLSContactTranslateSelection
