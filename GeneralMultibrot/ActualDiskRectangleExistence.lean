/-
Private general-degree Multibrot. Actual marked rectangles in a disk
obtained by a genuine rotated Cayley coordinate from finite separated
real side intervals. Full ordinary inverse-side limits are retained.
-/
module
public import GeneralMultibrot.ActualDiskMarkedWidth
public import GeneralMultibrot.SatelliteTwoCoordsCover

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords (cay chi)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualDiskMarkedWidth
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
noncomputable section
namespace GeneralMultibrot.ActualDiskRectangleExistence
set_option maxHeartbeats 1800000

def fromHP (p z:ℂ):ℂ:=p*chi z
def toHP (p z:ℂ):ℂ:=cay (z/p)
def realMark (p:ℂ)(x:ℝ):ℂ:=fromHP p (x:ℂ)

theorem real_add_I_ne (x:ℝ): (x:ℂ)+I≠0 := by
  intro h
  have h':=((congrArg Complex.im h))
  simp at h'

theorem chi_real_ne_one (x:ℝ):chi (x:ℂ)≠1 := by
  intro h
  have e: (x:ℂ)-I=1*((x:ℂ)+I):=(div_eq_iff (real_add_I_ne x)).1 h
  have h':=congrArg Complex.im e
  norm_num at h'

theorem chi_real_norm (x:ℝ):‖chi (x:ℂ)‖=1 := by
  have h:‖(x:ℂ)-I‖=‖(x:ℂ)+I‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [normSq_apply]
  rw [chi,norm_div,h,div_self (norm_ne_zero_iff.2 (real_add_I_ne x))]

theorem cay_unit_im {w:ℂ}(hw:‖w‖=1)(hne:w≠1):(cay w).im=0 := by
  have h:1-w≠0:=sub_ne_zero.2 hne.symm
  have h2:normSq (1-w)≠0:=by simpa using h
  have he:(cay w).im=(1-‖w‖^2)/‖1-w‖^2:=by
    rw [cay,div_im,Complex.sq_norm,Complex.sq_norm]
    field_simp
    simp [normSq_apply];ring
  rw [he,hw]
  norm_num

theorem chi_cay_unit {w:ℂ}(hw:‖w‖=1)(hne:w≠1):chi (cay w)=w := by
  have h:1-w≠0:=sub_ne_zero.2 hne.symm
  have h2:cay w+I≠0:=by intro e;have he:=congrArg Complex.im e;simp [cay_unit_im hw hne] at he
  rw [chi,div_eq_iff h2,cay];field_simp;ring

theorem cay_chi_real (x:ℝ):cay (chi (x:ℂ))=x := by
  have h:1-chi (x:ℂ)≠0:=sub_ne_zero.2 (chi_real_ne_one x).symm
  have h2:=real_add_I_ne x
  have h3:1-chi (x:ℂ)=2*I/((x:ℂ)+I):=by rw [chi];field_simp;ring
  rw [cay,h3,chi];field_simp;ring_nf

theorem realMark_norm {p:ℂ}(hp:‖p‖=1)(x:ℝ):‖realMark p x‖=1:=by
  rw [realMark,fromHP,norm_mul,hp,chi_real_norm,mul_one]

theorem realMark_ne_p {p:ℂ}(hp:‖p‖=1)(x:ℝ):realMark p x≠p := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  intro h
  have he:p*chi (x:ℂ)=p*1:=by simpa [realMark,fromHP] using h
  exact chi_real_ne_one x (mul_left_cancel₀ hp0 he)

theorem toHP_realMark {p:ℂ}(hp:‖p‖=1)(x:ℝ):toHP p (realMark p x)=x := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  rw [realMark,fromHP,toHP,show p*chi (x:ℂ)/p=chi (x:ℂ) by field_simp]
  exact cay_chi_real x

theorem realMark_toHP {p z:ℂ}(hp:‖p‖=1)(hz:‖z‖=1)(hne:z≠p):
    (toHP p z).im=0∧realMark p (toHP p z).re=z := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  have hw:‖z/p‖=1:=by rw [norm_div,hp,hz,div_one]
  have hwne:z/p≠1:=by intro h;exact hne (by simpa using (div_eq_iff hp0).1 h)
  have him:(cay (z/p)).im=0:=cay_unit_im hw hwne
  have he:((cay (z/p)).re:ℂ)=cay (z/p):=by apply Complex.ext <;> simp [him]
  refine ⟨him,?_⟩
  rw [realMark,fromHP,toHP,he,chi_cay_unit hw hwne]
  field_simp

theorem realMark_continuous (p:ℂ):Continuous (realMark p) := by
  apply continuous_iff_continuousAt.2
  intro x
  unfold realMark fromHP chi
  fun_prop (disch:=exact real_add_I_ne x)

theorem fromHP_continuousAt (p:ℂ)(x:ℝ):ContinuousAt (fromHP p) (x:ℂ) := by
  unfold fromHP chi
  fun_prop (disch:=exact real_add_I_ne x)

theorem toHP_continuousAt {p z:ℂ}(hp:‖p‖=1)(h:z≠p):ContinuousAt (toHP p) z := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  have hn:1-z/p≠0:=by
    intro he
    have e:z/p=1:=by linear_combination -he
    exact h (by simpa using (div_eq_iff hp0).1 e)
  unfold toHP cay
  fun_prop (disch:=assumption)

theorem toHP_maps {p:ℂ}(hp:‖p‖=1):MapsTo (toHP p) disk upperHP := by
  intro z hz
  exact SatelliteTwoCoords.cay_mem (mem_ball_zero_iff.2 (by rw [norm_div,hp,div_one];exact mem_ball_zero_iff.1 hz))

theorem fromHP_maps {p:ℂ}(hp:‖p‖=1):MapsTo (fromHP p) upperHP disk := by
  intro z hz
  exact mem_ball_zero_iff.2 (by rw [fromHP,norm_mul,hp,one_mul];exact mem_ball_zero_iff.1 (SatelliteTwoCoords.chi_mem hz))

theorem toHP_diff {p:ℂ}(hp:‖p‖=1):DifferentiableOn ℂ (toHP p) disk :=
  SatelliteTwoCoords.cay_diff.comp (by fun_prop) (fun z hz=>mem_ball_zero_iff.2 (by
    rw [norm_div,hp,div_one];exact mem_ball_zero_iff.1 hz))

theorem fromHP_diff {p:ℂ}:DifferentiableOn ℂ (fromHP p) upperHP :=
  SatelliteTwoCoords.chi_diff.const_mul p

theorem from_toHP {p:ℂ}(hp:‖p‖=1){z:ℂ}(hz:z∈disk):fromHP p (toHP p z)=z := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  have h:z/p∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by rw [norm_div,hp,div_one];exact mem_ball_zero_iff.1 hz)
  rw [fromHP,toHP,SatelliteTwoCoords.chi_cay h]
  field_simp

theorem to_fromHP {p:ℂ}(hp:‖p‖=1){z:ℂ}(hz:z∈upperHP):toHP p (fromHP p z)=z := by
  have hp0:p≠0:=norm_pos_iff.1 (by rw [hp];exact one_pos)
  rw [toHP,fromHP,show p*chi z/p=chi z by field_simp,SatelliteTwoCoords.cay_chi hz]

/-- Actual full marked disk rectangle, given the exact ordinary real
side labels of two disjoint finite intervals. -/
theorem actual_disk_rectangle_from_real_intervals {p:ℂ}(hp:‖p‖=1)
    {a b c d:ℝ}(hab:a<b)(hcd:c<d)(hSep:d<a∨b<c) :
    ∃ W F G,FullMarkedDiskRectangle W (realMark p '' Ioo a b) (realMark p '' Ioo c d) F G := by
  obtain ⟨W,F,G,H⟩:=actual_hp_four_sides hab hcd hSep
  let F':=fromHP p∘F
  let G':=G∘toHP p
  refine ⟨W,F',G',⟨H.rect.pos,fromHP_diff.comp H.rect.d H.rect.m,
    H.rect.d'.comp (toHP_diff hp) (toHP_maps hp),(fromHP_maps hp).comp H.rect.m,
    H.rect.m'.comp (toHP_maps hp),?_,?_,?_,?_,?_,?_⟩⟩
  · intro z hz
    dsimp [F',G'];rw [to_fromHP hp (H.rect.m hz),H.rect.l _ hz]
  · intro z hz
    dsimp [F',G'];rw [H.rect.r _ (toHP_maps hp hz),from_toHP hp hz]
  · intro s hs
    obtain ⟨x,hx,hL⟩:=H.rect.start s hs
    exact ⟨realMark p x,⟨x,hx,rfl⟩,(fromHP_continuousAt p x).tendsto.comp hL⟩
  · intro s hs
    obtain ⟨x,hx,hL⟩:=H.rect.fin s hs
    exact ⟨realMark p x,⟨x,hx,rfl⟩,(fromHP_continuousAt p x).tendsto.comp hL⟩
  · rintro z ⟨x,hx,rfl⟩
    have hT:Tendsto (toHP p) (𝓝[disk] (realMark p x)) (𝓝[upperHP] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,Filter.mem_of_superset self_mem_nhdsWithin (toHP_maps hp)⟩
      rw [←toHP_realMark hp x]
      exact (toHP_continuousAt hp (realMark_ne_p hp x)).tendsto.mono_left nhdsWithin_le_nhds
    exact (H.bot x hx).comp hT
  · rintro z ⟨x,hx,rfl⟩
    have hT:Tendsto (toHP p) (𝓝[disk] (realMark p x)) (𝓝[upperHP] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,Filter.mem_of_superset self_mem_nhdsWithin (toHP_maps hp)⟩
      rw [←toHP_realMark hp x]
      exact (toHP_continuousAt hp (realMark_ne_p hp x)).tendsto.mono_left nhdsWithin_le_nhds
    exact (H.top x hx).comp hT

end GeneralMultibrot.ActualDiskRectangleExistence
