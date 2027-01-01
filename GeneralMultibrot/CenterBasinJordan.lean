/-
SPDX-License-Identifier: Apache-2.0
Injective closed-disk Böttcher extension to the actual center Fatou
closure, from the genuine filled-hull property and boundary uniqueness.
-/
module
public import GeneralMultibrot.CenterBasinBoundary
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ArcConstancy
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ClusterSet

@[expose] public section

open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinBoundary
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualJuliaJordanHull

namespace GeneralMultibrot.CenterBasinJordan
noncomputable section
set_option maxHeartbeats 4000000

/-- A chord of the unit circle, parametrized by the real line. -/
def chord (x y : ℂ) (t : ℝ) : ℂ := x+(t:ℂ)*(y-x)

theorem chord_normSq {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (t : ℝ) :
    normSq (chord x y t)=1+t*(t-1)*normSq (y-x) := by
  have hx' : normSq x=1 := by rw [normSq_eq_norm_sq,hx];norm_num
  have hy' : normSq y=1 := by rw [normSq_eq_norm_sq,hy];norm_num
  calc
    _=(1-t)*normSq x+t*normSq y+t*(t-1)*normSq (y-x) := by
      simp [chord,normSq_apply,Complex.mul_re,Complex.mul_im];ring
    _=_ := by rw [hx',hy'];ring

theorem chord_inj {x y : ℂ} (hxy : x≠y) : Injective (chord x y) := by
  intro a b h
  have he : (a:ℂ)=(b:ℂ) := mul_right_cancel₀ (sub_ne_zero.mpr hxy.symm) (add_left_cancel h)
  exact_mod_cast he

theorem chord_open_ball_iff {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y) {t : ℝ} :
    chord x y t∈ball 0 1 ↔ t∈Ioo 0 1 := by
  have hpos : 0<normSq (y-x) := normSq_pos.mpr (sub_ne_zero.mpr hxy.symm)
  rw [mem_ball_zero_iff,mem_Ioo]
  have hnorm : 0≤‖chord x y t‖ := norm_nonneg _
  have hs := chord_normSq hx hy t
  rw [normSq_eq_norm_sq] at hs
  constructor
  · intro ht
    have hprod : t*(t-1)*normSq (y-x)<0 := by nlinarith
    have htprod : t*(t-1)<0 := neg_of_mul_neg_left hprod hpos.le
    constructor
    · by_contra! h
      exact not_le_of_gt htprod (mul_nonneg_of_nonpos_of_nonpos h (by linarith))
    · by_contra! h
      exact not_le_of_gt (show 0>t*(t-1) from htprod) (mul_nonneg (by linarith : 0≤t) (sub_nonneg.mpr h))
  · rintro ⟨ht,ht1⟩
    have htprod : t*(t-1)*normSq (y-x)<0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr ht1)) hpos
    nlinarith

theorem chord_closed_ball {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y) :
    MapsTo (chord x y) (Icc 0 1) (closedBall 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he|h0
  · subst t;simpa [chord,mem_closedBall_zero_iff,hx]
  rcases eq_or_lt_of_le ht.2 with he|h1
  · subst t;simpa [chord,mem_closedBall_zero_iff,hy]
  exact ball_subset_closedBall ((chord_open_ball_iff hx hy hxy).2 ⟨h0,h1⟩)

/-- Imaginary part in normalized affine coordinates: zero precisely on
its full chord line. -/
def chordSide (x y z : ℂ) : ℝ := ((z-x)/(y-x)).im

theorem chordSide_chord {x y : ℂ} (hxy : x≠y) (t : ℝ) : chordSide x y (chord x y t)=0 := by
  simp [chordSide,chord,sub_ne_zero.mpr hxy.symm]

theorem chordSide_zero_on_ball {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y)
    (hz : z∈ball 0 1) (hSide : chordSide x y z=0) : z∈chord x y '' Ioo 0 1 := by
  let t := ((z-x)/(y-x)).re
  have he : (t:ℂ)=(z-x)/(y-x) := by
    apply Complex.ext <;> simp [t,chordSide] at hSide ⊢ <;> exact hSide.symm
  have he' : chord x y t=z := by
    unfold chord
    rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.symm)]
    ring
  exact ⟨t,(chord_open_ball_iff hx hy hxy).1 (he'.symm ▸ hz),he'⟩

theorem chordSide_combo {x y : ℂ} (hxy : x≠y) (u v : ℂ) (a b : ℝ) (hab : a+b=1) :
    chordSide x y (a • u+b • v)=a*chordSide x y u+b*chordSide x y v := by
  have hsum : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  have he : ((a:ℂ)*u+(b:ℂ)*v-x)/(y-x)=(a:ℂ)*((u-x)/(y-x))+(b:ℂ)*((v-x)/(y-x)) := by
    field_simp [sub_ne_zero.mpr hxy.symm]
    linear_combination x*hsum
  unfold chordSide
  rw [Complex.real_smul,Complex.real_smul,he]
  simp [Complex.mul_im]

/-- Nonzero-signed half-plane is convex; the closed opposite half-plane
is convex as well. -/
theorem chordSide_positive_convex {x y : ℂ} (hxy : x≠y) (σ : ℝ) :
    Convex ℝ {z : ℂ | 0<σ*chordSide x y z} := by
  intro u hu v hv a b ha hb hab
  change 0<σ*chordSide x y u at hu
  change 0<σ*chordSide x y v at hv
  change 0<σ*chordSide x y (a • u+b • v)
  rw [chordSide_combo hxy u v a b hab,mul_add]
  by_cases h : a=0
  · subst a;have hb1 : b=1 := by linarith
    simpa [hb1] using hv
  · have hp : 0<a := lt_of_le_of_ne ha (Ne.symm h)
    nlinarith [mul_pos hp hu,mul_nonneg hb hv.le]

theorem chordSide_nonpositive_convex {x y : ℂ} (hxy : x≠y) (σ : ℝ) :
    Convex ℝ {z : ℂ | σ*chordSide x y z≤0} := by
  intro u hu v hv a b ha hb hab
  change σ*chordSide x y u≤0 at hu
  change σ*chordSide x y v≤0 at hv
  change σ*chordSide x y (a • u+b • v)≤0
  rw [chordSide_combo hxy u v a b hab,mul_add]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hu,mul_nonpos_of_nonneg_of_nonpos hb hv]

/-- Any chosen side of a chord meeting the open disk also meets a
nonempty relatively open arc of the unit circle. -/
theorem chordSide_meets_circle {x y z : ℂ} (hxy : x≠y) (σ : ℝ)
    (hz : z∈ball (0:ℂ) 1) (hs : 0<σ*chordSide x y z) :
    ({w : ℂ | 0<σ*chordSide x y w}∩sphere 0 1).Nonempty := by
  by_contra hn
  have hSphere : sphere (0:ℂ) 1⊆{w | σ*chordSide x y w≤0} := by
    intro w hw
    change σ*chordSide x y w≤0
    by_contra! h
    exact hn ⟨w,h,hw⟩
  have hsub := convexHull_min hSphere (chordSide_nonpositive_convex hxy σ)
  rw [convexHull_sphere_eq_closedBall (0:ℂ) 1] at hsub
  exact not_le_of_gt hs (hsub (ball_subset_closedBall hz))

/-- A continuous extension of the actual conformal center component
chart is injective on the unit circle. A folded chord would enclose a
physical Jordan inside; fullness places this inside in the same Fatou
component. Entire half-disk side then maps inside the loop and produces
a constant nonempty boundary arc, impossible by holomorphic uniqueness. -/
theorem actual_center_boundary_injective {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (G : InternalCenterChart d p c) {H : ℂ→ℂ}
    (hH : ContinuousOn H (closedBall 0 1)) (hEq : EqOn H G.ψ (ball 0 1))
    (hCl : H '' closedBall 0 1=closure (fatouComponent d c 0))
    (hFr : H '' sphere 0 1=frontier (fatouComponent d c 0)) :
    InjOn H (sphere 0 1) := by
  let U := fatouComponent d c 0
  have hUo : IsOpen U := fatouComponent_isOpen d c 0
  have hInt : ∀ w∈ball (0:ℂ) 1,H w∈U := fun w hw=>hEq hw ▸ G.bij.mapsTo hw
  have hIntInj : InjOn H (ball 0 1) := by
    intro a ha b hb hab
    apply G.bij.injOn ha hb
    rwa [←hEq ha,←hEq hb]
  have hFront : ∀ w∈sphere (0:ℂ) 1,H w∈frontier U := fun w hw=>hFr ▸ mem_image_of_mem H hw
  have hFrontAway : ∀ w∈sphere (0:ℂ) 1,H w∉U := by
    intro w hw h
    have hi : H w∈interior U := by rwa [hUo.interior_eq]
    exact (hFront w hw).2 hi
  intro x hx y hy hxy
  by_contra hn
  have hxN := mem_sphere_zero_iff_norm.mp hx
  have hyN := mem_sphere_zero_iff_norm.mp hy
  let A := chord x y
  let γ := H ∘ A
  have hAcont : Continuous A := by unfold A chord;fun_prop
  have hA0 : A 0=x := by simp [A,chord]
  have hA1 : A 1=y := by simp [A,chord]
  have hAclosed := chord_closed_ball hxN hyN hn
  have hAopen : ∀ t∈Ioo (0:ℝ) 1,A t∈ball 0 1 := fun t ht=>(chord_open_ball_iff hxN hyN hn).2 ht
  have hγ : ContinuousOn γ (Icc 0 1) := hH.comp hAcont.continuousOn hAclosed
  have hγ0 : γ 0=H x := by simp [γ,hA0]
  have hγ1 : γ 1=H x := by simp [γ,hA1,←hxy]
  have hγInside : ∀ t∈Ioo (0:ℝ) 1,γ t∈U := fun t ht=>hInt _ (hAopen t ht)
  have hγInj : InjOn γ (Ico 0 1) := by
    intro a ha b hb he
    rcases eq_or_lt_of_le ha.1 with ha0|ha0
    · rcases eq_or_lt_of_le hb.1 with hb0|hb0
      · linarith
      · exfalso
        rw [←ha0,hγ0] at he
        exact hFrontAway x hx (he ▸ hγInside b ⟨hb0,hb.2⟩)
    · rcases eq_or_lt_of_le hb.1 with hb0|hb0
      · exfalso
        rw [←hb0,hγ0] at he
        exact hFrontAway x hx (he ▸ hγInside a ⟨ha0,ha.2⟩)
      · exact chord_inj hn (hIntInj (hAopen a ⟨ha0,ha.2⟩) (hAopen b ⟨hb0,hb.2⟩) he)
  let C := γ '' Icc (0:ℝ) 1
  have hC : IsJordanCurve C := TauCeti.isJordanCurve_image_Icc one_pos hγ (hγ0.trans hγ1.symm) hγInj
  have hCsub : C⊆closure U := by
    rintro _ ⟨t,ht,rfl⟩
    exact hCl ▸ mem_image_of_mem H (hAclosed ht)
  have hCmeet : (C∩U).Nonempty := by
    exact ⟨γ (1/2),mem_image_of_mem _ (by norm_num),hγInside _ (by norm_num)⟩
  let D := filledHull C\C
  have hDU : D⊆U := actual_jordan_inside_fatou_component hd hC hCsub hCmeet
  obtain ⟨v,hv⟩ := hC.nonempty_filledHull_sdiff
  obtain ⟨z,hz,hzv⟩ := G.bij.surjOn (hDU hv)
  have hzD : H z∈D := by rw [hEq hz,hzv];exact hv
  have hzNotC : H z∉C := hzD.2
  have hzSide : chordSide x y z≠0 := by
    intro he
    obtain ⟨t,ht,het⟩ := chordSide_zero_on_ball hxN hyN hn hz he
    apply hzNotC
    exact ⟨t,Ioo_subset_Icc_self ht,congrArg H het⟩
  let σ : ℝ := if 0<chordSide x y z then 1 else -1
  have hzSign : 0<σ*chordSide x y z := by
    dsimp [σ]
    split <;> rename_i h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.mp h) hzSide
  let V := {w : ℂ | 0<σ*chordSide x y w}
  have hV : IsOpen V := isOpen_lt continuous_const
    (continuous_const.mul (show Continuous (chordSide x y) by unfold chordSide; fun_prop))
  let W := V∩ball (0:ℂ) 1
  have hzW : z∈W := ⟨hzSign,hz⟩
  have hW : Convex ℝ W := (chordSide_positive_convex hn σ).inter (convex_ball 0 1)
  have hVsp := chordSide_meets_circle hn σ hz hzSign
  have hWavoid : H '' W⊆Cᶜ := by
    rintro _ ⟨w,hw,rfl⟩ ⟨t,ht,htw⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,hγ0] at htw
      exact hFrontAway x hx (htw ▸ hInt w hw.2)
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,hγ1] at htw
      exact hFrontAway x hx (htw ▸ hInt w hw.2)
    have he := hIntInj (hAopen t ⟨ht0,ht1⟩) hw.2 htw
    have hwS : 0<σ*chordSide x y w := hw.1
    rw [←he,show A t=chord x y t from rfl,chordSide_chord hn,mul_zero] at hwS
    exact (lt_irrefl _ hwS)
  have hWcon : IsPreconnected (H '' W) := hW.isPreconnected.image _ (hH.mono (fun w hw=>ball_subset_closedBall hw.2))
  have hWD : MapsTo H W D := by
    have h := hWcon.subset_connectedComponentIn (mem_image_of_mem H hzW) hWavoid
    rw [←hC.filledHull_sdiff_eq_connectedComponentIn hzD] at h
    exact fun w hw=>h (mem_image_of_mem H hw)
  have hWcl : closure W⊆closedBall 0 1 := closure_minimal (fun w hw=>ball_subset_closedBall hw.2) isClosed_closedBall
  have hWclmap := hWD.closure_of_continuousOn (hH.mono hWcl)
  have hConst : EqOn H (fun _=>H x) (V∩sphere 0 1) := by
    intro w hw
    have hwcl : w∈closure W := by
      have hwclBall : w∈closure (ball (0:ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hw.2
      apply mem_closure_iff_nhds.mpr
      intro S hS
      obtain ⟨a,ha,hb⟩ := mem_closure_iff_nhds.mp hwclBall (S∩V) (inter_mem hS (hV.mem_nhds hw.1))
      exact ⟨a,ha.1,ha.2,hb⟩
    have hHwcl : H w∈closure D := hWclmap hwcl
    have hHwNotD : H w∉D := fun h=>hFrontAway w hw.2 (hDU h)
    have hHwC : H w∈C := by
      rw [←hC.frontier_filledHull_sdiff];exact ⟨hHwcl,fun h=>hHwNotD (interior_subset h)⟩
    obtain ⟨t,ht,he⟩ := hHwC
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,hγ0] at he;exact he.symm
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,hγ1] at he;exact he.symm
    exact (hFrontAway w hw.2 (he ▸ hγInside t ⟨ht0,ht1⟩)).elim
  have hHolo : DifferentiableOn ℂ H (ball 0 1) := G.holo.congr hEq
  exact (TauCeti.not_eqOn_const_inter_sphere_of_injOn one_pos hV
    (hH.mono inter_subset_right) hHolo hIntInj hVsp (H x)) hConst

/-- A true superattracting critical Fatou closure is a Jordan disk.
Its genuine conformal Böttcher chart extends injectively onto the
closure, with boundary exactly the physical Jordan curve. -/
theorem actual_center_fatou_jordan {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (G : InternalCenterChart d p c) :
    ∃ H : ℂ→ℂ,ContinuousOn H (closedBall 0 1)∧EqOn H G.ψ (ball 0 1)∧
      BijOn H (closedBall 0 1) (closure (fatouComponent d c 0))∧
      IsJordanCurve (frontier (fatouComponent d c 0)) := by
  obtain ⟨H,hH,hEq,hCl,hFr⟩ := actual_internal_chart_closed_boundary hd hc G
  have hS := actual_center_boundary_injective hd G hH hEq hCl hFr
  have hH' : ContinuousOn H (closure (ball (0:ℂ) 1)) := by rwa [closure_ball _ one_ne_zero]
  have hS' : InjOn H (frontier (ball (0:ℂ) 1)) := by rwa [frontier_ball _ one_ne_zero]
  have hInj := TauCeti.injOn_closure_of_injOn_frontier isOpen_ball G.holo G.bij.injOn hH' hEq hS'
  rw [closure_ball _ one_ne_zero] at hInj
  have hJ : IsJordanCurve (frontier (fatouComponent d c 0)) := hFr ▸
    (isJordanCurve_sphere (0:ℂ) one_pos).image (hH.mono sphere_subset_closedBall) hS
  exact ⟨H,hH,hEq,⟨hCl ▸ mapsTo_image H _,hInj, hCl ▸ surjOn_image H _⟩,hJ⟩


end
end GeneralMultibrot.CenterBasinJordan
