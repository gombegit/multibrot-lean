/-
Actual ordinary interior crosscuts separate all distinct parameters
on the closure of a genuine hyperbolic component. Use the existing
closed normalized multiplier disk, d-adic directions (whose boundary
returns are parabolic), the actual periodic parameter rays, a genuine
simple chord and the checked proper-line Schoenflies theorem.
-/
module
public import GeneralMultibrot.FullFiberChordGeometry
public import GeneralMultibrot.FullFiberProperLineRange
public import GeneralMultibrot.FullFiberClosureReduction
public import GeneralMultibrot.DensityHyperbolicComponents
public import GeneralMultibrot.PrimitiveLineSimultaneous

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.FullFiberChordGeometry
open GeneralMultibrot.FullFiberProperLineRange
open GeneralMultibrot.FullFiberClosureReduction
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.DensityHyperbolicComponents
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLocalBranchSwitch
open GeneralMultibrot.FullFiberPeriodicPhase
open GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RouteSf
open GeneralMultibrot.PrimitiveLineSimultaneous

namespace GeneralMultibrot.FullFiberHyperbolicCrosscuts
set_option maxHeartbeats 3800000

/-- Signs of a continuous nonzero real function cannot change on a
preconnected set. -/
private theorem sign_agrees {S : Set ℂ} (hS : IsPreconnected S) {f : ℂ→ℝ}
    (hf : ContinuousOn f S) (hn : ∀ z∈S,f z≠0)
    {a b : ℂ} (ha : a∈S) (hb : b∈S) :
    (0<f a ↔ 0<f b) := by
  have hI := hS.image _ hf
  have hDis : Disjoint (Ioi (0:ℝ)) (Iio 0) := disjoint_left.2 fun z hz hz' =>
    lt_asymm hz hz'
  have hCov : f '' S ⊆ Ioi 0∪Iio 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (lt_or_gt_of_ne (hn z hz)).elim Or.inr Or.inl
  have hOne (x y : ℂ) (hx : x∈S) (hy : y∈S) (hxP : 0<f x) : 0<f y :=
    hI.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDis hCov
      ⟨f x,mem_image_of_mem _ hx,hxP⟩ (mem_image_of_mem _ hy)
  exact ⟨hOne a b ha hb,hOne b a hb ha⟩

private theorem chordSide_combo (u v x y : ℂ) {s t : ℝ} (hst : s+t=1) :
    chordSide u v (s•x+t•y)=s*chordSide u v x+t*chordSide u v y := by
  have he : (s:ℂ)+(t:ℂ)=1 := by exact_mod_cast hst
  have hEq : s•x+t•y-u=(s:ℂ)*(x-u)+(t:ℂ)*(y-u) := by
    simp only [Complex.real_smul]
    linear_combination u*he
  unfold chordSide
  rw [hEq,mul_add]
  simp [Complex.mul_im,Complex.mul_re]
  ring

private theorem chord_positive_convex (u v : ℂ) :
    Convex ℝ (closedBall (0:ℂ) 1∩{z|0<chordSide u v z}) := by
  intro x hx y hy s t hs ht hst
  refine ⟨(convex_closedBall (0:ℂ) 1) hx.1 hy.1 hs ht hst,?_⟩
  change 0<chordSide u v (s•x+t•y)
  rw [chordSide_combo u v x y hst]
  by_cases he : s=0
  · subst s
    simp only [zero_add] at hst
    simpa [hst] using hy.2
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm he)) hx.2)
      (mul_nonneg ht hy.2.le)

private theorem chord_negative_convex (u v : ℂ) :
    Convex ℝ (closedBall (0:ℂ) 1∩{z|chordSide u v z<0}) := by
  intro x hx y hy s t hs ht hst
  refine ⟨(convex_closedBall (0:ℂ) 1) hx.1 hy.1 hs ht hst,?_⟩
  change chordSide u v (s•x+t•y)<0
  rw [chordSide_combo u v x y hst]
  by_cases he : s=0
  · subst s
    simp only [zero_add] at hst
    simpa [hst] using hy.2
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm he)) hx.2)
      (mul_nonpos_of_nonneg_of_nonpos ht hy.2.le)

/-- A d-adic multiplier direction in the genuine normalized closed
disk has an actual rational external parameter ray landing at its
chart value. -/
private theorem dadic_multiplier_boundary_ray {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {F : ℂ→ℂ}
    (hrel : ∀ ζ∈closedBall (0:ℂ) 1,∃ z : ℂ,
      PeriodicPointOfPeriod d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1))
    {u : ℂ} (hu : ‖u‖=1) (hroot : ∃ m:ℕ,u^(d^m)=1) :
    ∃ v,RationalLanded E v (F u) := by
  obtain ⟨m,hm⟩ := hroot
  obtain ⟨z,hz,hμ⟩ := hrel u (mem_closedBall_zero_iff.2 hu.le)
  let k := d^m
  have hk : 0<k := pow_pos (by omega:0<d) _
  have hPer : PeriodicPointOfPeriod d (F u) z (p*k) := by
    refine ⟨Nat.mul_pos hz.1 hk,?_⟩
    exact (show IsPeriodicPt (criticalIter d (F u)) p z from hz.2).mul_const k
  have hMult : cycleMultiplier d (F u) z (p*k)=1 := by
    rw [cycleMultiplier_period_mul hz,hμ,←pow_mul,Nat.mul_comm (d-1) k,pow_mul,
      (show u^k=1 from hm),one_pow]
  obtain ⟨v,hv,hP,hL⟩ := parabolic_parameter_has_periodic_ray hd E hE hPer hMult
  exact ⟨v,periodic_landed_root_of_unity hd (show PeriodicLanded E (F u) v from ⟨hv,hP,hL⟩),hv,hL⟩

/-- Separation of distinct physical points in the closure of the
same actual attracting component by an ordinary full separation line. -/
theorem actual_closed_hyperbolic_separation {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c) :
    ClosedHyperbolicFullSeparation E := by
  intro H hH x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := hH
  have haHyp := ha
  rw [hyperbolicLocus_eq_iUnion] at ha
  obtain ⟨p,hp⟩ := mem_iUnion.1 ha
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hp
  obtain ⟨F,hF,hEq,hInj,hImg,hfront,hrel⟩ :=
    A.continuous_injective_closedDisk_extension hd hp
  let U := connectedComponentIn (hyperbolicLocus d) a
  let K := closedBall (0:ℂ) 1
  have hUo : IsOpen U := isOpen_hyperbolicComponent d a
  have hUcomp : ∃ w∈interior (multibrotSet d),
      U=connectedComponentIn (interior (multibrotSet d)) w :=
    ⟨a,attracting_mem_interior_multibrotSet hd haHyp,
      hyperbolicComponent_eq_interiorComponent hd haHyp⟩
  have hFball : F '' ball (0:ℂ) 1=U := by
    ext w
    constructor
    · rintro ⟨ζ,hζ,rfl⟩
      rw [hEq hζ]
      exact A.ψ_maps hζ
    · intro hw
      exact ⟨A.χ w,A.χ_maps hw,(hEq (A.χ_maps hw)).trans (A.right_inverse hw)⟩
  obtain ⟨s,hs,hFs⟩ := hImg.symm ▸ hx
  obtain ⟨t,ht,hFt⟩ := hImg.symm ▸ hy
  have hst : s≠t := fun h=>hne (hFs.symm.trans (h ▸ hFt))
  obtain ⟨u,v,hu,hv,huR,hvR,hsSide,htSide⟩ :=
    exists_dadic_chord_strict_opposite hd hs ht hst
  have huv : u≠v := by
    intro h
    rw [h] at hsSide
    simp [chordSide] at hsSide
  have huB : u∈K := mem_closedBall_zero_iff.2 hu.le
  have hvB : v∈K := mem_closedBall_zero_iff.2 hv.le
  have hrne : F u≠F v := fun h=>huv (hInj huB hvB h)
  obtain ⟨uR,hLu⟩ := dadic_multiplier_boundary_ray hd E hE hrel hu huR
  obtain ⟨vR,hLv⟩ := dadic_multiplier_boundary_ray hd E hE hrel hv hvR
  have huvR : uR≠vR := fun h=>hrne (tendsto_nhds_unique (h ▸ hLu.2.2) hLv.2.2)
  obtain ⟨α,hα⟩ := exists_real_angle hLu.2.1
  obtain ⟨β,hβ⟩ := exists_real_angle hLv.2.1
  let g : ℝ→ℂ := fun τ=>(1-τ)•u+τ•v
  have hg : Continuous g := by dsimp [g];fun_prop
  have hgK : MapsTo g (Icc 0 1) K := fun τ hτ =>
    (convex_closedBall (0:ℂ) 1) huB hvB (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have hgB : MapsTo g (Ioo 0 1) (ball (0:ℂ) 1) := fun τ hτ =>
    combo_mem_ball_of_ne huB hvB huv (sub_pos.2 hτ.2) hτ.1 (by ring)
  have hgI : InjOn g (Icc 0 1) := by
    intro i hi j hj he
    have h' : (i-j)•(v-u)=0 := by
      rw [smul_sub,sub_smul,sub_smul]
      simp only [g, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at he ⊢
      linear_combination he
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 huv.symm))
  let γ : ℝ→ℂ := F∘g
  have hγC : ContinuousOn γ (Icc 0 1) := hF.comp hg.continuousOn hgK
  have hγI : InjOn γ (Icc 0 1) := hInj.comp hgI hgK
  have hγU : MapsTo γ (Ioo 0 1) U := fun τ hτ =>
    hFball ▸ mem_image_of_mem _ (hgB hτ)
  have hγ0 : γ 0=F u := by simp [γ,g]
  have hγ1 : γ 1=F v := by simp [γ,g]
  let J : Path (F u) (F v) :=
    ⟨⟨fun τ : unitInterval=>γ τ,
       by exact hγC.restrict⟩,hγ0,hγ1⟩
  have hJI : Injective J := fun i j he=>Subtype.ext (hγI i.property j.property he)
  let S := γ '' Icc 0 1
  have hRange : range J=S := by
    ext w
    constructor
    · rintro ⟨τ,rfl⟩
      exact ⟨τ,τ.property,rfl⟩
    · rintro ⟨τ,hτ,rfl⟩
      exact ⟨⟨τ,hτ⟩,rfl⟩
  have hSegment : S=F '' segment ℝ u v := by
    rw [segment_eq_image,image_image]
    rfl
  have hSM : S⊆multibrotSet d := by
    intro w hw
    obtain ⟨τ,hτ,rfl⟩ := hw
    exact hyperbolicComponent_closure_subset_multibrot hd a
      (hImg ▸ mem_image_of_mem _ (hgK hτ))
  have hrM := hyperbolicComponent_closure_subset_multibrot hd a
    (hImg ▸ mem_image_of_mem _ huB)
  have hsM := hyperbolicComponent_closure_subset_multibrot hd a
    (hImg ▸ mem_image_of_mem _ hvB)
  obtain ⟨L,hL,hLrange⟩ := actual_two_distinct_rays_chord_proper_line_with_range
    hd E hrM hsM hrne (by rw [hβ];exact hLv.2.2)
    (by rw [hα];exact hLu.2.2) J hJI (hRange.symm ▸ hSM)
  let G := (closedRay E uR (F u)∪closedRay E vR (F v))∪S
  have hGL : range L=G := by
    rw [hLrange,hRange,closedParameterRay_eq_phase hd E,
      closedParameterRay_eq_phase hd E,hα,hβ,union_comm (closedRay E vR (F v)) (closedRay E uR (F u))]
  have hCut : SeparationLine E G := by
    refine separationLine_crosscut huvR hLu hLv ?_
    refine ⟨U,hUcomp,?_,?_,hrne,γ,hγC,hγI,hγ0,hγ1,hγU,rfl⟩
    · rw [←hfront]
      exact ⟨u,by rwa [mem_sphere,dist_zero_right],rfl⟩
    · rw [←hfront]
      exact ⟨v,by rwa [mem_sphere,dist_zero_right],rfl⟩
  obtain ⟨k,hk⟩ := RouteSf.line_std hL
  let f : ℂ→ℝ := fun z=>(k (F z)).im
  let φ : ℂ→ℝ := fun z=>(k z).im
  have hφC : Continuous φ := continuous_im.comp k.continuous
  have hfC : ContinuousOn f K := hφC.continuousOn.comp hF (mapsTo_univ _ _)
  have hAxis (z : ℂ) : φ z=0 ↔ z∈G := by
    constructor
    · intro he
      have he' : ((k z).re:ℂ)=k z:=Complex.ext (by simp) (by simpa [φ] using he.symm)
      rw [←hGL]
      exact ⟨(k z).re,k.injective ((hk _).trans he')⟩
    · intro hz
      obtain ⟨r,rfl⟩ := hGL.symm ▸ hz
      simp [φ,hk]
  have hGinter : multibrotSet d∩G=S := by
    unfold G
    rw [inter_union_distrib_left,inter_union_distrib_left,
      closedRay_inter_multibrot hd E hLu.2.1 hLu.2.2,
      closedRay_inter_multibrot hd E hLv.2.1 hLv.2.2,
      inter_eq_right.2 hSM]
    apply union_eq_right.2
    rintro z (hz|hz)
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,hγ0.trans hz.symm⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,hγ1.trans hz.symm⟩
  have hZero (z : ℂ) (hz : z∈K) : f z=0 ↔ chordSide u v z=0 := by
    have hzM := hyperbolicComponent_closure_subset_multibrot hd a
      (hImg ▸ mem_image_of_mem _ hz)
    change φ (F z)=0 ↔ chordSide u v z=0
    rw [hAxis,chordSide_zero_iff_segment hu hv huv hz]
    constructor
    · intro he
      have hzS : F z∈S := hGinter ▸ ⟨hzM,he⟩
      obtain ⟨w,hw,he'⟩ := hSegment ▸ hzS
      have hwK : w∈K := by
        rw [segment_eq_image] at hw
        obtain ⟨j,hj,rfl⟩ := hw
        exact hgK hj
      exact (hInj hwK hz he') ▸ hw
    · intro he
      exact Or.inr (hSegment.symm ▸ mem_image_of_mem _ he)
  have hMid : g (1/2)∈ball (0:ℂ) 1 := hgB (by norm_num)
  have hMidU : F (g (1/2))∈U := hFball ▸ mem_image_of_mem _ hMid
  have hMidG : F (g (1/2))∈G := Or.inr ⟨1/2,by norm_num,rfl⟩
  let e : Unit → (ℂ≃ₜℂ) := fun _=>k.symm
  have hLine : line e ()=G := by
    rw [line_eq_range,←hGL]
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,k.injective (by simp [e,hk])⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,k.injective (by simp [e,hk])⟩
  obtain ⟨⟨x₀,hx₀,x₀P⟩,⟨y₀,hy₀,y₀N⟩⟩ :=
    neighborhood_both_sides e hUo hMidU (hLine.symm ▸ hMidG)
  have hX0 : 0<φ x₀ := by simpa [positive,e,φ] using x₀P
  have hY0 : φ y₀<0 := by simpa [negative,e,φ] using y₀N
  obtain ⟨s₀,hs₀,hs₀F⟩ := hFball.symm ▸ hx₀
  obtain ⟨t₀,ht₀,ht₀F⟩ := hFball.symm ▸ hy₀
  have hs₀K := ball_subset_closedBall hs₀
  have ht₀K := ball_subset_closedBall ht₀
  have hs₀P : 0<f s₀ := by change 0<φ (F s₀);rwa [hs₀F]
  have ht₀N : f t₀<0 := by change φ (F t₀)<0;rwa [ht₀F]
  have hs₀Off : chordSide u v s₀≠0 := fun he=>(ne_of_gt hs₀P) ((hZero s₀ hs₀K).2 he)
  have ht₀Off : chordSide u v t₀≠0 := fun he=>(ne_of_lt ht₀N) ((hZero t₀ ht₀K).2 he)
  have hPosAgree {w z : ℂ} (hw : w∈K) (hz : z∈K)
      (hwP : 0<chordSide u v w) (hzP : 0<chordSide u v z) :
      (0<f w ↔ 0<f z) :=
    sign_agrees (chord_positive_convex u v).isPreconnected
      (hfC.mono inter_subset_left) (fun a ha he=>(ne_of_gt ha.2) ((hZero a ha.1).1 he))
      ⟨hw,hwP⟩ ⟨hz,hzP⟩
  have hNegAgree {w z : ℂ} (hw : w∈K) (hz : z∈K)
      (hwN : chordSide u v w<0) (hzN : chordSide u v z<0) :
      (0<f w ↔ 0<f z) :=
    sign_agrees (chord_negative_convex u v).isPreconnected
      (hfC.mono inter_subset_left) (fun a ha he=>(ne_of_lt ha.2) ((hZero a ha.1).1 he))
      ⟨hw,hwN⟩ ⟨hz,hzN⟩
  have hDiff : ¬ (0<f s ↔ 0<f t) := by
    intro he
    have hAll (w : ℂ) (hw : w∈K) (hwOff : chordSide u v w≠0) :
        (0<f w ↔ 0<f s) := by
      rcases lt_or_gt_of_ne hwOff with h|h
      · exact hNegAgree hw hs h hsSide
      · exact (hPosAgree hw ht h htSide).trans he.symm
    exact (not_lt_of_ge ht₀N.le) ((hAll t₀ ht₀K ht₀Off).2
      ((hAll s₀ hs₀K hs₀Off).1 hs₀P))
  have hxOff : x∉G := by
    intro h
    apply ne_of_lt hsSide
    apply (hZero s hs).1
    change φ (F s)=0
    rw [hFs]
    exact (hAxis x).2 h
  have hyOff : y∉G := by
    intro h
    apply ne_of_gt htSide
    apply (hZero t ht).1
    change φ (F t)=0
    rw [hFt]
    exact (hAxis y).2 h
  refine ⟨G,hCut,hxOff,hyOff,?_⟩
  intro hComp
  have hSign := sign_agrees
    (S:=connectedComponentIn Gᶜ x) isPreconnected_connectedComponentIn
    hφC.continuousOn
    (fun z hz h=>connectedComponentIn_subset _ _ hz ((hAxis z).1 h))
    (mem_connectedComponentIn hxOff) hComp
  exact hDiff (by simpa [f,φ,hFs,hFt] using hSign)

end GeneralMultibrot.FullFiberHyperbolicCrosscuts
