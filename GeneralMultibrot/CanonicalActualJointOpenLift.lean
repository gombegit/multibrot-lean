/-
Private general-degree Multibrot. Nonproper holomorphic local
immersion: an actual compact vertical lift extends holomorphically
to one OPEN neighborhood jointly in leaf and height. This does
not assume the immersion a covering or prescribe any additional
global lift. Local inverse germs glue because overlapping disks
with centers on the original segment meet on that same segment.
-/
module
public import GeneralMultibrot.CanonicalIdealA
public import GeneralMultibrot.UnboundedPLYLinearize

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalIdeal (local_lift_eq)
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
set_option maxHeartbeats 1600000

/-- Vertical coordinates are genuinely complex coordinates on the
base rectangle, not physical coordinates on an overlapped surface. -/
def linePt (x t:ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I

lemma linePt_continuous (x:ℝ):Continuous (linePt x) := by
  unfold linePt
  fun_prop

lemma linePt_im (x t:ℝ):(linePt x t).im=t:=by simp [linePt]

/-- Actual nearest vertical point in the compact segment is no
farther from any center on that segment than the original point. -/
lemma clipped_line_dist (x s t:ℝ) {u:ℝ} (hu:u∈Icc s t) (z:ℂ) :
    dist (linePt x (max s (min t z.im))) (linePt x u)≤dist z (linePt x u) := by
  have h1:max s (min t z.im)-u≤|z.im-u| := by
    rw [sub_le_iff_le_add]
    exact max_le (hu.1.trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((min_le_right _ _).trans (by linarith [le_abs_self (z.im-u)]))
  have h2:-(max s (min t z.im)-u)≤|z.im-u| := by
    have h3:u-|z.im-u|≤max s (min t z.im) :=
      (le_min (by linarith [hu.2,abs_nonneg (z.im-u)])
        (by linarith [neg_abs_le (z.im-u)])).trans (le_max_right _ _)
    linarith
  have ha:|max s (min t z.im)-u|≤|z.im-u|:=abs_le.mpr ⟨by linarith, h1⟩
  rw [dist_eq_norm,dist_eq_norm]
  have hL:‖linePt x (max s (min t z.im))-linePt x u‖^2=(max s (min t z.im)-u)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [linePt,pow_two]
  have hR:‖z-linePt x u‖^2=(z.re-x)^2+(z.im-u)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [linePt,pow_two]
  have hs:(max s (min t z.im)-u)^2≤(z.im-u)^2:=sq_le_sq.mpr ha
  nlinarith [sq_nonneg (z.re-x),norm_nonneg (linePt x (max s (min t z.im))-linePt x u),norm_nonneg (z-linePt x u)]

/-- Every true point of a compact actual lifted vertical segment
has a holomorphic local branch on a base disk which agrees on
ALL the original segment times in that disk. -/
theorem actual_local_segment_branch {D B:Set ℂ} (hD:IsOpen D) (hB:IsOpen B)
    {f q:ℂ→ℂ} (hf:DifferentiableOn ℂ f D) (hreg:∀ z∈D,deriv f z≠0)
    (hq:DifferentiableOn ℂ q B) {x s t:ℝ}
    (hline:∀ u∈Icc s t,linePt x u∈B)
    {a:ℝ→ℂ} (ha:ContinuousOn a (Icc s t))
    (haD:MapsTo a (Icc s t) D) (he:∀ u∈Icc s t,f (a u)=q (linePt x u))
    (u:ℝ) (hu:u∈Icc s t) :
    ∃ r>0,∃ k:ℂ→ℂ,ball (linePt x u) r⊆B∧
      DifferentiableOn ℂ k (ball (linePt x u) r)∧
      MapsTo k (ball (linePt x u) r) D∧
      (∀ z∈ball (linePt x u) r,f (k z)=q z)∧
      ∀ v∈Icc s t,linePt x v∈ball (linePt x u) r→k (linePt x v)=a v := by
  let ζ:=linePt x u
  have hζ:ζ∈B:=hline u hu
  have hA := (hf.analyticOnNhd hD) (a u) (haD hu)
  have hDer := (hf.differentiableAt (hD.mem_nhds (haD hu))).hasDerivAt
  obtain ⟨g,hg,hg0,_,hL,hR⟩:=exists_local_inverse hA (he u hu) hDer (hreg _ (haD hu))
  have hqA:AnalyticAt ℂ q ζ := hq.analyticOnNhd hB ζ hζ
  let k:=g∘q
  have hk:DifferentiableAt ℂ k ζ := hg.differentiableAt.comp ζ hqA.differentiableAt
  have hkA:AnalyticAt ℂ k ζ:=hg.comp hqA
  have hk0:k ζ=a u:=hg0
  have hLoc:∀ᶠ z in 𝓝 ζ,z∈B∧AnalyticAt ℂ k z∧k z∈D∧f (k z)=q z := by
    have a1:∀ᶠ z in 𝓝 ζ,z∈B := hB.mem_nhds hζ
    have a2 := hkA.eventually_analyticAt
    have a3:∀ᶠ z in 𝓝 ζ,k z∈D := hk.continuousAt (show D∈𝓝 (k ζ) by rw [hk0];exact hD.mem_nhds (haD hu))
    have a4 := hqA.continuousAt.eventually hR
    exact a1.and (a2.and (a3.and a4))
  have hReal:∀ᶠ v in 𝓝[Icc s t] u,k (linePt x v)=a v := by
    filter_upwards [ha u hu hL,self_mem_nhdsWithin] with v hv hvC
    change g (q (linePt x v))=a v
    rwa [←he v hvC]
  have hReal':∀ᶠ v in 𝓝 u,v∈Icc s t→k (linePt x v)=a v :=
    eventually_nhdsWithin_iff.mp hReal
  have hZ := (continuous_im.continuousAt (x:=ζ)).eventually (show
    ∀ᶠ v in 𝓝 ζ.im,v∈Icc s t→k (linePt x v)=a v from by simpa only [ζ,linePt_im] using hReal')
  obtain ⟨r,hr,hrP⟩:=Metric.eventually_nhds_iff_ball.mp (hLoc.and hZ)
  refine ⟨r,hr,k,fun z hz=>(hrP z hz).1.1,?_,fun z hz=>(hrP z hz).1.2.2.1,
    fun z hz=>(hrP z hz).1.2.2.2,?_⟩
  · intro z hz
    exact ((hrP z hz).1.2.1).differentiableAt.differentiableWithinAt
  · intro v hv hvB
    have he := (hrP (linePt x v) hvB).2
    simp only [linePt_im] at he
    exact he hv

/-- Exact jointly open continuation of a given compact true
vertical path lift. The source immersion need not be proper,
surjective, or even a covering. No global branch assumption. -/
theorem actual_joint_open_segment_lift {D B:Set ℂ} (hD:IsOpen D) (hB:IsOpen B)
    {f q:ℂ→ℂ} (hf:DifferentiableOn ℂ f D) (hreg:∀ z∈D,deriv f z≠0)
    (hq:DifferentiableOn ℂ q B) {x s t:ℝ} (hst:s≤t)
    (hline:∀ u∈Icc s t,linePt x u∈B)
    {a:ℝ→ℂ} (ha:ContinuousOn a (Icc s t))
    (haD:MapsTo a (Icc s t) D) (he:∀ u∈Icc s t,f (a u)=q (linePt x u)) :
    ∃ U:Set ℂ,IsOpen U∧U⊆B∧linePt x '' (Icc s t)⊆U∧
      ∃ k:ℂ→ℂ,DifferentiableOn ℂ k U∧MapsTo k U D∧
      (∀ z∈U,f (k z)=q z)∧∀ u∈Icc s t,k (linePt x u)=a u := by
  classical
  let J:=Icc s t
  choose r hr k hkB hkDiff hkD hkP hkReal using fun u:J=>
    actual_local_segment_branch hD hB hf hreg hq hline ha haD he u.1 u.2
  let V:=fun u:J=>ball (linePt x u.1) (r u)
  have hCompat (u v:J) : EqOn (k u) (k v) (V u∩V v) := by
    by_cases hN:(V u∩V v).Nonempty
    · obtain ⟨z,hz₁,hz₂⟩:=hN
      let w:=max s (min t z.im)
      have hw:w∈J:=⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩
      have hw₁:linePt x w∈V u := (clipped_line_dist x s t u.2 z).trans_lt hz₁
      have hw₂:linePt x w∈V v := (clipped_line_dist x s t v.2 z).trans_lt hz₂
      have h0:k u (linePt x w)=k v (linePt x w):=
        (hkReal u w hw hw₁).trans (hkReal v w hw hw₂).symm
      refine local_lift_eq (q:=f) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        ((hkDiff u).continuousOn.mono inter_subset_left)
        ((hkDiff v).continuousOn.mono inter_subset_right) ?_ ?_ ⟨hw₁,hw₂⟩ h0
      · intro z hz
        have hzD:=hkD u hz.1
        have hAt:=hf.differentiableAt (hD.mem_nhds hzD)
        have hAA:AnalyticAt ℂ f (k u z):=hf.analyticOnNhd hD _ hzD
        obtain ⟨g,_,_,_,hL,_⟩:=exists_local_inverse hAA rfl hAt.hasDerivAt (hreg _ hzD)
        obtain ⟨ε,hε,hInv⟩:=Metric.eventually_nhds_iff_ball.mp hL
        refine ⟨ball (k u z) ε,isOpen_ball,mem_ball_self hε,?_⟩
        intro a ha b hb heq
        exact (hInv a ha).symm.trans ((congrArg g heq).trans (hInv b hb))
      · intro z hz
        exact (hkP u z hz.1).trans (hkP v z hz.2).symm
    · intro z hz
      exact False.elim (hN ⟨z,hz⟩)
  let U:=⋃ u:J,V u
  have hUo:IsOpen U:=isOpen_iUnion fun _=>isOpen_ball
  have hUB:U⊆B:=iUnion_subset hkB
  have hLineU:linePt x '' J⊆U:=by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,mem_ball_self (hr _)⟩
  let K:ℂ→ℂ:=fun z=>if hz:z∈U then k (Classical.choose (mem_iUnion.mp hz)) z else 0
  have hGlue (u:J) : EqOn K (k u) (V u) := by
    intro z hz
    have hzU:z∈U:=mem_iUnion.mpr ⟨u,hz⟩
    rw [show K z=k (Classical.choose (mem_iUnion.mp hzU)) z from dite_eq_left hzU]
    exact hCompat _ u ⟨Classical.choose_spec (mem_iUnion.mp hzU),hz⟩
  refine ⟨U,hUo,hUB,hLineU,K,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu⟩:=mem_iUnion.mp hz
    have hEq:K=ᶠ[𝓝 z]k u:=(hGlue u).eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)
    exact (((hkDiff u).differentiableAt (isOpen_ball.mem_nhds hu)).congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro z hz
    obtain ⟨u,hu⟩:=mem_iUnion.mp hz
    rw [hGlue u hu]
    exact hkD u hu
  · intro z hz
    obtain ⟨u,hu⟩:=mem_iUnion.mp hz
    rw [hGlue u hu]
    exact hkP u z hu
  · intro u hu
    have hz:linePt x u∈V ⟨u,hu⟩:=mem_ball_self (hr _)
    exact (hGlue ⟨u,hu⟩ hz).trans (hkReal ⟨u,hu⟩ u hu hz)

end GeneralMultibrot.CanonicalJointOpenLift
