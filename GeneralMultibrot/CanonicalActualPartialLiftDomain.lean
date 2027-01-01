/-
Private general-degree Multibrot. The actual maximal *initial*
vertical liftability locus of a nonproper unramified immersion is
open and the chosen lift is holomorphic there. The starting seed
is one genuine marked low-collar analytic branch. No assumption
that all leaves lift to full height; no physical projection is
mistaken for the coordinate on the intermediate source surface.
-/
module
public import GeneralMultibrot.CanonicalActualJointOpenLift
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalIdeal (local_lift_eq)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
set_option maxHeartbeats 1600000

lemma linePt_re (x t:ℝ):(linePt x t).re=x:=by simp [linePt]
lemma linePt_self (z:ℂ):linePt z.re z.im=z:=Complex.re_add_im z

/-- Actual low-collar family for a single marked base rectangle
and one unramified analytic immersion. The target rectangle's
holomorphic chart q is in target surface coordinates; the
initial branch seed is in SOURCE surface coordinates. -/
structure MarkedInitialLift (X:ℝ) (q f:ℂ→ℂ) (D:Set ℂ) where
  Dopen:IsOpen D
  qdiff:DifferentiableOn ℂ q (Bx X)
  fdiff:DifferentiableOn ℂ f D
  fregular:∀ z∈D,deriv f z≠0
  L:Set ℂ
  Lopen:IsOpen L
  Lsub:L⊆Bx X
  seed:ℂ→ℂ
  seeddiff:DifferentiableOn ℂ seed L
  seedmaps:MapsTo seed L D
  seed_eq:∀ z∈L,f (seed z)=q z

namespace MarkedInitialLift
variable {X:ℝ} {f q:ℂ→ℂ} {D:Set ℂ} (A:MarkedInitialLift X q f D)

/-- Each actual lift is anchored to a genuine uniform initial
tail of the chosen low seed. Local uniformity is essential. -/
def LiftWitness (x t s:ℝ) (a:ℝ→ℂ) : Prop :=
  0<s∧s<t∧(∃ η>0,∀ x'∈ball x η,∀ y∈Ioc 0 s,linePt x' y∈A.L)∧
    ContinuousOn a (Icc s t)∧MapsTo a (Icc s t) D∧
    (∀ u∈Icc s t,f (a u)=q (linePt x u))∧a s=A.seed (linePt x s)

def Good : Set ℂ := {z|z∈Bx X∧∃ s:ℝ,∃ a:ℝ→ℂ,A.LiftWitness z.re z.im s a}

include A in
lemma local_inj (z:ℂ) (hz:z∈D) :
    ∃ V,IsOpen V∧z∈V∧InjOn f V := by
  have hAt := A.fdiff.differentiableAt (A.Dopen.mem_nhds hz)
  obtain ⟨g,_,_,_,hL,_⟩:=exists_local_inverse (A.fdiff.analyticOnNhd A.Dopen z hz)
    (b:=f z) rfl hAt.hasDerivAt (A.fregular z hz)
  obtain ⟨ε,hε,hInv⟩:=Metric.eventually_nhds_iff_ball.mp hL
  exact ⟨ball z ε,isOpen_ball,mem_ball_self hε,fun u hu v hv e=>
    (hInv u hu).symm.trans ((congrArg g e).trans (hInv v hv))⟩

/-- Any two genuine lifts of the SAME marked initial leaf
must agree at their common terminal height, even if their
chosen seed heights are different. -/
theorem witness_endpoint_unique {x t s r:ℝ} {a b:ℝ→ℂ}
    (ha:A.LiftWitness x t s a) (hb:A.LiftWitness x t r b) :
    a t=b t := by
  wlog hsr:s≤r generalizing s r a b
  · exact (this hb ha (le_of_not_ge hsr)).symm
  rcases ha with ⟨hs,hst,haLow,haC,haD,haEq,ha0⟩
  rcases hb with ⟨hr,hrt,⟨ε,hε,hbLow⟩,hbC,hbD,hbEq,hb0⟩
  have hSub:Icc s r⊆Icc s t:=Icc_subset_Icc_right hrt.le
  have hL:MapsTo (linePt x) (Icc s r) A.L:=by
    intro u hu
    exact hbLow x (mem_ball_self hε) u ⟨hs.trans_le hu.1,hu.2⟩
  have hEq:=local_lift_eq (q:=f) (convex_Icc s r).isPreconnected
    (haC.mono hSub) (A.seeddiff.continuousOn.comp (linePt_continuous x).continuousOn hL)
    (fun u hu=>A.local_inj _ (haD (hSub hu)))
    (fun u hu=>(haEq u (hSub hu)).trans (A.seed_eq _ (hL hu)).symm)
    (show s∈Icc s r from ⟨le_rfl,hsr⟩) ha0
  have hSub':Icc r t⊆Icc s t:=Icc_subset_Icc_left hsr
  have hEq':=local_lift_eq (q:=f) (convex_Icc r t).isPreconnected
    (haC.mono hSub') hbC (fun u hu=>A.local_inj _ (haD (hSub' hu)))
    (fun u hu=>(haEq u (hSub' hu)).trans (hbEq u hu).symm)
    (show r∈Icc r t from ⟨le_rfl,hrt.le⟩)
    ((hEq r ⟨hsr,le_rfl⟩).trans hb0.symm)
  exact hEq' t ⟨hrt.le,le_rfl⟩

/-- Endpoint map on actual liftability, chosen from genuinely
existing marked branch continuations. -/
def endpoint (z:ℂ):ℂ := by
  classical
  exact if hz:z∈A.Good then
    (Classical.choose (Classical.choose_spec hz.2)) z.im else 0

theorem endpoint_eq {x t s:ℝ} {a:ℝ→ℂ}
    (hz:linePt x t∈A.Good) (ha:A.LiftWitness x t s a) :
    A.endpoint (linePt x t)=a t := by
  classical
  unfold endpoint
  rw [dite_eq_left hz]
  have hW:=Classical.choose_spec (Classical.choose_spec hz.2)
  have he:=A.witness_endpoint_unique hW (show A.LiftWitness (linePt x t).re (linePt x t).im s a by
    simpa only [linePt_re,linePt_im] using ha)
  simpa only [linePt_im] using he

theorem endpoint_maps_eq {z:ℂ} (hz:z∈A.Good) :
    A.endpoint z∈D∧f (A.endpoint z)=q z := by
  obtain ⟨hzB,s,a,ha⟩:=hz
  have hzG:z∈A.Good:=⟨hzB,s,a,ha⟩
  have hEq:A.endpoint z=a z.im:=by
    have hZ:linePt z.re z.im∈A.Good:=by simpa only [linePt_self] using hzG
    simpa only [linePt_self] using A.endpoint_eq hZ ha
  rw [hEq]
  exact ⟨ha.2.2.2.2.1 ⟨ha.2.1.le,le_rfl⟩, (ha.2.2.2.2.2.1 z.im ⟨ha.2.1.le,le_rfl⟩).trans
    (congrArg q (linePt_self z))⟩

/-- Open jointly in the actual rectangular leaf/height
parameters, with a holomorphic local expression for the
endpoint on the ENTIRE open neighborhood. -/
theorem actual_good_joint_germ {x t:ℝ} (hz:linePt x t∈A.Good) :
    ∃ U:Set ℂ,IsOpen U∧linePt x t∈U∧U⊆A.Good∧
      ∃ k:ℂ→ℂ,DifferentiableOn ℂ k U∧EqOn A.endpoint k U := by
  obtain ⟨hzB,s,a,ha⟩:=hz
  simp only [linePt_re,linePt_im] at ha
  change (linePt x t).re∈Ioo 0 X∧(linePt x t).im∈Ioo (0:ℝ) 1 at hzB
  simp only [linePt_re,linePt_im] at hzB
  rcases ha with ⟨hs,hst,⟨η,hη,hLow⟩,haC,haD,haEq,ha0⟩
  have hline:∀ u∈Icc s t,linePt x u∈Bx X:=by
    intro u hu
    change (linePt x u).re∈Ioo 0 X ∧ (linePt x u).im∈Ioo 0 (1:ℝ)
    rw [linePt_re,linePt_im]
    exact ⟨hzB.1,hs.trans_le hu.1,hu.2.trans_lt hzB.2.2⟩
  obtain ⟨V,hVo,hVB,hVline,k,hk,hkD,hkEq,hkA⟩:=
    actual_joint_open_segment_lift A.Dopen (isOpen_Bx X) A.fdiff A.fregular A.qdiff hst.le
      hline haC haD haEq
  have hComp : IsCompact (linePt x '' Icc s t) := isCompact_Icc.image (linePt_continuous x)
  obtain ⟨ε,hε,hεV⟩:=hComp.exists_thickening_subset_open hVo hVline
  have hsV:linePt x s∈V:=hVline ⟨s,⟨le_rfl,hst.le⟩,rfl⟩
  have hsL:linePt x s∈A.L:=hLow x (mem_ball_self hη) s ⟨hs,le_rfl⟩
  have hsEq:k (linePt x s)=A.seed (linePt x s):=
    (hkA _ ⟨le_rfl,hst.le⟩).trans ha0
  obtain ⟨W,hWo,hsW,hWi⟩:=A.local_inj _ (hkD hsV)
  have hO:∀ᶠ w in 𝓝 (linePt x s),w∈V∩A.L∧k w∈W∧A.seed w∈W := by
    have h1:∀ᶠ w in 𝓝 (linePt x s),w∈V∩A.L :=(hVo.inter A.Lopen).mem_nhds ⟨hsV,hsL⟩
    have h2:∀ᶠ w in 𝓝 (linePt x s),k w∈W:=
      (hk.continuousOn.continuousAt (hVo.mem_nhds hsV)) (hWo.mem_nhds hsW)
    have h3:∀ᶠ w in 𝓝 (linePt x s),A.seed w∈W:=
      (A.seeddiff.continuousOn.continuousAt (A.Lopen.mem_nhds hsL)) (hWo.mem_nhds (hsEq ▸ hsW))
    exact h1.and (h2.and h3)
  obtain ⟨r,hr,hrW⟩:=Metric.eventually_nhds_iff_ball.mp hO
  let ρ:=min (η/2) (min (ε/3) (min r ((t-s)/2)))
  have hρ:0<ρ:=lt_min (half_pos hη) (lt_min (by positivity) (lt_min hr (half_pos (sub_pos.mpr hst))))
  let U:=ball (linePt x t) ρ
  have hU:U⊆V:=by
    intro z hzU
    apply hεV
    exact Metric.mem_thickening_iff.mpr ⟨linePt x t,⟨t,⟨hst.le,le_rfl⟩,rfl⟩,
      hzU.trans_le (show ρ≤ε from (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))⟩
  have hWit (z:ℂ) (hzU:z∈U):A.LiftWitness z.re z.im s (fun u=>k (linePt z.re u)) := by
    have hzr := (Complex.abs_re_le_norm (z-linePt x t)).trans_lt (by
      simpa [U,dist_eq_norm] using hzU)
    have hzi := (Complex.abs_im_le_norm (z-linePt x t)).trans_lt (by
      simpa [U,dist_eq_norm] using hzU)
    have hxr:|z.re-x|<ρ:=by simpa only [Complex.sub_re,linePt_re] using hzr
    have htr:|z.im-t|<ρ:=by simpa only [Complex.sub_im,linePt_im] using hzi
    have hρs:ρ≤(t-s)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hρe:ρ≤ε/3:=(min_le_right _ _).trans (min_le_left _ _)
    have hρr:ρ≤r:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hzS:s<z.im:=by linarith [neg_abs_le (z.im-t)]
    have hSeg:MapsTo (linePt z.re) (Icc s z.im) V:=by
      intro u hu
      apply hεV
      let v:=min u t
      have hv:v∈Icc s t:=⟨le_min hu.1 hst.le,min_le_right _ _⟩
      have hD₁:dist (linePt z.re u) (linePt x v)≤|z.re-x|+|u-v|:=by
        rw [dist_eq_norm,show linePt z.re u-linePt x v=((z.re-x:ℝ):ℂ)+((u-v:ℝ):ℂ)*I by
          simp [linePt,ofReal_sub];ring]
        exact (norm_add_le _ _).trans (by simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,le_refl])
      have hD₂:|u-v|<ρ:=by
        have h0:v≤u:=min_le_left _ _
        rw [abs_of_nonneg (sub_nonneg.mpr h0)]
        by_cases hu' : u≤t
        · simp [v,min_eq_left hu',hρ]
        · rw [show v=t from min_eq_right (le_of_not_ge hu')]
          linarith [hu.2,le_abs_self (z.im-t)]
      exact Metric.mem_thickening_iff.mpr ⟨linePt x v,⟨v,hv,rfl⟩,hD₁.trans_lt (by linarith)⟩
    have hsW' : linePt z.re s∈ball (linePt x s) r:=by
      rw [mem_ball,dist_eq_norm,show linePt z.re s-linePt x s=((z.re-x:ℝ):ℂ) by
        simp [linePt,ofReal_sub] <;> ring,norm_real,Real.norm_eq_abs]
      exact hxr.trans_le hρr
    have hP:=hrW _ hsW'
    have hPin:k (linePt z.re s)=A.seed (linePt z.re s):=
      hWi hP.2.1 hP.2.2 ((hkEq _ hP.1.1).trans (A.seed_eq _ hP.1.2).symm)
    refine ⟨hs,hzS,⟨η/2,half_pos hη,?_⟩,hk.continuousOn.comp (linePt_continuous _).continuousOn hSeg,
      hkD.comp hSeg,fun u hu=>hkEq _ (hSeg hu),hPin⟩
    intro x' hx' y hy
    apply hLow x' _ y hy
    rw [mem_ball,Real.dist_eq] at hx' ⊢
    have he:=abs_add_le (x'-z.re) (z.re-x)
    have he' : x'-z.re+(z.re-x)=x'-x:=by ring
    rw [he'] at he
    have hle:ρ≤η/2:=min_le_left _ _
    linarith
  refine ⟨U,isOpen_ball,mem_ball_self hρ,?_,k,hk.mono hU,?_⟩
  · intro z hzU
    exact ⟨hVB (hU hzU),s,_,hWit z hzU⟩
  · intro z hzU
    have hzG:linePt z.re z.im∈A.Good:=by rw [linePt_self];exact ⟨hVB (hU hzU),s,_,hWit z hzU⟩
    have he:=A.endpoint_eq hzG (hWit z hzU)
    simpa only [linePt_self] using he

/-- Genuinely verified open and holomorphic maximal positive
initial liftability locus; suitable to push the actual
rectangle leaf mass through an unramified immersion. -/
theorem actual_partial_lift_open_holomorphic :
    IsOpen A.Good∧A.Good⊆Bx X∧DifferentiableOn ℂ A.endpoint A.Good∧
      MapsTo A.endpoint A.Good D∧∀ z∈A.Good,f (A.endpoint z)=q z := by
  have hG (z:ℂ) (hz:z∈A.Good):∃ U:Set ℂ,IsOpen U∧z∈U∧U⊆A.Good∧
      ∃ k:ℂ→ℂ,DifferentiableOn ℂ k U∧EqOn A.endpoint k U:=by
    simpa only [linePt_self] using A.actual_good_joint_germ (x:=z.re) (t:=z.im) (by simpa only [linePt_self] using hz)
  have hGo:IsOpen A.Good:=isOpen_iff_mem_nhds.mpr fun z hz=>by
    obtain ⟨U,hU,hzU,hSub,_⟩:=hG z hz
    exact mem_of_superset (hU.mem_nhds hzU) hSub
  refine ⟨hGo,fun z hz=>hz.1,?_,fun z hz=>(A.endpoint_maps_eq hz).1,
    fun z hz=>(A.endpoint_maps_eq hz).2⟩
  intro z hz
  obtain ⟨U,hU,hzU,_,k,hk,hEq⟩:=hG z hz
  exact (((hk.differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq
    (hEq.eventuallyEq_of_mem (hU.mem_nhds hzU)))).differentiableWithinAt


/-- Genuine initial liftability is downward closed for every fixed
leaf. Initial points below the chosen anchor are filled directly
by the true low-collar branch, not by a new inverse choice. -/
theorem actual_good_downward {x t u:ℝ} (hz:linePt x t∈A.Good)
    (hu:0<u) (hut:u≤t) : linePt x u∈A.Good := by
  obtain ⟨hzB,s,a,ha⟩:=hz
  simp only [linePt_re,linePt_im] at ha
  change (linePt x t).re∈Ioo 0 X∧(linePt x t).im∈Ioo (0:ℝ) 1 at hzB
  simp only [linePt_re,linePt_im] at hzB
  have hB:linePt x u∈Bx X:=by
    change (linePt x u).re∈Ioo 0 X∧(linePt x u).im∈Ioo (0:ℝ) 1
    simp only [linePt_re,linePt_im]
    exact ⟨hzB.1,hu,hut.trans_lt hzB.2.2⟩
  simp only [Good,mem_ofPred_eq,linePt_re,linePt_im]
  rcases ha with ⟨hs,hst,⟨η,hη,hLow⟩,haC,haD,haEq,ha0⟩
  by_cases hsu:s<u
  · refine ⟨hB,s,a,hs,hsu,⟨η,hη,hLow⟩,haC.mono (Icc_subset_Icc_right hut),
      haD.mono (Icc_subset_Icc_right hut) subset_rfl,?_,ha0⟩
    intro v hv
    exact haEq v (Icc_subset_Icc_right hut hv)
  · have hus:u≤s:=le_of_not_gt hsu
    let b:=A.seed∘linePt x
    have hSeg:MapsTo (linePt x) (Icc (u/2) u) A.L := by
      intro v hv
      exact hLow x (mem_ball_self hη) v ⟨(half_pos hu).trans_le hv.1,hv.2.trans hus⟩
    have hLow':∀ x'∈ball x η,∀ y∈Ioc 0 (u/2),linePt x' y∈A.L:=by
      intro x' hx y hy
      exact hLow x' hx y ⟨hy.1,hy.2.trans ((half_le_self hu.le).trans hus)⟩
    exact ⟨hB,u/2,b,half_pos hu,half_lt_self hu,⟨η,hη,hLow'⟩,
      A.seeddiff.continuousOn.comp (linePt_continuous x).continuousOn hSeg,
      A.seedmaps.comp hSeg,fun v hv=>A.seed_eq _ (hSeg hv),rfl⟩

/-- A complete lifted positive-time leaf is measurable as a
countable intersection of the genuine open initial liftability
conditions at heights tending to 1. No assertion of uniform
terminal collar or boundary access is needed just for measurability. -/
theorem actual_complete_lift_measurable :
    MeasurableSet {x:ℝ|∀ y∈Ioo (0:ℝ) 1,linePt x y∈A.Good} := by
  have hGo: IsOpen A.Good:=A.actual_partial_lift_open_holomorphic.1
  let τ:ℕ→ℝ:=fun n=>1-1/((n:ℝ)+2)
  have hτ (n:ℕ):τ n∈Ioo (0:ℝ) 1:=by
    dsimp [τ]
    constructor
    · have hp:0<(n:ℝ)+2:=by positivity
      have hlt:1/((n:ℝ)+2)<1:= (div_lt_iff₀ hp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      linarith
    · have hp:0<1/((n:ℝ)+2):=by positivity
      linarith
  have hArch (y:ℝ) (hy:y<1):∃ n:ℕ,y≤τ n:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (1/(1-y))
    refine ⟨n,?_⟩
    dsimp [τ]
    have hp:0<1-y:=sub_pos.mpr hy
    have hden:0<(n:ℝ)+2:=by positivity
    have hN:1/(1-y)<(n:ℝ)+2:=by linarith
    have hProd:1<((n:ℝ)+2)*(1-y):=by
      have h := (div_lt_iff₀ hp).mp hN
      simpa [mul_comm] using h
    have hInv:1/((n:ℝ)+2)<1-y:=(div_lt_iff₀ hden).2 (by nlinarith)
    linarith
  have he: {x:ℝ|∀ y∈Ioo (0:ℝ) 1,linePt x y∈A.Good}=
      ⋂ n:ℕ,{x:ℝ|linePt x (τ n)∈A.Good}:=by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx n
      exact hx (τ n) (hτ n)
    · intro hx y hy
      obtain ⟨n,hn⟩:=hArch y hy.2
      exact A.actual_good_downward (hx n) hy.1 hn
  rw [he]
  apply MeasurableSet.iInter
  intro n
  exact (hGo.preimage (show Continuous (fun x:ℝ=>linePt x (τ n)) by unfold linePt;fun_prop)).measurableSet

end MarkedInitialLift
end GeneralMultibrot.CanonicalJointOpenLift
