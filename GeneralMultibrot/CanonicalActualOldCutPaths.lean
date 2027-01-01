/-
Private general-degree Multibrot. Actual arbitrary-degree old-star rays
give finite-crossing representatives of every compact path class off
the old vertices. Positive Green ray arms are straightened in a true
injective Böttcher-coordinate box, not a schematic finite collection
of tame arcs. This is the finite-crossing input to AL 6.4.
-/
module
public import GeneralMultibrot.CanonicalFiniteCutPaths
public import GeneralMultibrot.ActualShiftedRayModel
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualOldStarMarks

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink

def oldPhaseUnion {d : ℕ} (hd : 2≤d) (c : ℂ) (X : Set ℂ) : Set ℂ :=
  ⋃ x∈X,phases d hd c x

lemma oldPhaseUnion_finite {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} (hX : X.Finite)
    (hRep : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖) :
    (oldPhaseUnion hd c X).Finite := by
  apply hX.biUnion
  intro x hx
  obtain ⟨p,hp,hμ⟩ := hRep x hx
  exact (full_phases_finite_nonempty hd hc hp hμ).1

/-- On any actual positive-height external coordinate, the old-cut
condition is exactly membership in the complete finite old phase set. -/
theorem actual_old_cut_phase_iff {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} {t θ : ℝ} (ht : 0<t) :
    physicalStrip hd c (t,θ)∈oldCuts d hd c X↔phaseAngle θ∈oldPhaseUnion hd c X := by
  rw [physicalStrip_eq_angle_ray]
  constructor
  · intro he
    obtain ⟨x,hx,hStar⟩ := mem_iUnion₂.mp (show rayPt (chi d hd) c (phaseAngle θ) t∈oldCuts d hd c X from he)
    obtain ⟨u,hu,hR⟩ := mem_iUnion₂.mp hStar
    -- Expand the star at the chosen old vertex.
    rcases hR with hC|⟨s,hs,hEq⟩
    · have hxK := (isClosed_filledJuliaSet hd c).frontier_subset
        (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
      exact False.elim (ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle θ) ht (hC.symm ▸ hxK))
    · have hG := congrArg (greenPotential d c) hEq
      rw [ray_green hd (globalChart d hd) hc (norm_phaseAngle θ) ht,
        ray_green hd (globalChart d hd) hc hu.1 hs] at hG
      subst s
      have hPhi := congrArg (globalPhi d hd c) hEq
      rw [ray_phi hd (globalChart d hd) hc (norm_phaseAngle θ) ht,
        ray_phi hd (globalChart d hd) hc hu.1 ht] at hPhi
      have hEqPhase := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos t).ne') hPhi
      exact mem_iUnion₂.mpr ⟨x,hx,hEqPhase.symm ▸ hu⟩
  · intro he
    obtain ⟨x,hx,hu⟩ := mem_iUnion₂.mp he
    exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨phaseAngle θ,hu,Or.inr ⟨t,ht,rfl⟩⟩⟩

/-- Finite physical phases isolate each actual lifted angle in an
ordinary real phase interval. -/
theorem actual_old_phase_isolated {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} (hFin : (oldPhaseUnion hd c X).Finite) {θ : ℝ}
    (hθ : phaseAngle θ∈oldPhaseUnion hd c X) :
    ∃ δ>0,δ<1/4∧∀ s∈Ioo (θ-δ) (θ+δ),
      phaseAngle s∈oldPhaseUnion hd c X↔s=θ := by
  let A := oldPhaseUnion hd c X\{phaseAngle θ}
  have hAc : IsClosed A := (hFin.subset sdiff_subset : A.Finite).isClosed
  have hcont : Continuous phaseAngle := by unfold phaseAngle;fun_prop
  have hN : ∀ᶠ s in 𝓝 θ,phaseAngle s∉A :=
    hcont.continuousAt.eventually (hAc.isOpen_compl.mem_nhds (fun he=>he.2 rfl))
  obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.mp hN
  let δ := min r (1/4)/2
  have hδ : 0<δ := half_pos (lt_min hr (by norm_num))
  have hδr : δ<r := (half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_left _ _)
  have hδ1 : δ<1/4 := (half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_right _ _)
  refine ⟨δ,hδ,hδ1,?_⟩
  intro s hs
  constructor
  · intro hS
    have hball : s∈ball θ r := by rw [Metric.mem_ball,Real.dist_eq];exact (abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)
    have he : phaseAngle s=phaseAngle θ := by
      by_contra hn
      exact hrA hball ⟨hS,hn⟩
    have hp : physicalStrip hd c (1,θ)=physicalStrip hd c (1,s) := by
      rw [physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,he]
    obtain ⟨_,j,hj⟩ := (physicalStrip_fibers hd hc (q:=(1,θ)) (q':=(1,s))
      (by norm_num) (by norm_num)).mp hp
    have hJ : (-1:ℝ)<j∧(j:ℝ)<1 := by
      change s=θ+j at hj
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hJZ : (-1:ℤ)<j∧j<1 := by exact_mod_cast hJ
    have e : j=0 := by omega
    simpa [e] using hj
  · rintro rfl;exact hθ

/-- A real planar open injective chart for an actual cut, restricted to
the given open physical surface. The genuine homeomorphism is built
from the continuous open bijection, not assumed. -/
theorem localCutChart_of_planar {U C V : Set ℂ} {F : ℂ→ℂ} {θ : ℝ}
    (hV : IsOpen V) (hVc : Convex ℝ V) (hFc : ContinuousOn F V) (hFi : InjOn F V)
    (hFo : ∀ S,IsOpen S→S⊆V→IsOpen (F '' S)) (hFU : F '' V⊆U)
    (hCut : ∀ z∈V,F z∈C↔z.im=θ) (x : U) (hx : (x:ℂ)∈F '' V) :
    ∃ M : LocalCutChart ((Subtype.val : U→ℂ)⁻¹' C),x∈M.U := by
  let W : Set U := (Subtype.val : U→ℂ)⁻¹' (F '' V)
  have hW : IsOpen W := (hFo V hV subset_rfl).preimage continuous_subtype_val
  let f : V→W := fun v=>⟨⟨F v,hFU (mem_image_of_mem F v.2)⟩,mem_image_of_mem F v.2⟩
  have hBij : Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      exact hFi a.2 b.2 (congrArg (fun w : W=>((w:U):ℂ)) he)
    · intro w
      obtain ⟨v,hv,he⟩ := w.2
      exact ⟨⟨v,hv⟩,Subtype.ext (Subtype.ext he)⟩
  have hcont : Continuous f :=
    (((continuousOn_iff_continuous_domRestrict.mp hFc).subtype_mk _).subtype_mk _)
  have hopen : IsOpenMap f := by
    intro O hO
    let T := F '' ((Subtype.val : V→ℂ) '' O)
    have hTo : IsOpen T := hFo _ (hV.isOpenMap_subtype_val _ hO) (by rintro _ ⟨v,_,rfl⟩;exact v.2)
    have he : f '' O=(fun w : W=>((w:U):ℂ))⁻¹' T := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨v,⟨v',hv',rfl⟩,he⟩
        exact ⟨v',hv',Subtype.ext (Subtype.ext he)⟩
    rw [he]
    exact hTo.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let E : V ≃ₜ W := (Equiv.ofBijective f hBij).toHomeomorphOfContinuousOpen hcont hopen
  refine ⟨⟨W,V,hW,hV,hVc,E.symm,θ,?_⟩,hx⟩
  intro w
  have he : F (E.symm w)=((w:U):ℂ) := congrArg (fun w : W=>((w:U):ℂ)) (E.apply_symm_apply w)
  change ((w:U):ℂ)∈C↔((E.symm w:V):ℂ).im=θ
  rw [←he]
  exact hCut _ (E.symm w).2

/-- Each point off the old marked vertices has a genuine local
straightening box for the complete old external-ray cut family. -/
theorem actual_old_star_flowbox {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X U : Set ℂ} (hX : X.Finite)
    (hRep : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hU : IsOpen U) (hUX : Disjoint U X) (x : U) :
    ∃ M : LocalCutChart ((Subtype.val : U→ℂ)⁻¹' oldCuts d hd c X),x∈M.U := by
  let C := oldCuts d hd c X
  have hC : IsClosed C := oldCuts_isClosed hd hc hX hRep
  by_cases hxC : (x:ℂ)∈C
  · have hxG : 0<greenPotential d c x := by
      obtain ⟨y,hy,hY⟩ := mem_iUnion₂.mp hxC
      obtain ⟨u,hu,hR⟩ := mem_iUnion₂.mp hY
      rcases hR with he|⟨t,ht,he⟩
      · exact False.elim (disjoint_left.mp hUX x.2 (he.symm ▸ hy))
      · rw [←he,ray_green hd (globalChart d hd) hc hu.1 ht];exact ht
    obtain ⟨p,hp,hpg,he⟩ := physicalStrip_onto hd hc hxG
    let F : ℂ→ℂ := fun z=>physicalStrip hd c (z.re,z.im)
    let q : ℂ := Complex.equivRealProdCLM.symm p
    have hqRe : q.re=p.1 := by simp [q]
    have hqIm : q.im=p.2 := by simp [q]
    have hqF : F q=x := by rw [show F q=physicalStrip hd c p by simp [F,hqRe,hqIm]];exact he
    have hPhase : phaseAngle p.2∈oldPhaseUnion hd c X := (actual_old_cut_phase_iff hd hc hp).mp (he.symm ▸ hxC)
    obtain ⟨δ,hδ,hδ1,hPhaseBox⟩ := actual_old_phase_isolated hd hc (oldPhaseUnion_finite hd hc hX hRep) hPhase
    have hFcont : ContinuousOn F {z : ℂ|0<z.re} :=
      (continuousOn_physicalStrip hd hc).comp (by fun_prop) (fun _ hz=>hz)
    have hqPos : q∈{z : ℂ|0<z.re} := by change 0<q.re;rw [hqRe];exact hp
    have hFU : F ⁻¹' U∈𝓝 q := (hFcont.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds hqPos)).preimage_mem_nhds
      (hU.mem_nhds (hqF.symm ▸ x.2))
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hFU
    let ε := min r (min p.1 δ)/2
    have hε : 0<ε := half_pos (lt_min hr (lt_min hp hδ))
    have hεr : ε<r := (half_lt_self (lt_min hr (lt_min hp hδ))).trans_le (min_le_left _ _)
    have hεp : ε<p.1 := (half_lt_self (lt_min hr (lt_min hp hδ))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hεδ : ε<δ := (half_lt_self (lt_min hr (lt_min hp hδ))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let V := ball q ε
    have hNear {z : ℂ} (hz : z∈V) : |z.re-p.1|<ε∧|z.im-p.2|<ε := by
      have hh : ‖z-q‖<ε := by simpa [V,Metric.mem_ball,Complex.dist_eq] using hz
      exact ⟨by simpa [sub_re,hqRe] using (abs_re_le_norm (z-q)).trans_lt hh,
        by simpa [sub_im,hqIm] using (abs_im_le_norm (z-q)).trans_lt hh⟩
    have hPos : V⊆{z:ℂ|0<z.re} := fun z hz=>by
      have h := abs_lt.mp (hNear hz).1
      change 0<z.re
      linarith
    have hInj : InjOn F V := by
      intro z hz w hw hEq
      have hh := (physicalStrip_fibers hd hc (hPos hz) (hPos hw)).mp hEq
      obtain ⟨hr',n,hn⟩ := hh
      have hz' := abs_lt.mp (hNear hz).2
      have hw' := abs_lt.mp (hNear hw).2
      have hn' : (-1:ℝ)<n∧(n:ℝ)<1 := by
        change w.im=z.im+n at hn
        exact ⟨by linarith,by linarith⟩
      have hnZ : (-1:ℤ)<n∧n<1 := by exact_mod_cast hn'
      have e : n=0 := by omega
      exact Complex.ext hr' (by simpa [e] using hn.symm)
    have hOpen : ∀ S : Set ℂ,IsOpen S→S⊆V→IsOpen (F '' S) := by
      intro S hS hSV
      let E := Complex.equivRealProdCLM.toHomeomorph
      have hEq : F '' S=physicalStrip hd c '' (E '' S) := by rw [image_image];rfl
      rw [hEq]
      exact physicalStrip_open_image hd hc (E.isOpenMap _ hS) (by rintro _ ⟨z,hz,rfl⟩;exact hPos (hSV hz))
    have hCut : ∀ z∈V,F z∈C↔z.im=p.2 := by
      intro z hz
      change physicalStrip hd c (z.re,z.im)∈C↔z.im=p.2
      rw [actual_old_cut_phase_iff hd hc (hPos hz)]
      have hh := abs_lt.mp (hNear hz).2
      exact hPhaseBox _ ⟨by linarith,by linarith⟩
    exact localCutChart_of_planar isOpen_ball (convex_ball _ _) (hFcont.mono hPos) hInj hOpen
      (by rintro _ ⟨z,hz,rfl⟩;exact hrU (ball_subset_ball hεr.le hz)) hCut x
      ⟨q,mem_ball_self hε,hqF⟩
  · obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp ((hU.inter hC.isOpen_compl).mem_nhds ⟨x.2,hxC⟩)
    let V := ball (x:ℂ) ε
    let θ := (x:ℂ).im+ε+1
    have hCut : ∀ z∈V,id z∈C↔z.im=θ := by
      intro z hz
      have h0 : z∉C := (hBall hz).2
      have hh : ‖z-(x:ℂ)‖<ε := by simpa [V,Metric.mem_ball,Complex.dist_eq] using hz
      have hab := abs_lt.mp ((abs_im_le_norm (z-(x:ℂ))).trans_lt hh)
      have h1 : z.im≠θ := by
        change z.im≠(x:ℂ).im+ε+1
        simp [sub_im] at hab
        linarith [hab.2]
      exact ⟨fun h=>False.elim (h0 h),fun h=>False.elim (h1 h)⟩
    have hVU : id '' V⊆U := by rintro _ ⟨z,hz,rfl⟩;exact (hBall hz).1
    exact localCutChart_of_planar (U:=U) (C:=C) (V:=V) (F:=id) (θ:=θ)
      isOpen_ball (convex_ball _ _) continuousOn_id (injOn_id V)
      (fun S hS _=>by simpa using hS) hVU hCut x ⟨x,mem_ball_self hε,rfl⟩

/-- Actual old-star finite crossing representative, in the same true
physical fixed-end homotopy class off the old vertices. -/
theorem actual_finite_old_star_crossing_path {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X U : Set ℂ} (hX : X.Finite)
    (hRep : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hU : IsOpen U) (hUX : Disjoint U X) {a b : U}
    (γ : Path a b) (ha : (a:ℂ)∉oldCuts d hd c X) :
    ∃ β : Path a b,γ.Homotopic β∧∃ B : Finset I,
      ∀ t,t∈B↔((β t:U):ℂ)∈oldCuts d hd c X := by
  classical
  obtain ⟨β,hh,hf⟩ := actual_finite_crossing_path
    (actual_old_star_flowbox hd hc hX hRep hU hUX) γ ha
  change {t : I|((β t:U):ℂ)∈oldCuts d hd c X}.Finite at hf
  exact ⟨β,hh,hf.toFinset,fun t=>hf.mem_toFinset⟩

end GeneralMultibrot.CanonicalIdeal
