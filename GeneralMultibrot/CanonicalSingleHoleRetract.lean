/-
Private general-degree Multibrot. A compact Schoenflies retract inside an
actual simply connected planar domain, fixing any prescribed compact subset
and sending its outside to a Jordan boundary disjoint from the marked hole.
The result uses the pinned, checked TauCeti Schoenflies theorem.
-/
module
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- A continuous self-map of the whole plane with image in U, fixing Q,
and mapping the exterior of the marked compact subset K into U\K. -/
theorem compact_avoiding_retract {U K Q : Set ℂ} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hUb : IsBounded U)
    (hK : IsCompact K) (hKU : K⊆U) (hQ : IsCompact Q) (hQU : Q⊆U)
    (hKne : K.Nonempty) :
    ∃ R : ℂ→ℂ, Continuous R ∧ MapsTo R Kᶜ (U\K) ∧ EqOn R id Q := by
  classical
  obtain ⟨a,ha⟩ := hKne
  have hUn : U≠univ := fun e=>NormedSpace.unbounded_univ ℝ ℂ (e ▸ hUb)
  obtain ⟨f,F⟩ := TauCeti.exists_isNormalizedRiemannMapOn hU hUs hUn (hKU ha)
  let g := invFunOn f U
  have gd : DifferentiableOn ℂ g (ball 0 1) := by
    have e := DifferentiableOn.invFunOn F.differentiableOn hU F.injOn
    rw [F.image_eq] at e
    exact e
  have gb : BijOn g (ball 0 1) U := F.bijOn.symm F.bijOn.invOn_invFunOn.symm
  have gF : ∀ z∈U,g (f z)=z := F.bijOn.invOn_invFunOn.1
  have fG : ∀ z∈ball (0:ℂ) 1,f (g z)=z := F.bijOn.invOn_invFunOn.2
  have hQK : IsCompact (f '' (K∪Q)) := (hK.union hQ).image_of_continuousOn
    (F.differentiableOn.continuousOn.mono (union_subset hKU hQU))
  have hQKn : (f '' (K∪Q)).Nonempty := (show (K∪Q).Nonempty from ⟨a,Or.inl ha⟩).image _
  obtain ⟨b,hb,hbm⟩ := hQK.exists_isMaxOn hQKn continuous_norm.continuousOn
  have hb1 : ‖b‖<1 := by
    obtain ⟨z,hz,rfl⟩ := hb
    exact mem_ball_zero_iff.mp (F.mapsTo (union_subset hKU hQU hz))
  let r := (1+‖b‖)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; linarith
  have hrb : ‖b‖<r := by dsimp [r]; linarith
  have hfr : ∀ z∈K∪Q,f z∈ball (0:ℂ) r := fun z hz=>
    mem_ball_zero_iff.mpr ((hbm (mem_image_of_mem f hz)).trans_lt hrb)
  let C := g '' sphere (0:ℂ) r
  let D₀ := g '' ball (0:ℂ) r
  let D₁ := g '' closedBall (0:ℂ) r
  have hsc : sphere (0:ℂ) r⊆ball 0 1 := sphere_subset_closedBall.trans
    (closedBall_subset_ball hr1)
  have hcb : closedBall (0:ℂ) r⊆ball 0 1 := closedBall_subset_ball hr1
  have hDU : D₁⊆U := fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    exact gb.mapsTo (hcb hw)
  have hD1c : IsCompact D₁ := (isCompact_closedBall _ _).image_of_continuousOn
    (gd.continuousOn.mono hcb)
  have hD0U : D₀⊆U := (image_mono ball_subset_closedBall).trans hDU
  have hD0 : D₀=U∩f⁻¹'ball (0:ℂ) r := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := hz
      have hw' := hcb (ball_subset_closedBall hw)
      exact ⟨gb.mapsTo hw',by change f (g w)∈ball _ _; rwa [fG _ hw']⟩
    · intro hz
      exact ⟨f z,hz.2,gF _ hz.1⟩
  have hD0o : IsOpen D₀ := by
    rw [hD0]
    exact F.differentiableOn.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hD0c : closure D₀⊆D₁ := closure_minimal (image_mono ball_subset_closedBall) hD1c.isClosed
  have hfrC : frontier D₀⊆C := fun z hz=>by
    have hD1 := hD0c (frontier_subset_closure hz)
    obtain ⟨w,hw,rfl⟩ := hD1
    refine ⟨w,?_,rfl⟩
    by_contra h
    have hb : w∈ball (0:ℂ) r := by
      rw [mem_closedBall_zero_iff] at hw; rw [mem_sphere_zero_iff_norm] at h
      exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hw h)
    exact hz.2 (by rw [hD0o.interior_eq]; exact mem_image_of_mem g hb)
  have hD0F : D₀⊆TauCeti.filledHull C := TauCeti.subset_filledHull_of_frontier_subset
    (hD1c.isBounded.subset (image_mono ball_subset_closedBall)) hfrC
  have hJC : TauCeti.IsJordanCurve C := (TauCeti.isJordanCurve_sphere (0:ℂ) hr).image
    (gd.continuousOn.mono hsc) (gb.injOn.mono hsc)
  have hCU : C⊆U := (image_mono sphere_subset_closedBall).trans hDU
  have hFU : TauCeti.filledHull C⊆U := (TauCeti.filledHull_mono hCU).trans (hUs.filledHull_subset hU)
  obtain ⟨e,hE,hEi,hEf⟩ := hJC.exists_homeomorph_image_sphere
  have hQ0 : K∪Q⊆D₀ := fun z hz=>⟨f z,hfr z hz,gF _ (union_subset hKU hQU hz)⟩
  have hFint : K∪Q⊆e '' ball (0:ℂ) 1 := fun z hz=>by
    rw [hEi]
    refine ⟨hD0F (hQ0 hz),?_⟩
    intro he
    obtain ⟨w,hw,rfl⟩ := he
    have hf := hfr (g w) hz
    rw [fG _ (hsc hw)] at hf
    exact sphere_disjoint_ball.le_bot ⟨hw,hf⟩
  let clip : ℂ→ℂ := fun z=>z/(max 1 ‖z‖:ℝ)
  have hmax (z : ℂ) : (0:ℝ)<max 1 ‖z‖ := one_pos.trans_le (le_max_left _ _)
  have hclip : Continuous clip := continuous_id.div
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    (fun z=>by exact_mod_cast (hmax z).ne')
  have clip_eq : ∀ z∈closedBall (0:ℂ) 1,clip z=z := fun z hz=>by
    dsimp [clip]
    rw [max_eq_left (mem_closedBall_zero_iff.mp hz),ofReal_one,div_one]
  have clip_mem : ∀ z,clip z∈closedBall (0:ℂ) 1 := fun z=>by
    dsimp only [clip]; rw [mem_closedBall_zero_iff,norm_div,norm_real,Real.norm_of_nonneg (hmax z).le,
      div_le_one (hmax z)]
    exact le_max_right _ _
  have clip_sphere : ∀ z∉closedBall (0:ℂ) 1,clip z∈sphere (0:ℂ) 1 := fun z hz=>by
    rw [mem_closedBall_zero_iff,not_le] at hz
    dsimp only [clip]; rw [mem_sphere_zero_iff_norm,norm_div,max_eq_right hz.le,norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (one_pos.trans hz).ne']
  let R : ℂ→ℂ := e ∘ clip ∘ e.symm
  have hRc : Continuous R := e.continuous.comp (hclip.comp e.symm.continuous)
  have hRm : ∀ z,R z∈e '' closedBall (0:ℂ) 1 := fun z=>
    ⟨clip (e.symm z),clip_mem _,rfl⟩
  have hRF : ∀ z∈e '' closedBall (0:ℂ) 1,R z=z := fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    simp [R,clip_eq _ hw]
  refine ⟨R,hRc,fun z hz=>⟨hFU (hEf ▸ hRm z),?_⟩,fun z hz=>hRF _
    (image_mono ball_subset_closedBall (hFint (Or.inr hz)))⟩
  by_cases hDz : z∈e '' closedBall (0:ℂ) 1
  · rwa [hRF _ hDz]
  · intro hk
    have h := hFint (Or.inl hk)
    obtain ⟨v,hv,he⟩ := h
    have hn : e.symm z∉closedBall (0:ℂ) 1 := fun e' =>hDz ⟨_,e',e.apply_symm_apply _⟩
    have he' : v=clip (e.symm z) := e.injective he
    rw [he'] at hv
    exact sphere_disjoint_ball.le_bot ⟨clip_sphere _ hn,hv⟩

end GeneralMultibrot.CanonicalFullContinuum
