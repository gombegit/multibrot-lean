/-
Actual annular chart of an analytic embedded closed disk inside an ordinary
round disk, with exact inner collar marking and analytic angular boundary.
-/
module
public import GeneralMultibrot.ActualAnnularAnalyticLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.AnalyticStripReflectionBound
noncomputable section
namespace GeneralMultibrot.ActualAnalyticDiskRing
set_option maxHeartbeats 1000000

/-- A holomorphically embedded closed disk has full complement
and genuine nonempty interior; no ambient extension is assumed. -/
theorem analytic_disk_full {m:ℂ→ℂ} {r:ℝ} (hr:1<r)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r)) :
    let K:=m '' closedBall 0 1
    IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧ K.Nontrivial := by
  dsimp only
  let W := m '' ball 0 1
  let K := m '' closedBall 0 1
  have hB : ball (0:ℂ) 1⊆ball 0 r := ball_subset_ball hr.le
  have hclB : closedBall (0:ℂ) 1⊆ball 0 r := closedBall_subset_ball hr
  have hcont : ContinuousOn m (closure (ball 0 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact hm.continuousOn.mono hclB
  have hKcomp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hm.continuousOn.mono hclB)
  have hKc : IsPreconnected K := (convex_closedBall (0:ℂ) 1).isPreconnected.image _ (hm.continuousOn.mono hclB)
  have hWo : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    isOpen_ball (hm.mono hB) (hi.mono hB)
  have hcl := TauCeti.image_closure_eq_closure_image isBounded_ball hcont (fun _ _=>rfl)
  rw [closure_ball _ one_ne_zero] at hcl
  have hFr := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball
    (hm.mono hB) (hi.mono hB) hcont (fun _ _=>rfl)
  rw [frontier_ball _ one_ne_zero] at hFr
  have hJ : TauCeti.IsJordanCurve (frontier W) := hFr ▸
    (TauCeti.isJordanCurve_sphere (0:ℂ) one_pos).image
      (hm.continuousOn.mono (sphere_subset_closedBall.trans hclB)) (hi.mono (sphere_subset_closedBall.trans hclB))
  have hWb : IsBounded W := hKcomp.isBounded.subset (image_mono ball_subset_closedBall)
  have hKfill : K=TauCeti.filledHull (frontier W) := by
    calc
      K=closure W := hcl
      _=closure (TauCeti.filledHull (frontier W)\frontier W) :=
        congrArg closure (hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hWo hWb)
      _=TauCeti.filledHull (frontier W) := hJ.closure_filledHull_sdiff
  have hfull : IsPreconnected Kᶜ := by
    rw [hKfill]
    exact (TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      hJ.isCompact.isBounded).isPreconnected
  have hKn : K.Nontrivial := by
    refine ⟨m 0, mem_image_of_mem _ (by simp), m 1, mem_image_of_mem _ (by simp), ?_⟩
    exact fun he=>zero_ne_one (hi (hclB (by simp)) (hclB (by simp)) he)
  exact ⟨hKcomp,hKc,hfull,hKn⟩

theorem annular_exp_norm (z:ℂ) : ‖annularExp z‖=Real.exp (2*Real.pi*z.re) := by
  simp [annularExp,Complex.norm_exp,Complex.mul_re]

/-- Physical inner collar holomorphic on full logarithmic strip,
with uniform approach to compact embedded disk. -/
theorem actual_inner_disk_collar {m:ℂ→ℂ} {r ρ:ℝ} (hr:1<r) (hρ:0<ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ)) :
    ∃ b>0, Real.exp (2*Real.pi*b)=r ∧
      (let K:=m '' closedBall 0 1
       let E:=m ∘ annularExp
       DifferentiableOn ℂ E (verticalStrip b) ∧
       MapsTo E (verticalStrip b) (ball (0:ℂ) ρ \ K) ∧
       (∀z∈verticalStrip b,E (z+I)=E z) ∧
       (∀z∈verticalStrip b,∀w∈verticalStrip b,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I) ∧
       (∀s∈verticalStrip b,∃L,WindingWitness (fun t:ℝ=>E (s+(t:ℂ)*I)) (m 0) 1 L) ∧
       (∀O∈𝓝ˢ K,∃δ>0,∀z∈verticalStrip b,z.re<δ→E z∈O)) := by
  let b := Real.log r/(2*Real.pi)
  have hb : 0<b := div_pos (Real.log_pos hr) (by positivity)
  have hbr : Real.exp (2*Real.pi*b)=r := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 2*Real.pi≠0 by positivity),Real.exp_log (by linarith)]
  refine ⟨b,hb,hbr,?_⟩
  dsimp only
  let K := m '' closedBall 0 1
  let E := m ∘ annularExp
  have hEx : MapsTo annularExp (verticalStrip b) (ball (0:ℂ) r) := by
    intro z hz
    exact mem_ball_zero_iff.mpr (hbr ▸ (annularExp_maps hz).2)
  have hEd : DifferentiableOn ℂ E (verticalStrip b) := hm.comp
    (fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt) hEx
  have hEm : MapsTo E (verticalStrip b) (ball (0:ℂ) ρ\K) := by
    intro z hz
    refine ⟨hmap (hEx hz),?_⟩
    rintro ⟨w,hw,he⟩
    have hzEq : w=annularExp z := hi (closedBall_subset_ball hr hw) (hEx hz) he
    rw [hzEq] at hw
    exact (not_le_of_gt (annularExp_maps hz).1) (mem_closedBall_zero_iff.mp hw)
  have hp : ∀z∈verticalStrip b,E (z+I)=E z := by intro z hz; simp [E,annularExp_period]
  have hfib : ∀z∈verticalStrip b,∀w∈verticalStrip b,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I := by
    intro z hz w hw he
    exact annularExp_eq_imp_deck (hi (hEx hz) (hEx hw) he)
  have hW : ∀s∈verticalStrip b,∃L,WindingWitness (fun t:ℝ=>E (s+(t:ℂ)*I)) (m 0) 1 L :=
    fun s hs=>analytic_disk_winding (by linarith) hm hi hs hbr.le
  refine ⟨hEd,hEm,hp,hfib,hW,?_⟩
  intro O hO
  obtain ⟨O',hO',hKO',hOsub⟩ := mem_nhdsSet_iff_exists.mp hO
  let A := ball (0:ℂ) r ∩ m ⁻¹' O'
  have hAo : IsOpen A := hm.continuousOn.isOpen_inter_preimage isOpen_ball hO'
  have hKA : closedBall (0:ℂ) 1⊆A := fun z hz=>⟨closedBall_subset_ball hr hz,hKO' (mem_image_of_mem _ hz)⟩
  obtain ⟨η,hη,hThick⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open hAo hKA
  let δ := Real.log (1+η)/(2*Real.pi)
  have hδ : 0<δ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hδeq : Real.exp (2*Real.pi*δ)=1+η := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ (show 2*Real.pi≠0 by positivity),Real.exp_log (by linarith)]
  refine ⟨δ,hδ,?_⟩
  intro z hz hzδ
  have hzTh : annularExp z∈thickening η (closedBall (0:ℂ) 1) := by
    rw [thickening_closedBall hη zero_le_one]
    apply mem_ball_zero_iff.mpr
    rw [annular_exp_norm,add_comm η 1,←hδeq]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hzδ (by positivity))
  exact hOsub (hThick hzTh).2

/-- Pack actual true annular chart data without assuming either
analytic boundary extension. -/
structure DiskRingData (m:ℂ→ℂ) (ρ h:ℝ) (R:ℂ→ℂ) : Prop where
  cover : AnnularStripCover h (ball (0:ℂ) ρ\m '' closedBall 0 1) R
  surj : ∀y∈ball (0:ℂ) ρ\m '' closedBall 0 1,∃z∈verticalStrip h,R z=y
  fibers : ∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I
  winding : ∀q∈m '' closedBall 0 1,∀z∈verticalStrip h,
    ∃L,WindingWitness (fun t:ℝ=>R (z+(t:ℂ)*I)) q 1 L
  lowEnd : ∀O∈𝓝ˢ (m '' closedBall 0 1),∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O
  lowOnto : ∀t>0,∃O∈𝓝ˢ (m '' closedBall 0 1),
    O∩(ball (0:ℂ) ρ\m '' closedBall 0 1)⊆R '' verticalStrip (min t h)

theorem actual_disk_ring {m:ℂ→ℂ} {r ρ:ℝ} (hr:1<r) (hρ:0<ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ)) :
    ∃ R:ℂ→ℂ,∃ h:ℝ,DiskRingData m ρ h R := by
  obtain ⟨hK,hKc,hKf,hKn⟩ := analytic_disk_full hr hm hi
  have hKU : m '' closedBall 0 1⊆ball (0:ℂ) ρ := image_subset_iff.mpr
    (fun z hz=>hmap (closedBall_subset_ball hr hz))
  have hUs : IsSimplyConnected (ball (0:ℂ) ρ) :=
    (convex_ball _ _).isSimplyConnected ⟨0,mem_ball_self hρ⟩
  obtain ⟨R,h,A,hs,hf,hw,hl,ho⟩ := GeneralMultibrot.CanonicalFullContinuum.actual_annular_chart
    isOpen_ball hUs isBounded_ball hK hKc hKf hKn hKU
  exact ⟨R,h,⟨A,hs,hf,hw,hl,ho⟩⟩

end GeneralMultibrot.ActualAnalyticDiskRing
