/-
Descend the actual periodic closed-strip map through an ordinary compact
fundamental rectangle. This proves continuity on the entire closed round
annulus without making a branch cut at a seam.
-/
module
public import GeneralMultibrot.ActualRingBoundaryContinuation

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.AnalyticStripReflectionBound
noncomputable section
namespace GeneralMultibrot.ActualClosedAnnularQuotient
set_option maxHeartbeats 1000000

def closedAnnulus (b:ℝ) : Set ℂ := {w|1≤‖w‖ ∧ ‖w‖≤Real.exp (2*Real.pi*b)}

def normalizedLog (w:ℂ) : ℂ := Complex.log w/(2*(Real.pi:ℂ))

theorem annularExp_normalizedLog {w:ℂ} (hw:w≠0) :
    annularExp (normalizedLog w)=w := by
  unfold annularExp normalizedLog
  rw [mul_div_cancel₀ _ (show 2*(Real.pi:ℂ)≠0 from mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]
  exact Complex.exp_log hw

theorem normalizedLog_closed {b:ℝ} {w:ℂ} (hw:w∈closedAnnulus b) :
    normalizedLog w∈closedStripBand 0 b := by
  have hpos : 0<‖w‖ := by linarith [hw.1]
  have h1 : 0≤Real.log ‖w‖ := Real.log_nonneg hw.1
  have h2 : Real.log ‖w‖≤2*Real.pi*b := by
    exact (Real.log_le_iff_le_exp hpos).mpr hw.2
  have he : (normalizedLog w).re=Real.log ‖w‖/(2*Real.pi) := by
    unfold normalizedLog
    rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; ring]
    rw [Complex.div_ofReal_re,Complex.log_re]
  change 0≤(normalizedLog w).re ∧ (normalizedLog w).re≤b
  rw [he]
  exact ⟨div_nonneg h1 (by positivity),(div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr (by linarith)⟩

theorem annularExp_maps_closed {b:ℝ} {z:ℂ} (hz:z∈closedStripBand 0 b) :
    annularExp z∈closedAnnulus b := by
  change 1≤‖annularExp z‖ ∧ ‖annularExp z‖≤Real.exp (2*Real.pi*b)
  rw [annular_exp_norm]
  exact ⟨Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) hz.1),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 (by positivity))⟩

theorem closedStrip_add_int {b:ℝ} {z:ℂ} (hz:z∈closedStripBand 0 b) (n:ℤ) :
    z+(n:ℂ)*I∈closedStripBand 0 b := by
  change 0≤(z+(n:ℂ)*I).re ∧ (z+(n:ℂ)*I).re≤b
  simpa [closedStripBand] using hz

/-- Any closed strip unit-periodic function is periodic through all signed
deck translations, even on both boundary lines. -/
theorem closedStrip_period_int {Y:Type*} {F:ℂ→Y} {b:ℝ}
    (hp:∀z∈closedStripBand 0 b,F (z+I)=F z) {z:ℂ} (hz:z∈closedStripBand 0 b) (n:ℤ) :
    F (z+(n:ℂ)*I)=F z := by
  have hn : ∀{w:ℂ},w∈closedStripBand 0 b→∀j:ℕ,F (w+(j:ℂ)*I)=F w := by
    intro w hw j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show w+((j+1:ℕ):ℂ)*I=(w+(j:ℂ)*I)+I by push_cast; ring,
        hp _ (by
          change 0≤(w+(j:ℂ)*I).re ∧ (w+(j:ℂ)*I).re≤b
          simpa [closedStripBand] using hw),ih]
  cases n with
  | ofNat j => simpa using hn hz j
  | negSucc j =>
    have hz' := closedStrip_add_int hz (Int.negSucc j)
    have he := hn hz' (j+1)
    rw [show z+(Int.negSucc j:ℂ)*I+((j+1:ℕ):ℂ)*I=z by push_cast; ring] at he
    exact he.symm

/-- Descended map exists continuously on the *closed* physical round
annulus. The arbitrary principal logarithm only chooses a representative;
the actual entire quotient is used for continuity. -/
theorem descend_closed_annulus {b:ℝ} {P:ℂ→ℂ}
    (hP:ContinuousOn P (closedStripBand 0 b))
    (hp:∀z∈closedStripBand 0 b,P (z+I)=P z) :
    let G:=P ∘ normalizedLog
    ContinuousOn G (closedAnnulus b) ∧
    ∀z∈closedStripBand 0 b,G (annularExp z)=P z := by
  dsimp only
  let G := P ∘ normalizedLog
  have he : ∀z∈closedStripBand 0 b,G (annularExp z)=P z := by
    intro z hz
    have heq := annularExp_normalizedLog (show annularExp z≠0 from exp_ne_zero _)
    obtain ⟨n,hn⟩ := annularExp_eq_imp_deck heq.symm
    change P (normalizedLog (annularExp z))=P z
    rw [hn,closedStrip_period_int hp hz n]
  let Q : Set ℂ := (fun t:ℝ×ℝ=>(t.1:ℂ)+(t.2:ℂ)*I) '' (Icc (0:ℝ) b×ˢIcc (0:ℝ) 1)
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hQs : Q⊆closedStripBand 0 b := by
    rintro _ ⟨⟨x,y⟩,ht,rfl⟩
    change 0≤((x:ℂ)+(y:ℂ)*I).re ∧ ((x:ℂ)+(y:ℂ)*I).re≤b
    simpa using ht.1
  have hmap : MapsTo annularExp Q (closedAnnulus b) := fun z hz=>annularExp_maps_closed (hQs hz)
  let E : Q→closedAnnulus b := hmap.restrict
  -- Use actual compact quotient, with no preferred continuous argument.
  have hEcont : Continuous E := ((continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn annularExp Q from (by unfold annularExp; fun_prop : Continuous annularExp).continuousOn))).subtype_mk _
  have hEs : Surjective E := by
    intro w
    let z := normalizedLog w.val
    have hz := normalizedLog_closed w.2
    let n : ℤ := -⌊z.im⌋
    have hzQ : z+(n:ℂ)*I∈Q := by
      refine ⟨(z.re,z.im-(⌊z.im⌋:ℝ)),⟨⟨hz.1,hz.2⟩,?_⟩,?_⟩
      · exact ⟨by linarith [Int.floor_le z.im],by linarith [Int.lt_floor_add_one z.im]⟩
      · apply Complex.ext <;> simp [n,sub_eq_add_neg]
    refine ⟨⟨_,hzQ⟩,Subtype.ext ?_⟩
    change annularExp (z+(n:ℂ)*I)=w.val
    rw [closedStrip_period_int (fun w _=>annularExp_period w) hz n]
    exact annularExp_normalizedLog (fun hw=>by have h:=w.2.1; rw [hw,norm_zero] at h; norm_num at h)
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQc
  have hQuot := hEcont.isClosedMap.isQuotientMap hEcont hEs
  have hcomp : (closedAnnulus b).domRestrict G ∘ E=Q.domRestrict P := by
    ext z
    exact he z.val (hQs z.2)
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr (hQuot.continuous_iff.mpr ?_),he⟩
  rw [hcomp]
  exact continuousOn_iff_continuous_domRestrict.mp (hP.mono hQs)

end GeneralMultibrot.ActualClosedAnnularQuotient
