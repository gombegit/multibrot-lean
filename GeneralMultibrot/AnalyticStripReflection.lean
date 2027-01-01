/-
Analytic collar reflection obtained solely from uniform vanishing
of real part, positivity and periodicity. No Carathéodory boundary
extension or Schwarz reflection theorem is assumed.
-/
module
public import GeneralMultibrot.AnalyticStripReflectionBound
public import GeneralMultibrot.ProperExterior
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate NNReal
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound
noncomputable section
namespace GeneralMultibrot.AnalyticStripReflection
set_option maxHeartbeats 1000000

theorem axis_mem_closure_strip {h:ℝ} (hh:0<h) {z:ℂ} (hz:z.re=0) :
    z∈closure (verticalStrip h) := by
  let H : ℝ→ℂ := fun t=>z+(t:ℂ)
  have ht : (0:ℝ)∈closure (Ioo 0 h) := by rw [closure_Ioo hh.ne]; exact ⟨le_rfl,hh.le⟩
  have hH : Continuous H := by fun_prop
  have hm : H 0∈closure (H '' Ioo 0 h) := mem_closure_image hH.continuousAt ht
  have hs : H '' Ioo 0 h⊆verticalStrip h := by
    rintro _ ⟨t,ht,rfl⟩
    simpa [H,verticalStrip,hz] using ht
  simpa [H] using closure_mono hs hm

/-- Reflected holomorphic extension agrees on the entire narrower
right strip and maps its central axis into the imaginary axis. -/
theorem exists_reflected_extension {f : ℂ→ℂ} {h:ℝ} (hh:0<h)
    (hf : DifferentiableOn ℂ f (verticalStrip h))
    (hp : ∀ z∈verticalStrip h,∀ n:ℤ,(f (z+(n:ℂ)*I)).re=(f z).re)
    (hpos : ∀z∈verticalStrip h,0<(f z).re)
    (hlow : ∀ ε>0,∃ δ>0,∀ z∈verticalStrip h,z.re<δ→(f z).re<ε) :
    ∃ E:ℂ→ℂ, Continuous E ∧ DifferentiableOn ℂ E (stripBand (-h/2) (h/2)) ∧
      EqOn E f (verticalStrip (h/2)) ∧
      (∀z:ℂ,z.re=0→(E z).re=0) ∧
      (∀z∈stripBand (-h/2) 0,(E z).re<0) ∧
      (∀z∈stripBand (-h/2) 0,E z=-conj (f (-conj z))) := by
  obtain ⟨C,hC,hlin⟩ := linear_real_part_at_end hh hf hp hpos hlow
  have hd := bounded_deriv_at_end hh hC hf hpos hlin
  let K : ℝ≥0 := ⟨4*C,by positivity⟩
  have hConv : Convex ℝ (verticalStrip (h/2)) := stripBand_convex 0 (h/2)
  have hLip : LipschitzOnWith K f (verticalStrip (h/2)) := by
    apply hConv.lipschitzOnWith_of_nnNorm_deriv_le
    · intro z hz
      exact hf.differentiableAt ((stripBand_open 0 h).mem_nhds ⟨hz.1,by linarith [hz.2]⟩)
    · intro z hz
      exact hd z hz
  obtain ⟨g,hgLip,hg⟩ := hLip.extend_finite_dimension
  have hgc : Continuous g := hgLip.continuous
  have hEq : EqOn g f (verticalStrip (h/2)) := hg.symm
  have hzero : ∀z:ℂ,z.re=0→(g z).re=0 := by
    intro z hz
    let A : Set ℂ := {z|0≤(g z).re ∧ (g z).re≤C*z.re}
    have hAcl : IsClosed A := (isClosed_le continuous_const (Complex.continuous_re.comp hgc)).inter
      (isClosed_le (Complex.continuous_re.comp hgc) (continuous_const.mul Complex.continuous_re))
    have hs : verticalStrip (h/2)⊆A := by
      intro w hw
      have hw' : w∈verticalStrip h := ⟨hw.1,by linarith [hw.2]⟩
      show 0≤(g w).re ∧ (g w).re≤C*w.re
      rw [hEq hw]
      exact ⟨(hpos w hw').le,hlin w hw⟩
    have hzA := closure_minimal hs hAcl (axis_mem_closure_strip (show 0<h/2 by linarith) hz)
    change 0≤(g z).re ∧ (g z).re≤C*z.re at hzA
    rw [hz,mul_zero] at hzA
    exact le_antisymm hzA.2 hzA.1
  let T : ℂ→ℂ := fun z=>-conj (g (-conj z))
  let P : Set ℂ := {z|0≤z.re}
  let E := P.piecewise g T
  have hP : IsClosed P := isClosed_le continuous_const Complex.continuous_re
  have hT : Continuous T := by unfold T; fun_prop
  have hEc : Continuous E := by
    classical
    apply hgc.piecewise _ hT
    intro z hz
    have hzge : 0≤z.re := hP.frontier_subset hz
    have hzle : z.re≤0 := by
      by_contra! he
      have ho : IsOpen {z:ℂ|0<z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hn : z∈interior P := (interior_maximal (show {z:ℂ|0<z.re}⊆P from fun w hw=>show 0≤w.re from (show 0<w.re from hw).le) ho) he
      exact hz.2 hn
    have hzr : z.re=0 := le_antisymm hzle hzge
    have he : -conj z=z := by apply Complex.ext <;> simp [hzr]
    have hg0 := hzero z hzr
    simp [T,he]
    apply Complex.ext <;> simp [hg0]
  have hEpos : EqOn E f (verticalStrip (h/2)) := by
    intro z hz
    have hzP : z∈P := hz.1.le
    change P.piecewise g T z = f z
    rw [Set.piecewise_eq_of_mem P g T hzP]
    exact hEq hz
  have hEaxis : ∀z:ℂ,z.re=0→(E z).re=0 := by
    intro z hz
    change (P.piecewise g T z).re=0
    rw [Set.piecewise_eq_of_mem P g T (show z∈P from by change 0≤z.re; linarith)]
    exact hzero z hz
  have hEneg : ∀ z∈stripBand (-h/2) 0,E z=-conj (f (-conj z)) := by
    intro z hz
    change P.piecewise g T z=-conj (f (-conj z))
    rw [Set.piecewise_eq_of_notMem P g T (show z∉P from not_le_of_gt hz.2)]
    have hneg : -conj z∈verticalStrip (h/2) := by
      change 0<(-conj z).re ∧ (-conj z).re<h/2
      simp only [Complex.neg_re,Complex.conj_re]
      constructor <;> linarith [hz.1,hz.2]
    simp only [T,hEq hneg]
  have hEd : DifferentiableOn ℂ E (stripBand (-h/2) (h/2)) := by
    apply TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq (c:=0)
      (stripBand_open _ _) hEc.continuousOn
    intro z hz
    have hzr : z.re≠0 := hz.2
    rcases lt_or_gt_of_ne hzr with hn|hp
    · have hzS : z∈stripBand (-h/2) 0 := ⟨hz.1.1,hn⟩
      have hneg : -conj z∈verticalStrip h := by
        change 0<(-conj z).re ∧ (-conj z).re<h
        simp only [Complex.neg_re,Complex.conj_re]
        constructor <;> linarith [hz.1.1]
      have hd₁ := hf.differentiableAt ((stripBand_open 0 h).mem_nhds hneg)
      have hd₂ : DifferentiableAt ℂ (fun w:ℂ=>f (-w)) (conj z) := hd₁.comp _ differentiableAt_id.neg
      have hd₃ : DifferentiableAt ℂ (fun w:ℂ=>-conj (f (-conj w))) z := by
        simpa [Function.comp_def] using (hd₂.conj_conj.neg)
      have he : E =ᶠ[𝓝 z] (fun w:ℂ=>-conj (f (-conj w))) := by
        filter_upwards [(stripBand_open _ _).mem_nhds hzS] with w hw using hEneg w hw
      exact (hd₃.congr_of_eventuallyEq he).differentiableWithinAt
    · have hzS : z∈verticalStrip (h/2) := ⟨hp,hz.1.2⟩
      have hzH : z∈verticalStrip h := ⟨hp,by linarith [hz.1.2]⟩
      have he : E =ᶠ[𝓝 z] f := by
        filter_upwards [(stripBand_open 0 (h/2)).mem_nhds hzS] with w hw using hEpos hw
      exact ((hf.differentiableAt ((stripBand_open 0 h).mem_nhds hzH)).congr_of_eventuallyEq he).differentiableWithinAt
  refine ⟨E,hEc,hEd,hEpos,hEaxis,?_,hEneg⟩
  intro z hz
  have hzH : -conj z∈verticalStrip h := by
    change 0<(-conj z).re ∧ (-conj z).re<h
    simp only [Complex.neg_re,Complex.conj_re]
    constructor <;> linarith [hz.1,hz.2]
  rw [hEneg z hz,Complex.neg_re,Complex.conj_re]
  exact neg_lt_zero.mpr (hpos _ hzH)

end GeneralMultibrot.AnalyticStripReflection
