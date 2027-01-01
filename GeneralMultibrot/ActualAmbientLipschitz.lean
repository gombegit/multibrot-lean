/-
Global Lipschitz gluing across round seams. Every crossing is cut at an
actual intermediate point of the straight segment (no weak derivative
through the seam is assumed).
-/
module
public import GeneralMultibrot.ActualAmbientInterpolation
public import GeneralMultibrot.ActualAnnularInterpolationRegularity
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped NNReal Real
open GeneralMultibrot.ActualClosedAnnularQuotient
noncomputable section
namespace GeneralMultibrot.ActualAmbientLipschitz
set_option maxHeartbeats 1000000

theorem lipschitz_congr {K:ℝ≥0} {f g:ℂ→ℂ} {S:Set ℂ}
    (h:LipschitzOnWith K f S) (he:EqOn g f S) : LipschitzOnWith K g S := by
  intro x hx y hy
  rw [he hx,he hy]
  exact h hx hy

/-- Lipschitz gluing across an ordinary norm level circle in a convex
ambient source. The same glued map is used on both sides. -/
theorem radial_glue_lipschitz {f:ℂ→ℂ} {S:Set ℂ} (hS:Convex ℝ S)
    {r:ℝ} {K₀ K₁:ℝ≥0}
    (h₀:LipschitzOnWith K₀ f (S∩{z:ℂ|‖z‖≤r}))
    (h₁:LipschitzOnWith K₁ f (S∩{z:ℂ|r≤‖z‖})) :
    LipschitzOnWith (max K₀ K₁) f S := by
  have hle0 := h₀.weaken (le_max_left K₀ K₁)
  have hle1 := h₁.weaken (le_max_right K₀ K₁)
  have hcross : ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ r → r ≤ ‖y‖ →
      dist (f x) (f y)≤((max K₀ K₁:ℝ≥0):ℝ)*dist x y := by
    intro x hx y hy hxr hyr
    let q : ℝ→ℂ := AffineMap.lineMap x y
    have hqc : Continuous q := by dsimp [q]; fun_prop
    have hq₀ : q 0=x := by simp [q]
    have hq₁ : q 1=y := by simp [q]
    have hI : r∈Icc ‖q 0‖ ‖q 1‖ := by rw [hq₀,hq₁]; exact ⟨hxr,hyr⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num: (0:ℝ)≤1) hqc.norm.continuousOn hI
    let z := q t
    have hz : z∈S := by
      change AffineMap.lineMap x y t∈S
      exact hS.lineMap_mem hx hy ht
    have he' : ‖z‖=r := he
    have hDx : dist x z=t*dist x y := by
      change dist x (AffineMap.lineMap x y t)=_
      rw [dist_left_lineMap,Real.norm_of_nonneg ht.1]
    have hDy : dist z y=(1-t)*dist x y := by
      change dist (AffineMap.lineMap x y t) y=_
      rw [dist_lineMap_right,Real.norm_of_nonneg (by linarith [ht.2])]
    have h0 := hle0.dist_le_mul x (show x∈S∩{z:ℂ|‖z‖≤r} from ⟨hx,hxr⟩)
      z (show z∈S∩{z:ℂ|‖z‖≤r} from ⟨hz,he'.le⟩)
    have h1 := hle1.dist_le_mul z (show z∈S∩{z:ℂ|r≤‖z‖} from ⟨hz,he'.ge⟩)
      y (show y∈S∩{z:ℂ|r≤‖z‖} from ⟨hy,hyr⟩)
    calc
      dist (f x) (f y)≤dist (f x) (f z)+dist (f z) (f y) := dist_triangle _ _ _
      _≤((max K₀ K₁:ℝ≥0):ℝ)*dist x z+((max K₀ K₁:ℝ≥0):ℝ)*dist z y := add_le_add h0 h1
      _=_ := by rw [hDx,hDy]; ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxr:‖x‖≤r <;> by_cases hyr:‖y‖≤r
  · exact hle0.dist_le_mul x ⟨hx,hxr⟩ y ⟨hy,hyr⟩
  · exact hcross x hx y hy hxr (le_of_lt (lt_of_not_ge hyr))
  · rw [dist_comm (f x) (f y),dist_comm x y]
    exact hcross y hy x hx hyr (le_of_lt (lt_of_not_ge hxr))
  · exact hle1.dist_le_mul x ⟨hx,le_of_lt (lt_of_not_ge hxr)⟩ y ⟨hy,le_of_lt (lt_of_not_ge hyr)⟩

/-- Local smooth extensions on a compact set suffice for a single
Lipschitz constant, even though the local extensions need not agree
outside the compact set. -/
theorem compact_lipschitz_of_local_smooth {f:ℂ→ℂ} {S:Set ℂ} (hS:IsCompact S)
    (hExt:∀z∈S,∃ O:Set ℂ,∃ F:ℂ→ℂ,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ 1 F O ∧ EqOn F f (O∩S)) :
    ∃ K,LipschitzOnWith K f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro z hz
  obtain ⟨O,F,hOo,hzO,hFd,hEq⟩ := hExt z hz
  obtain ⟨K,Q,hQ,hL⟩ := (hFd.contDiffAt (hOo.mem_nhds hzO)).exists_lipschitzOnWith
  refine ⟨K,(Q∩O)∩S,?_ ,?_⟩
  · exact inter_mem (nhdsWithin_le_nhds (inter_mem hQ (hOo.mem_nhds hzO))) self_mem_nhdsWithin
  · exact lipschitz_congr (hL.mono (show (Q∩O)∩S⊆Q from fun z hz=>hz.1.1)) (fun z hz=>(hEq ⟨hz.1.2,hz.2⟩).symm)

/-- The genuinely glued ambient interpolation map is globally
Lipschitz; the annular side need only have local C¹ extensions on its
closed annulus. -/
theorem actual_ambient_interpolation_lipschitz {Ω m G:ℂ→ℂ} {r ρ c b:ℝ}
    (hr:1<r) (hc:0<c) (hcρ:c<ρ)
    (hscale:c*Real.exp (2*Real.pi*b)=ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r))
    (hΩL:∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ)))
    (hΩM:∀z:ℂ,c<‖z‖→‖z‖<ρ→Ω z=G (z/(c:ℂ)))
    (hΩO:∀z:ℂ,ρ≤‖z‖→Ω z=z)
    (hGL:∀w:ℂ,‖w‖=1→G w=m w)
    (hGU:∀w:ℂ,‖w‖=Real.exp (2*Real.pi*b)→G w=((ρ/Real.exp (2*Real.pi*b):ℝ):ℂ)*w)
    (hGExt:∀w∈closedAnnulus b,∃ O:Set ℂ,∃ F:ℂ→ℂ,IsOpen O ∧ w∈O ∧
      ContDiffOn ℝ 1 F O ∧ EqOn F G (O∩closedAnnulus b)) :
    ∃ K,LipschitzWith K Ω := by
  let S := closedBall (0:ℂ) c
  let T := closedBall (0:ℂ) ρ
  let U := T∩{z:ℂ|c≤‖z‖}
  let L : ℂ→ℂ := fun z=>m (z/(c:ℂ))
  let M : ℂ→ℂ := fun z=>G (z/(c:ℂ))
  have hc0 : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have hratio : ρ/c=Real.exp (2*Real.pi*b) := (div_eq_iff hc.ne').mpr (by nlinarith [hscale])
  have hnorm : ∀z:ℂ,‖z/(c:ℂ)‖=‖z‖/c := by intro z; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le]
  have hLd : DifferentiableOn ℂ L (ball (0:ℂ) (c*r)) := hm.comp
    (differentiableOn_id.div_const _) (by
      intro z hz
      rw [mem_ball_zero_iff,hnorm,div_lt_iff₀ hc]
      rw [mul_comm]
      exact mem_ball_zero_iff.mp hz)
  have hSsub : S⊆ball (0:ℂ) (c*r) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h1:=mem_closedBall_zero_iff.mp hz
    nlinarith
  have hLcd : ContDiffOn ℝ 1 L S := by
    intro z hz
    exact (((hLd.analyticAt (isOpen_ball.mem_nhds (hSsub hz))).contDiffAt : ContDiffAt ℂ 1 L _).restrict_scalars ℝ).contDiffWithinAt
  obtain ⟨K₀,hLlip⟩ := hLcd.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hΩSlip : LipschitzOnWith K₀ Ω S := lipschitz_congr hLlip (fun z hz=>hΩL z (mem_closedBall_zero_iff.mp hz))
  have hUc : IsCompact U := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hUs : MapsTo (fun z:ℂ=>z/(c:ℂ)) U (closedAnnulus b) := by
    intro z hz
    change 1≤‖z/(c:ℂ)‖ ∧ ‖z/(c:ℂ)‖≤Real.exp (2*Real.pi*b)
    rw [hnorm,←hratio]
    exact ⟨(one_le_div hc).mpr hz.2,div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hz.1) hc.le⟩
  have hΩM' : EqOn Ω M U := by
    intro z hz
    have hc' : c≤‖z‖ := hz.2
    have hρ' := mem_closedBall_zero_iff.mp hz.1
    rcases lt_or_eq_of_le hc' with hlt|he
    · rcases lt_or_eq_of_le hρ' with hlt'|he'
      · exact hΩM z hlt hlt'
      · rw [hΩO z he'.ge]
        change z=G (z/(c:ℂ))
        have hn : ‖z/(c:ℂ)‖=Real.exp (2*Real.pi*b) := by rw [hnorm,he',hratio]
        rw [hGU _ hn]
        have hce : (ρ/Real.exp (2*Real.pi*b):ℝ)=c := (div_eq_iff (Real.exp_pos _).ne').mpr hscale.symm
        rw [hce]
        field_simp
    · rw [hΩL z he.ge]
      change m (z/(c:ℂ))=G (z/(c:ℂ))
      exact (hGL _ (by rw [hnorm,←he,div_self hc.ne'])).symm
  obtain ⟨K₁,hMlip⟩ := compact_lipschitz_of_local_smooth hUc (show
    ∀z∈U,∃ O:Set ℂ,∃ F:ℂ→ℂ,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ 1 F O ∧ EqOn F M (O∩U) from by
      intro z hz
      obtain ⟨O,F,hOo,hzO,hFd,hEq⟩ := hGExt _ (hUs hz)
      let O' := (fun z:ℂ=>z/(c:ℂ)) ⁻¹' O
      refine ⟨O',F ∘ (fun z:ℂ=>z/(c:ℂ)),hOo.preimage (by fun_prop),hzO,
        hFd.comp ((by fun_prop : ContDiff ℝ 1 (fun z:ℂ=>z/(c:ℂ))).contDiffOn) (fun z hz=>hz),?_⟩
      intro v hv
      exact hEq ⟨hv.1,hUs hv.2⟩)
  have hΩUlip := lipschitz_congr hMlip hΩM'
  have hTlip : LipschitzOnWith (max K₀ K₁) Ω T :=
    radial_glue_lipschitz (convex_closedBall _ _)
      (hΩSlip.mono (fun z hz=>mem_closedBall_zero_iff.mpr hz.2)) hΩUlip
  have hOutlip : LipschitzOnWith 1 Ω (univ∩{z:ℂ|ρ≤‖z‖}) :=
    lipschitz_congr (LipschitzWith.id.lipschitzOnWith) (fun z hz=>hΩO z hz.2)
  have hWhole := radial_glue_lipschitz (convex_univ:Convex ℝ (univ:Set ℂ))
    (hTlip.mono (fun z hz=>mem_closedBall_zero_iff.mpr hz.2)) hOutlip
  exact ⟨_,lipschitzOnWith_univ.mp hWhole⟩

end GeneralMultibrot.ActualAmbientLipschitz
