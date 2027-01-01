/-
Private general-degree Multibrot.
Actual logarithmic turning transfer under Möbius inversion at a marked
point. This is the outer end analogue of the full compact inner collar
turn; no boundary extension of an exterior map is assumed.
-/
module
public import GeneralMultibrot.CanonicalInnerTurn

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.BoundedLocalBranches (holomorphic_log)

/-- A genuinely marked periodic nonvanishing map's logarithm has the exact
monodromy of its physical horizontal loop. -/
theorem log_monodromy_of_wind {R : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z+1) = R z)
    {a : ℂ} (hne : ∀ z ∈ S h, R z ≠ a)
    {y : ℝ} (hy : 0 < y) (hyh : y < h) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (S h) ∧
      (∀ z ∈ S h, exp (l z) = R z-a) ∧
      ∀ z ∈ S h, l (z+1) = l z + 2*π*I*wind (fun t : ℝ => R (t+y*I)) a := by
  have hn : (S h).Nonempty := ⟨_,line_mem hy hyh 0⟩
  have : ContractibleSpace (S h) := (convex_S h).contractibleSpace hn
  have hsc : IsSimplyConnected (S h) := (inferInstance : SimplyConnectedSpace (S h))
  obtain ⟨l,hl,hle⟩ := holomorphic_log (isOpen_S h) hsc (hd.sub_const a)
    (fun z hz => sub_ne_zero.mpr (hne z hz))
  refine ⟨l,hl,hle,fun z hz => ?_⟩
  have h0 := line_mem hy hyh 0
  have hwind := wind_eq (J:=fun t : ℝ => R (t+y*I)) (q:=a)
    (L:=fun t : ℝ => l (t+y*I))
    (hl.continuousOn.comp (by fun_prop) fun t _ => line_mem hy hyh t)
    (fun t _ => hle _ (line_mem hy hyh t))
  have heq := log_unique (S:=S h) (convex_S h).isPreconnected
    (L₁:=fun z => l (z+1)) (L₂:=l)
    (hl.continuousOn.comp (by fun_prop) fun z hz => one_mem hz) hl.continuousOn
    (fun z hz => by rw [hle _ (one_mem hz),hle z hz,hp z hz]) h0 hz
  have e : ((1:ℝ):ℂ)+y*I = ((0:ℝ):ℂ)+y*I+1 := by push_cast; ring
  rw [e] at hwind
  linear_combination heq + hwind

/-- Let P be the actual outer annular chart and a a marked omitted point
in its interior. If the inversion 1/(P−a) is an inner end with derivative
turn −1, and P winds +1 about a, then the derivative turn of P is +1. -/
theorem outer_turn_of_inverted_inner {P : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ P (S h)) (hp : ∀ z ∈ S h, P (z+1) = P z)
    {a : ℂ} (hne : ∀ z ∈ S h, P z ≠ a)
    {y : ℝ} (hy : 0 < y) (hyh : y < h)
    (hw : wind (fun t : ℝ => P (t+y*I)) a = 1)
    (hinner : Turn (fun z => (P z-a)⁻¹) h (-1)) : Turn P h 1 := by
  obtain ⟨m,m1,m2,m3⟩ := log_monodromy_of_wind hh hd hp hne hy hyh
  obtain ⟨l,l1,l2,l3⟩ := hinner
  refine ⟨fun z => l z + π*I + 2*m z,(l1.add_const _).add (m1.const_mul _),
    fun z hz => ?_,fun z hz => ?_⟩
  · have hD := ((hd.sub_const a).differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
    have h0 : P z-a ≠ 0 := sub_ne_zero.mpr (hne z hz)
    have hQ : HasDerivAt (fun w => (P w-a)⁻¹) (-deriv P z/(P z-a)^2) z := by
      have hd' := (hD.fun_inv h0)
      have he : deriv (fun w => P w-a) z = deriv P z := by
        rw [deriv_sub_const]
      simpa [he] using hd'
    rw [exp_add,exp_add,l2 z hz,exp_pi_mul_I,two_mul,exp_add,m2 z hz,
      hQ.deriv]
    field_simp
  · simp only [l3 z hz,m3 z hz,hw]
    ring

end GeneralMultibrot.CanonicalCoreArea
