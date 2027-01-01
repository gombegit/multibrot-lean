/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. SiblingPassage section; genuine rotated predecessor. -/
module
public import GeneralMultibrot.UnboundedSiblingM5
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

lemma UU_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + Real.log (2 * x) ^ 2) / x ^ b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log 2 ^ 2) / x ^ b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hb)
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ b) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ (b / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (half_pos hb)).tendsto_div_nhds_zero
  have h4 := (h1.add (h2.const_mul (2 * Real.log 2))).add (h3.pow 2)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have e1 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
  have e2 : x ^ b = (x ^ (b / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have e3 : 0 < x ^ (b / 2) := Real.rpow_pos_of_pos hx _
  rw [e1, e2]
  field_simp
  ring

section
variable {ι : Type*} {S : ι → Rec} {L : Filter ι}

/-- The hypothesis `Lg` holds for records with `q = ⌊p^{θ/2}⌋` (Section 14.1), `θ > 0`, along any filter on which
`p → ∞`. -/
lemma Lg.of_theta {θ : ℝ} (hθ : 0 < θ) (hq : ∀ i, (S i).q = ⌊((S i).p : ℝ) ^ (θ / 2)⌋₊)
    (hp : Tendsto (fun i => (S i).p) L atTop) : Lg S L := by
  have hp' : Tendsto (fun i => ((S i).p : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hp
  have hy : Tendsto (fun i => ((S i).p : ℝ) ^ (θ / 2)) L atTop := (tendsto_rpow_atTop (half_pos hθ)).comp hp'
  refine ⟨?_, fun a ha => ?_⟩
  · have := (tendsto_nat_floor_atTop (α := ℝ)).comp hy
    refine this.congr fun i => ?_
    simp [hq i]
  · have hr := (UU_ratio (b := a * (θ / 2)) (by positivity)).comp hp'
    have hr2 := hr.const_mul ((2 : ℝ) ^ a)
    rw [mul_zero] at hr2
    refine squeeze_zero' (Eventually.of_forall fun i => by unfold UU; positivity) ?_ hr2
    filter_upwards [hy.eventually_ge_atTop 1, hp'.eventually_gt_atTop 0] with i a1 a2
    simp only [Function.comp]
    set y := ((S i).p : ℝ) ^ (θ / 2)
    have hfl : y / 2 ≤ (S i).q := by
      rw [hq i]
      have := Nat.lt_floor_add_one y
      have : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        intro h; rw [Nat.floor_eq_zero] at h; linarith)
      linarith
    have hpow : (y / 2) ^ a ≤ ((S i).q : ℝ) ^ a := Real.rpow_le_rpow (by positivity) hfl ha.le
    have hy2 : (y / 2) ^ a = ((S i).p : ℝ) ^ (a * (θ / 2)) / 2 ^ a := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul a2.le, mul_comm]
    have hU : 0 ≤ UU (S i).p := by unfold UU; positivity
    have hpos : 0 < ((S i).p : ℝ) ^ (a * (θ / 2)) := Real.rpow_pos_of_pos a2 _
    have h2a : 0 < (2 : ℝ) ^ a := by positivity
    calc UU (S i).p / ((S i).q : ℝ) ^ a ≤ UU (S i).p / ((S i).p ^ (a * (θ / 2)) / 2 ^ a) := by
          rw [← hy2]; gcongr
      _ = 2 ^ a * ((1 + Real.log (2 * (S i).p) ^ 2) / (S i).p ^ (a * (θ / 2))) := by
          unfold UU; field_simp

/-- a concrete instance of the filter in `Lg`: any family with `q = ⌊p^{θ/2}⌋` indexed by `p` itself -/
example {θ : ℝ} (hθ : 0 < θ) (S : ℕ → Rec) (hS : ∀ p, (S p).p = p ∧ (S p).q = ⌊(p : ℝ) ^ (θ / 2)⌋₊) :
    Lg S atTop :=
  Lg.of_theta hθ (fun p => by rw [(hS p).1, (hS p).2]) (tendsto_id.congr fun p => (hS p).1.symm)

end

end GeneralMultibrot.SibP
