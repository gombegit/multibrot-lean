/-
SPDX-License-Identifier: Apache-2.0
The complete, untruncated canonical diagram of a physical primitive
exterior. Unlike the selected 3p-subfamily, this includes every wide
proper class; the total actual incidence deficit still has the same
period-linear estimate. A separate sharper topological count can
replace the conservative 14p cap.
-/
module
public import GeneralMultibrot.CanonicalPhysicalDiagram

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore
open scoped Real ENNReal Classical
namespace GeneralMultibrot.PrimitiveCanonicalFullDiagram
noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type} [Fintype ι] {Y : Set ℂ} {N : ι → Filter ℂ}
variable {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)

/-- Keep the entire canonical diagram, not merely its first 3p
elements. Every positive-width class is still represented and
the incidence deficit is at most 53p. No claim that discarded arcs
had width ≤2 is used. -/
theorem full_measured_diagram (hY : IsOpen Y) {p : ℕ} (hp : 2≤p)
    (hB : ∫⁻ z in core Y P h,
      ENNReal.ofReal (GeneralMultibrot.CanonicalHyperbolic.lam Y z^2)≤ENNReal.ofReal (2*π*(p-1))) :
    ∃ (m : ℕ) (A : Fin m→Arc P h) (D : MeasuredCanonicalFamily H A),
      m≤14*p ∧
      (∀ i j,i≠j→¬(A i).Rel H.pos (A j)) ∧
      (∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (A i)∧0<D.X i) ∧
      (∀ e,∑ k,incid A k e*D.X k≤1/h e) ∧
      ∑ e,(1/h e-∑ k,incid A k e*D.X k)≤53*p := by
  obtain ⟨m,A,E,hA,hComplete,hE,hcover,hCost⟩ := select H hY hp hB
  obtain ⟨D⟩ := exists_measured_canonical_family H A hA
  have hEll (k : Fin m) : 0≤(A k).ell := by
    unfold Arc.ell
    exact div_nonneg ENNReal.toReal_nonneg (H.pos _).le
  have hE0 : 0≤∑ e,E e := Finset.sum_nonneg fun e _=>hE e
  have hTail0 : 0≤∑ k∈Finset.univ.filter (fun k : Fin m=>3*p≤k.val),(A k).ell :=
    Finset.sum_nonneg fun k _=>hEll k
  have hm : m≤14*p := by
    have hM : (m:ℝ)≤14*p := by nlinarith
    exact_mod_cast hM
  have hDef (e : ι) : 1/h e-∑ k,incid A k e*D.X k ≤
      E e+∑ k,incid A k e*((A k).ell-D.X k) := by
    have hBound : 1/h e≤E e+∑ k,incid A k e*(A k).ell := by
      rw [←sum_oriented_ell (H:=H)]
      exact hcover e
    simp only [mul_sub,Finset.sum_sub_distrib]
    linarith
  have hAll := Finset.sum_le_sum fun e (_ : e∈Finset.univ)=>hDef e
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun e k=>incid A k e*((A k).ell-D.X k))] at hAll
  have hSum : ∑ k,∑ e,incid A k e*((A k).ell-D.X k)=∑ k,2*((A k).ell-D.X k) := by
    refine Finset.sum_congr rfl fun k _=>?_
    rw [←Finset.sum_mul,incid_sum]
  rw [hSum] at hAll
  have hTrim : ∑ k,2*((A k).ell-D.X k)≤4*m := by
    calc _≤∑ _k : Fin m,(4:ℝ) := by
          refine Finset.sum_le_sum fun k _=>?_
          have hl := (D.R k).ell_le (H.pos _)
          have hd : (D.R k).W-2≤D.X k := by rw [D.width_eq];exact le_max_right _ _
          linarith
      _=4*m := by simp;ring
  refine ⟨m,A,D,hm,hA,?_,?_,hAll.trans ?_⟩
  · intro b hb
    obtain ⟨R⟩ := exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap b
    obtain ⟨i,hi⟩ := hComplete b (R.good (H.pos _) (by rw [←R.wid];exact hb.le))
    refine ⟨i,hi,?_⟩
    have hh := hi.wid H GeneralMultibrot.CanonicalQuadIntegral.quadMap
    rw [D.width_eq,←(D.R i).wid,←hh]
    exact lt_of_lt_of_le (sub_pos.2 hb) (le_max_right _ _)
  · intro e
    exact D.incidence hA Finset.univ e
  · linarith

end
end GeneralMultibrot.PrimitiveCanonicalFullDiagram
