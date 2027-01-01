/-
SPDX-License-Identifier: Apache-2.0
Actual general-degree rational root model, finite real nonpole
expansion. In degree >2 the map may have finite fixed points;
period persistence must use this genuine positive expansion.
-/
module
public import GeneralMultibrot.SatelliteRootModelFraction

@[expose] public section
open Set Filter Topology Complex Polynomial Function
open scoped Classical ComplexConjugate
open GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteRootRealExpansion
noncomputable section
set_option maxHeartbeats 2500000

/-- Partial fractions extend to every nonpole, including real points. -/
theorem root_model_partial_nonpole {d : ℕ} (hd : 0<d) {z : ℂ}
    (hz : (modelDen d).eval z≠0) :
    rootHalfPlaneModel d z=z-(modelDen d).roots.sum-
      ((modelDen d).roots.map fun b=>(b^2+1)/(z-b)).sum := by
  have hz' (b : ℂ) (hb : b∈(modelDen d).roots) : z-b≠0 := by
    intro he
    have he' := sub_eq_zero.mp he
    exact hz (he' ▸ Polynomial.isRoot_of_mem_roots hb)
  have h0 : rootHalfPlaneModel d z=(d:ℂ)*z-
      (z^2+1)*((modelDen d).derivative.eval z/(modelDen d).eval z) := by
    have h := modelDen_derivative_identity hd z
    rw [rootHalfPlaneModel,←modelNum_eval,←modelDen_eval]
    field_simp [hz]
    linear_combination h
  rw [h0,(IsAlgClosed.splits (modelDen d)).eval_derivative_div_eval_of_ne_zero hz]
  have horig : (z^2+1)*((modelDen d).roots.map fun b=>1/(z-b)).sum =
      ((modelDen d).roots.map fun b=>z+b+(b^2+1)/(z-b)).sum := by
    rw [←Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro b hb
    field_simp [hz' b hb]
    ring
  rw [horig,Multiset.sum_map_add,Multiset.sum_map_add]
  simp only [Multiset.map_id']
  rw [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul]
  rw [modelDen_roots_card hd]
  have hh : (d:ℂ)=((d-1:ℕ):ℂ)+1 := by exact_mod_cast (show d=d-1+1 by omega)
  rw [hh]
  ring

lemma multiset_hasDerivAt_sum {z : ℂ} {s : Multiset ℂ} {f : ℂ→ℂ→ℂ} {a : ℂ→ℂ}
    (h : ∀ b∈s,HasDerivAt (f b) (a b) z) :
    HasDerivAt (fun w=>(s.map fun b=>f b w).sum) (s.map a).sum z := by
  induction s using Multiset.induction_on with
  | empty=>simpa using (hasDerivAt_const z (0:ℂ))
  | cons b s ih=>
    have hb := h b (Multiset.mem_cons_self _ _)
    have hs := ih (fun t ht=>h t (Multiset.mem_cons_of_mem ht))
    simpa only [Multiset.map_cons,Multiset.sum_cons,Pi.add_def] using hb.add hs

private lemma positive_multiset_sum {s : Multiset ℂ} {a : ℂ→ℝ}
    (hp : ∀ b∈s,0<a b) (hne : s≠0) : 0<(s.map a).sum := by
  induction s using Multiset.induction_on with
  | empty=>exact (hne rfl).elim
  | cons b s ih=>
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hb := hp b (Multiset.mem_cons_self _ _)
    by_cases h : s=0
    · simp [h,hb]
    · exact add_pos hb (ih (fun t ht=>hp t (Multiset.mem_cons_of_mem ht)) h)

private lemma real_sum_neg_cast (s : Multiset ℂ) (a : ℂ→ℝ) :
    (s.map fun b=>-(a b:ℂ)).sum=-((s.map a).sum:ℂ) := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons b s ih=>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,Complex.ofReal_add]
    ring

/-- Genuine finite real derivative is greater than one, for all d≥2
and every real point not a pole. -/
theorem root_model_real_expansion {d : ℕ} (hd : 2≤d) (x : ℝ)
    (hx : (modelDen d).eval (x:ℂ)≠0) :
    ∃ D : ℝ,1<D ∧ HasDerivAt (rootHalfPlaneModel d) (D:ℂ) (x:ℂ) := by
  let S := (modelDen d).roots
  have hbr (b : ℂ) (hb : b∈S) : b=(b.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa using modelDen_roots_real (show 0<d by omega) hb
  have hxb (b : ℂ) (hb : b∈S) : (x:ℂ)-b≠0 := by
    intro he
    exact hx ((sub_eq_zero.mp he) ▸ Polynomial.isRoot_of_mem_roots hb)
  have hsum := multiset_hasDerivAt_sum (s:=S)
    (f:=fun b z=>(b^2+1)/(z-b)) (a:=fun b=>-((b^2+1)/((x:ℂ)-b)^2))
    (fun b hb=>by
      have h := (hasDerivAt_const (x:ℂ) (b^2+1)).div ((hasDerivAt_id (x:ℂ)).sub_const b) (hxb b hb)
      change HasDerivAt (fun z:ℂ=>(b^2+1)/(z-b)) ((0*((x:ℂ)-b)-(b^2+1)*1)/((x:ℂ)-b)^2) (x:ℂ) at h
      simpa only [zero_mul,mul_one,zero_sub,neg_div] using h)
  have hder := ((hasDerivAt_id (x:ℂ)).sub_const S.sum).sub hsum
  have hden : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),(modelDen d).eval z≠0 :=
    (Polynomial.continuous (modelDen d)).continuousAt.eventually (isOpen_ne.mem_nhds hx)
  have heq : rootHalfPlaneModel d =ᶠ[𝓝 (x:ℂ)] (fun z:ℂ=>z-S.sum-(S.map fun b=>(b^2+1)/(z-b)).sum) :=
    hden.mono fun z hz=>root_model_partial_nonpole (show 0<d by omega) hz
  have hActual := hder.congr_of_eventuallyEq heq
  let a : ℂ→ℝ := fun b=>(b.re^2+1)/(x-b.re)^2
  have hPos (b : ℂ) (hb : b∈S) : 0<a b := by
    have hne : x-b.re≠0 := by
      intro he
      exact hxb b hb (by rw [hbr b hb];exact_mod_cast he)
    exact div_pos (by positivity) (sq_pos_of_ne_zero hne)
  have hNe : S≠0 := by
    intro he
    have h := modelDen_roots_card (show 0<d by omega)
    change S.card=d-1 at h
    rw [he,Multiset.card_zero] at h
    omega
  have hsumPos := positive_multiset_sum hPos hNe
  have hCast (b : ℂ) (hb : b∈S) : -((b^2+1)/((x:ℂ)-b)^2)=-(a b:ℂ) := by
    rw [hbr b hb]
    simp [a]
  refine ⟨1+(S.map a).sum,by linarith,?_⟩
  have hh : S.map (fun b=>-((b^2+1)/((x:ℂ)-b)^2))=
      S.map (fun b=>-(a b:ℂ)) := Multiset.map_congr rfl hCast
  rw [hh,real_sum_neg_cast,sub_neg_eq_add] at hActual
  simpa only [Complex.ofReal_add,Complex.ofReal_one] using hActual

/-- Reflection symmetry of the actual rational root model. -/
theorem root_model_conj (d : ℕ) (z : ℂ) :
    conj (rootHalfPlaneModel d z)=rootHalfPlaneModel d (conj z) := by
  unfold rootHalfPlaneModel
  simp only [map_div₀,_root_.map_mul,_root_.map_add,_root_.map_sub,_root_.map_pow,map_natCast,conj_I]
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  rw [show (conj z-I)^d+(conj z+I)^d=(conj z+I)^d+(conj z-I)^d by ring]
  rw [show (conj z-I)^d-(conj z+I)^d=-((conj z+I)^d-(conj z-I)^d) by ring]
  rw [mul_neg,neg_mul,neg_div_neg_eq]

theorem root_model_real (d : ℕ) (z : ℂ) (hz : z.im=0) :
    (rootHalfPlaneModel d z).im=0 := by
  have he : conj z=z := by apply Complex.ext <;> simp [hz]
  have h:=root_model_conj d z
  rw [he] at h
  have hIm:=congrArg im h
  simp at hIm
  linarith

theorem root_model_iterate_real (d : ℕ) {z : ℂ} (hz : z.im=0) (m : ℕ) :
    ((rootHalfPlaneModel d)^[m] z).im=0 := by
  induction m with
  | zero=>simpa using hz
  | succ j ih=>rw [Function.iterate_succ_apply'];exact root_model_real _ _ ih

/-- Every finite real orbit avoiding all poles has a positive product
derivative, strictly expanding for any nonempty number of iterates. -/
theorem root_model_iterate_expansion {d : ℕ} (hd : 2≤d) {z : ℂ}
    (hz : z.im=0) {m : ℕ}
    (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] z)≠0) :
    ∃ D : ℝ, 1≤D ∧ (0<m→1<D) ∧
      HasDerivAt ((rootHalfPlaneModel d)^[m]) (D:ℂ) z := by
  induction m with
  | zero=>exact ⟨1,le_rfl,by omega,by simpa using hasDerivAt_id z⟩
  | succ m ih=>
    obtain ⟨D,hD,hD',hDer⟩ := ih (fun j hj=>hPole j (by omega))
    let w:ℂ:=(rootHalfPlaneModel d)^[m] z
    have hw : w.im=0 := root_model_iterate_real d hz m
    have hwr : w=(w.re:ℂ) := by apply Complex.ext <;> simp [hw]
    obtain ⟨E,hE,hEDer⟩ := root_model_real_expansion hd w.re (hwr ▸ hPole m (by omega))
    have hE' : HasDerivAt (rootHalfPlaneModel d) (E:ℂ) w := hwr.symm ▸ hEDer
    refine ⟨E*D,by nlinarith,fun _=>by nlinarith,?_⟩
    have he := hE'.comp z hDer
    rw [Function.iterate_succ']
    push_cast
    exact he

end
end GeneralMultibrot.SatelliteRootRealExpansion
