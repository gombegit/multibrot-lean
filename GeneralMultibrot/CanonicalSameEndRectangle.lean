/-
Private general-degree Multibrot.
A genuine conformal quadrilateral for two separated intervals on the
same actual annular-cover ideal line. This handles peripheral marked
side classes in the full universal cover, not just their annular-turn
metric upper bound. As in CanonicalActualSideRectangle, normalize the
first real interval by a Möbius map, and use the verified elliptic
quadrilateral.
-/
module
public import GeneralMultibrot.CanonicalActualSideRectangle

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

/-- A peripheral class with two finite disjoint marked intervals on
the same lower ideal line has a true rectangle conformally equivalent
to the entire universal strip. The material between the intervals is
not discarded. -/
theorem same_end_interval_rectangle {h l u c d : ℝ}
    (hh : 0<h) (hlu : l<u) (huc : u<c) (hcd : c<d) :
    ∃ W F G,0<W ∧ DifferentiableOn ℂ F (Bx W) ∧ DifferentiableOn ℂ G (S h) ∧
      MapsTo F (Bx W) (S h) ∧ MapsTo G (S h) (Bx W) ∧
      (∀ z∈Bx W,G (F z)=z) ∧ (∀ z∈S h,F (G z)=z) ∧
      (∀ s∈Ioo 0 W,∃ x∈Ioo l u,Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
      (∀ s∈Ioo 0 W,∃ x∈Ioo c d,Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[<] 1) (𝓝 (x:ℂ))) := by
  let A := Real.exp (π*l/h)
  let B := Real.exp (π*u/h)
  let C₀ := Real.exp (π*c/h)
  let D₀ := Real.exp (π*d/h)
  have hA : 0<A := Real.exp_pos _
  have hAB : A<B := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlu Real.pi_pos) hh)
  have hBC : B<C₀ := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huc Real.pi_pos) hh)
  have hCD : C₀<D₀ := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcd Real.pi_pos) hh)
  have hB := hA.trans hAB
  let T : ℂ→ℂ := sl π ∘ sm A B ∘ se h
  let V : ℂ→ℂ := sl h ∘ sn A B ∘ se π
  have Tm : MapsTo T (S h) (S π) := (sl_maps Real.pi_pos).comp ((sm_maps hAB).comp (se_maps hh))
  have Vm : MapsTo V (S π) (S h) := (sl_maps hh).comp ((sn_maps hAB).comp (se_maps Real.pi_pos))
  have Td : DifferentiableOn ℂ T (S h) := (sl_diff π).comp
    ((sm_diff A B).comp (se_diff h).differentiableOn (se_maps hh)) ((sm_maps hAB).comp (se_maps hh))
  have Vd : DifferentiableOn ℂ V (S π) := (sl_diff h).comp
    ((sn_diff A B).comp (se_diff π).differentiableOn (se_maps Real.pi_pos)) ((sn_maps hAB).comp (se_maps Real.pi_pos))
  have TV : ∀ z∈S π,T (V z)=z := fun z hz=>by
    dsimp [T,V]
    rw [se_sl hh (sn_maps hAB (se_maps Real.pi_pos hz)),sm_sn hAB (se_maps Real.pi_pos hz),sl_se Real.pi_pos hz]
  have VT : ∀ z∈S h,V (T z)=z := fun z hz=>by
    dsimp [T,V]
    rw [se_sl Real.pi_pos (sm_maps hAB (se_maps hh hz)),sn_sm_general hAB (sm_den (se_maps hh hz)),sl_se hh hz]
  let Rlow := (D₀-A)/(D₀-B)
  let Rhigh := (C₀-A)/(C₀-B)
  have hRl : 1<Rlow := by
    dsimp [Rlow]; rw [lt_div_iff₀ (sub_pos.mpr (hBC.trans hCD)),one_mul]
    linarith
  have hRh : Rlow<Rhigh := by
    dsimp [Rlow,Rhigh]
    rw [div_lt_div_iff₀ (sub_pos.mpr (hBC.trans hCD)) (sub_pos.mpr hBC)]
    nlinarith [mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hCD)]
  let C := Real.log Rlow
  let D := Real.log Rhigh
  have hCpos : 0<C := Real.log_pos hRl
  have hCD' : C<D := Real.log_lt_log (one_pos.trans hRl) hRh
  obtain ⟨W,Φ,Ψ,Q⟩ := CanonicalQuadIntegral.quadMap π C D Real.pi_pos hCD'
  let F := V ∘ Φ
  let G := Ψ ∘ T
  refine ⟨W,F,G,Q.pos,Vd.comp Q.d Q.m,Q.d'.comp Td Tm,Vm.comp Q.m,Q.m'.comp Tm,?_,?_,?_,?_⟩
  · intro z hz
    change Ψ (T (V (Φ z)))=z
    rw [TV _ (Q.m hz),Q.l _ hz]
  · intro z hz
    change V (Φ (Ψ (T z)))=z
    rw [Q.r _ (Tm hz),VT _ hz]
  · intro s hs
    obtain ⟨x,hx⟩ := Q.start s hs
    let E := Real.exp x
    have hE : 0<E := Real.exp_pos _
    let v := (B*E+A)/(E+1)
    have hv1 : A<v := by
      dsimp [v]; rw [lt_div_iff₀ (by linarith)]
      nlinarith [mul_pos hE (sub_pos.mpr hAB)]
    have hv2 : v<B := by
      dsimp [v]; rw [div_lt_iff₀ (by linarith)]
      linarith
    have hv : 0<v := hA.trans hv1
    have hxE : se π (x:ℂ)=E := by
      change exp (π*(x:ℂ)/π)=E
      have hp : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
      rw [show (π*(x:ℂ)/π:ℂ)=(x:ℂ) by field_simp,← ofReal_exp]
    have Hx : Tendsto (fun y : ℝ=>se π (Φ (s+y*I))) (𝓝[>] 0) (𝓝 (E:ℂ)) := by
      have he := ((se_diff π).continuous.continuousAt.tendsto.comp hx)
      rwa [hxE] at he
    have hn : (E:ℂ)+1≠0 := by exact_mod_cast (show E+1≠0 by linarith)
    have hc : ContinuousAt (sn A B) (E:ℂ) := by
      unfold sn; fun_prop (disch:=assumption)
    have hvEq : sn A B (E:ℂ)=(v:ℂ) := by dsimp [sn,v]; push_cast; rfl
    have Hv := hc.tendsto.comp Hx
    rw [hvEq] at Hv
    have h1 := Real.log_lt_log hA hv1
    have h2 := Real.log_lt_log hv hv2
    dsimp [A] at h1; dsimp [B] at h2
    rw [Real.log_exp] at h1 h2
    let z := (h/π)*Real.log v
    have hzl : l<z := by
      have := mul_lt_mul_of_pos_left h1 (div_pos hh Real.pi_pos)
      rw [show h/π*(π*l/h)=l by field_simp] at this
      exact this
    have hzu : z<u := by
      have := mul_lt_mul_of_pos_left h2 (div_pos hh Real.pi_pos)
      rw [show h/π*(π*u/h)=u by field_simp] at this
      exact this
    exact ⟨z,⟨hzl,hzu⟩,(sl_pos_limit (h:=h) hv).comp Hv⟩
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := Q.fin s hs
    let E := Real.exp x
    have hE : 1<E := Real.one_lt_exp_iff.mpr (hCpos.trans hx.1)
    have hEl : Rlow<E := by
      have he := Real.exp_lt_exp.mpr hx.1
      dsimp [C,E]
      rwa [Real.exp_log (one_pos.trans hRl)] at he
    have hEh : E<Rhigh := by
      have he := Real.exp_lt_exp.mpr hx.2
      dsimp [D,E]
      rwa [Real.exp_log (one_pos.trans (hRl.trans hRh))] at he
    let v := (B*E-A)/(E-1)
    have hvC : C₀<v := by
      dsimp [Rhigh] at hEh
      rw [lt_div_iff₀ (sub_pos.mpr hBC)] at hEh
      dsimp [v]; rw [lt_div_iff₀ (sub_pos.mpr hE)]
      linarith
    have hvD : v<D₀ := by
      dsimp [Rlow] at hEl
      rw [div_lt_iff₀ (sub_pos.mpr (hBC.trans hCD))] at hEl
      dsimp [v]; rw [div_lt_iff₀ (sub_pos.mpr hE)]
      linarith
    have hv : 0<v := hB.trans (hBC.trans hvC)
    have hxe : se π ((x:ℂ)+π*I)=(-E:ℝ) := by
      have e := exp_up Real.pi_pos x
      rw [show π*x/π=x by field_simp] at e
      exact e
    have hneg : ((-E:ℝ):ℂ)+1≠0 := by exact_mod_cast (show -E+1≠0 by linarith)
    have hsn : ContinuousAt (sn A B) ((-E:ℝ):ℂ) := by unfold sn; fun_prop (disch:=assumption)
    have HvEq : sn A B ((-E:ℝ):ℂ)=(v:ℂ) := by
      dsimp [sn,v]; push_cast
      rw [show (B:ℂ)*(-(E:ℂ))+(A:ℂ)=-((B:ℂ)*(E:ℂ)-(A:ℂ)) by ring,
        show -(E:ℂ)+1=-((E:ℂ)-1) by ring,neg_div_neg_eq]
    have Hx : Tendsto (fun y : ℝ=>se π (Φ (s+y*I))) (𝓝[<] 1) (𝓝 ((-E:ℝ):ℂ)) := by
      have he := ((se_diff π).continuous.continuousAt.tendsto.comp hlim)
      rwa [hxe] at he
    have Hv := hsn.tendsto.comp Hx
    rw [HvEq] at Hv
    have h1 := Real.log_lt_log (hB.trans hBC) hvC
    have h2 := Real.log_lt_log hv hvD
    dsimp [C₀] at h1; dsimp [D₀] at h2
    rw [Real.log_exp] at h1 h2
    let z := (h/π)*Real.log v
    have hzc : c<z := by
      have := mul_lt_mul_of_pos_left h1 (div_pos hh Real.pi_pos)
      rw [show h/π*(π*c/h)=c by field_simp] at this
      exact this
    have hzd : z<d := by
      have := mul_lt_mul_of_pos_left h2 (div_pos hh Real.pi_pos)
      rw [show h/π*(π*d/h)=d by field_simp] at this
      exact this
    exact ⟨z,⟨hzc,hzd⟩,(sl_pos_limit (h:=h) hv).comp Hv⟩

end GeneralMultibrot.CanonicalIdeal
