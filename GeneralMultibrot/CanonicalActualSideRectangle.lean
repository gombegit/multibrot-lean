/-
Private general-degree Multibrot. Actual conformal rectangle for two
finite opposite ideal side intervals on a universal strip, and then for
the two physical marked end coordinates of any genuine nontrivial flower
arc. Existence is derived from real fractional-linear normalization and
the checked elliptic quadrilateral theorem.
-/
module
public import GeneralMultibrot.CanonicalSideQuadMobius

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

/-- Both ideal sides of a genuine strip rectangle can be arbitrary finite
open intervals. The associated rectangle is conformally bijective onto the
whole strip, as required for its intrinsic extremal width. -/
theorem opposite_interval_rectangle {h l u c d : ℝ} (hh : 0<h) (hlu : l<u) (hcd : c<d) :
    ∃ W F G,0<W ∧ DifferentiableOn ℂ F (Bx W) ∧ DifferentiableOn ℂ G (S h) ∧
      MapsTo F (Bx W) (S h) ∧ MapsTo G (S h) (Bx W) ∧
      (∀ z∈Bx W,G (F z)=z) ∧ (∀ z∈S h,F (G z)=z) ∧
      (∀ s∈Ioo 0 W,∃ x∈Ioo l u,Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
      (∀ s∈Ioo 0 W,∃ x∈Ioo c d,Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[<] 1) (𝓝 ((x:ℂ)+h*I))) := by
  let A := Real.exp (π*l/h)
  let B := Real.exp (π*u/h)
  have hA : 0<A := Real.exp_pos _
  have hAB : A<B := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlu Real.pi_pos) hh)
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
  let C := topCoord h A B c
  let D := topCoord h A B d
  have hCD : C<D := topCoord_mono hh hA hAB hcd
  obtain ⟨W,Φ,Ψ,Q⟩ := CanonicalQuadIntegral.quadMap π C D Real.pi_pos hCD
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
    have tc := topCoord_cont (h:=h) hA hAB
    have tm := topCoord_mono hh hA hAB
    obtain ⟨y,hy,he⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) tc.continuousOn ⟨hx.1.le,hx.2.le⟩
    have hy1 : c<y := lt_of_le_of_ne hy.1 (fun e=>by rw [← e] at he; linarith [hx.1])
    have hy2 : y<d := lt_of_le_of_ne hy.2 (fun e=>by rw [e] at he; linarith [hx.2])
    let E := Real.exp (π*y/h)
    have hE : 0<E := Real.exp_pos _
    have hex : Real.exp x=(E+A)/(E+B) := by
      rw [← he,topCoord,Real.exp_log (div_pos (add_pos hE hA) (add_pos hE hB))]
    have hxe : se π ((x:ℂ)+π*I)=(-Real.exp x:ℝ) := by
      have e := exp_up Real.pi_pos x
      rw [show π*x/π=x by field_simp] at e
      exact e
    have hye : se h ((y:ℂ)+h*I)=(-E:ℝ) := exp_up hh y
    let w : ℂ := (-E:ℝ)
    have hw : (B:ℂ)-w≠0 := by dsimp only [w]; exact_mod_cast (show B-(-E)≠0 by linarith)
    have hm : sm A B w=(-Real.exp x:ℝ) := by
      rw [hex]
      dsimp [sm,w]
      push_cast
      ring_nf
    have hm1 : sm A B w+1 ≠ 0 := by
      rw [show sm A B w+1=((B:ℂ)-A)/(B-w) by dsimp [sm]; field_simp [hw]; ring]
      exact div_ne_zero (by exact_mod_cast (sub_pos.mpr hAB).ne') hw
    have Hₓ : Tendsto (fun t : ℝ=>se π (Φ (s+t*I))) (𝓝[<] 1) (𝓝 (sm A B w)) := by
      have h1 := ((se_diff π).continuous.continuousAt.tendsto.comp hlim)
      rwa [hxe,← hm] at h1
    have hc : ContinuousAt (sn A B) (sm A B w) := by unfold sn; fun_prop (disch:=assumption)
    have Hᵥ := hc.tendsto.comp Hₓ
    rw [sn_sm_general hAB hw] at Hᵥ
    have Hᵥ' : Tendsto (fun t : ℝ=>sn A B (se π (Φ (s+t*I)))) (𝓝[<] 1) (𝓝[upperHP] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨Hᵥ,(show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos).mono
        (fun t ht=>sn_maps hAB (se_maps Real.pi_pos (Q.m (bx_pt hs ht))))⟩
    have Hfinal := (sl_neg_limit (h:=h) hh hE).comp Hᵥ'
    have e : ((h/π*Real.log E:ℝ):ℂ)+h*I=(y:ℂ)+h*I := by
      dsimp [E]; rw [Real.log_exp,show h/π*(π*y/h)=y by field_simp]
    rw [e] at Hfinal
    exact ⟨y,⟨hy1,hy2⟩,Hfinal⟩

end GeneralMultibrot.CanonicalIdeal
