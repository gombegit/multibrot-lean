/-
Private general-degree Multibrot AL5.3(a). The actual omitted
flower-class paths at one genuine peripheral end have a common
physical width bound O(p), uniform in all level widths. Their true
far ideal marks miss EVERY translate of each selected interval by
actual cover equivalence, and the explicit physical annular metric
has area at most 65p. This completes the omitted-class part of the
light-family width estimate; no separately hypothesized gap.
-/
module
public import GeneralMultibrot.CanonicalActualSelectedGapIntervals
public import GeneralMultibrot.CanonicalActualGapPhysicalWidth
public import GeneralMultibrot.CanonicalPeripheralClassCount

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real Classical
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum (rotate_to_vertical)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSelectedGapIntervals
open GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.CanonicalActualGapPhysicalWidth
open GeneralMultibrot.ParametricWidth (Curve width)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
noncomputable section
namespace GeneralMultibrot.CanonicalActualOmittedFlowerWidth
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_omitted_flower_family_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y){m p:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j))
    (hcard:K.card≤3*p)(hdef:1/h e-∑k∈K,incid A k e*(A k).ell≤53*p)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(b:Arc P h),(b.e=e)∧(∀i:ChosenEnd H A K e,¬b.Eqv (ori H.pos A i.val))∧
      ∃(ζ:ℝ→ℂ)(ζd:DifferentiableOn ℝ ζ Ipar)(ζm:MapsTo ζ Ipar (S (h e))),
      γ=smoothCurve (P e∘ζ) ((H.af e).diff.continuousOn.comp ζd.continuousOn ζm)∧
      ContinuousOn (deriv ζ) Ipar∧∃u v:ℝ,v∈b.J∧
      Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ))∧
      Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((v:ℂ)+h e*Complex.I))):
    width volume Γ≤ENNReal.ofReal (65*p):=by
  classical
  obtain ⟨lo,hi,hI,hD,hBudget⟩:=actual_selected_gap_metric_bound A K e hneq hcard hdef
  let L:ChosenEnd H A K e→ℝ:=fun i=>-hi i
  let U:ChosenEnd H A K e→ℝ:=fun i=>-lo i
  have hlt:∀i,L i<U i:=fun i=>neg_lt_neg (hI i).1
  have hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (L i) (U i)) (Ioo (L j+n) (U j+n)):=by
    intro i j n hne
    rw [disjoint_left]
    intro x hx hy
    have hx':-x∈Ioo (lo i) (hi i):=⟨by dsimp [L,U] at hx;linarith [hx.2],by dsimp [L,U] at hx;linarith [hx.1]⟩
    have hy':-x∈Ioo (lo j+(-n:ℤ)) (hi j+(-n:ℤ)):=by
      dsimp [L,U] at hy
      push_cast
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact disjoint_left.mp (hD i j (-n) (hne.imp id (fun h=>neg_ne_zero.mpr h))) hx' hy'
  have hSum:(∑i:ChosenEnd H A K e,(U i-L i))=(∑i:ChosenEnd H A K e,(hi i-lo i)):=by
    apply Finset.sum_congr rfl
    intro i _;dsimp [L,U];ring
  refine (actual_physical_gap_width hlt hDis ((H.af e).vertical_cover hY) Γ ?_).trans ?_
  · intro γ hγ
    obtain ⟨b,hbe,hO,ζ,ζd,ζm,he,ζc,u,v,hv,h0,h1⟩:=hΓ γ hγ
    have hMiss:-v∈Cm L U:=by
      intro i n hi'
      have hj:v+(n:ℝ)∈(ori H.pos A i.val).J:=by
        rw [(hI i).2]
        dsimp [L,U] at hi'
        exact ⟨by linarith [hi'.2],by linarith [hi'.1]⟩
      exact hO i (Arc.eqv_of_meet H (hbe.trans i.prop.2.symm) hv hj)
    let f:ℝ→ℂ:=fun t=>-Complex.I*ζ t
    have fd:DifferentiableOn ℝ f Ipar:=ζd.const_mul _
    have fm:MapsTo f Ipar (verticalStrip (h e)):=rotate_to_vertical.comp ζm
    have fe:EqOn (P e∘ζ) ((fun z=>P e (I*z))∘f) Ipar:=by
      intro t ht
      change P e (ζ t)=P e (I*(-I*ζ t))
      rw [show I*(-I*ζ t)=ζ t by linear_combination (-ζ t)*I_sq]
    have fder:∀t∈Ipar,deriv f t=-Complex.I*deriv ζ t:=fun t ht=>
      ((ζd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.const_mul _).deriv
    have fC:ContinuousOn (deriv f) Ipar:=(ζc.const_mul _).congr fder
    refine ⟨f,fd,fm,he.trans (smoothCurve_eqOn fe),fC,-u,-v,hMiss,?_,?_⟩
    · have hT:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (-Complex.I*(u:ℂ))):=h0.const_mul _
      have e₀:-Complex.I*(u:ℂ)=(((-u:ℝ):ℂ)*Complex.I):=by push_cast;ring
      rwa [e₀] at hT
    · have hT:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (-Complex.I*((v:ℂ)+h e*I))):=h1.const_mul _
      have e₁:-Complex.I*((v:ℂ)+(h e:ℂ)*I)=(h e:ℂ)+(((-v:ℝ):ℂ)*I):=by
        push_cast
        linear_combination -(h e:ℂ)*I_sq
      rwa [e₁] at hT
  · apply ENNReal.ofReal_le_ofReal
    rw [hSum]
    exact hBudget

end GeneralMultibrot.CanonicalActualOmittedFlowerWidth
