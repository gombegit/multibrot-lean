/-
Private general-degree Multibrot AL5.3(c). Actual same-flower
light marked curves beginning on one fixed side have uniformly
bounded physical width. Three neighboring deck positions per
target side use the actual single-class bound; all farther turns
use one common physical annular metric, not infinitely many
separate estimates. Both directions of winding retained.
-/
module
public import GeneralMultibrot.CanonicalPeripheralClassCount
public import GeneralMultibrot.CanonicalActualRetainedLightWidth

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real Classical
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum (rotate_to_vertical)
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.CanonicalActualPeripheralLightWidth
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_peripheral_light_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y)(e:ι)(hh:h e≤1){b:ℕ}
    (l u:Fin b→ℝ){a c base:ℝ}(ha:base≤a)(hc:c≤base+1)
    (hL:∀j,base≤l j)(hU:∀j,u j≤base+1)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃j:Fin b,∃n:ℤ,SmoothPeripheralSide H e a c (l j) (u j) n γ)
    (hSmall:∀j:Fin b,∀n:ℤ,width volume {γ|γ∈Γ∧SmoothPeripheralSide H e a c (l j) (u j) n γ}≤5):
    width volume Γ≤15*(b:ℝ≥0∞)+1:=by
  let Γnear:Fin b×Fin 3→Set (Curve Ipar ℂ):=fun i=>{γ|γ∈Γ∧
    SmoothPeripheralSide H e a c (l i.1) (u i.1) ((i.2.val:ℤ)-1) γ}
  let Γfar:Set (Curve Ipar ℂ):={γ|∃j:Fin b,∃n:ℤ,(n< -1∨1<n)∧γ∈Γ∧SmoothPeripheralSide H e a c (l j) (u j) n γ}
  have hSub:Γ⊆(⋃i,Γnear i)∪Γfar:=by
    intro γ hγ
    obtain ⟨j,n,h⟩:=hΓ γ hγ
    by_cases hn:n< -1∨1<n
    · exact Or.inr ⟨j,n,hn,hγ,h⟩
    · have hr:0≤n+1∧n+1<3:=by omega
      let r:Fin 3:=⟨(n+1).toNat,by omega⟩
      have he:(r.val:ℤ)-1=n:=by dsimp [r];omega
      exact Or.inl (mem_iUnion.mpr ⟨(j,r),hγ,by change SmoothPeripheralSide H e a c (l j) (u j) ((r.val:ℤ)-1) γ;rw [he];exact h⟩)
  have hNear:width volume (⋃i,Γnear i)≤15*(b:ℝ≥0∞):=by
    refine (actual_width_finite_iUnion_le volume Γnear).trans ((Finset.sum_le_sum fun i _=>hSmall i.1 ((i.2.val:ℤ)-1)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hFar:width volume Γfar≤1:=by
    have A:=(H.af e).vertical_cover hY
    have hpath:∀γ∈Γfar,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (verticalStrip (h e))),
      γ=smoothCurve ((fun z=>P e (I*z))∘g) (A.holo.continuousOn.comp gd.continuousOn gm)∧
      ∃x y:ℝ,1≤|x-y|∧Tendsto g (𝓝[>] 0) (𝓝 ((x:ℂ)*I))∧Tendsto g (𝓝[<] 1) (𝓝 ((y:ℂ)*I)):=by
      intro γ hγ
      obtain ⟨j,n,hn,_,f,fd,fm,hγ',⟨x,hx,h0⟩,⟨y,hy,h1⟩⟩:=hγ
      let g:ℝ→ℂ:=fun t=>-I*f t
      have gd:DifferentiableOn ℝ g Ipar:=fd.const_mul _
      have gm:MapsTo g Ipar (verticalStrip (h e)):=rotate_to_vertical.comp fm
      have he:EqOn (P e∘f) ((fun z=>P e (I*z))∘g) Ipar:=fun t _=>by
        change P e (f t)=P e (I*(-I*f t));congr 1
        linear_combination (f t)*I_sq
      refine ⟨g,gd,gm,hγ'.trans (smoothCurve_eqOn he),-x,-y,?_,?_,?_⟩
      · rw [show -x- -y=y-x by ring]
        rcases hn with h|h
        · have h':(n:ℝ)≤ -2:=by exact_mod_cast (show n≤ -2 by omega)
          rw [abs_of_nonpos (by linarith [hx.1,hy.2,hU j] : y-x≤0)]
          linarith [hx.1,hy.2,hU j]
        · have h':(2:ℝ)≤n:=by exact_mod_cast (show 2≤n by omega)
          rw [abs_of_nonneg (by linarith [hx.2,hy.1,hL j] : 0≤y-x)]
          linarith [hx.2,hy.1,hL j]
      · simpa [g,neg_mul,mul_comm] using h0.const_mul (-I)
      · simpa [g,neg_mul,mul_comm] using h1.const_mul (-I)
    exact (physical_peripheral_far_width A Γfar hpath).trans (by simpa using ENNReal.ofReal_le_ofReal hh)
  exact (actual_width_mono hSub).trans ((actual_width_union_le _ _).trans (add_le_add hNear hFar))

end GeneralMultibrot.CanonicalActualPeripheralLightWidth
