/-
Private general-degree Multibrot. Actual physical same-end marked families
with large width have only three possible relative winding turns, by the
exact flat peripheral metric. The resulting count is 3 (#ends) b²,
independent of absolute iterate period and width.
-/
module
public import GeneralMultibrot.CanonicalPeripheralFarWidth

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.CanonicalFullContinuum (rotate_to_horizontal rotate_to_vertical)
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth (Curve width)

/-- Vertical convention for any genuine global AF end chart (not only a
one-hole domain). The actual strip cover is derived. -/
theorem AF.vertical_cover {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y N P h) (hY : IsOpen Y) : AnnularStripCover h Y (fun z=>P (I*z)) := by
  have D : DCov (S h) P Y := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  have R : DCov (verticalStrip h) (fun z=>I*z) (S h) := DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C : DCov (verticalStrip h) (P ∘ fun z=>I*z) Y := D.comp (isOpen_S _) (strip_open _) R
  refine ⟨A.h_pos,C.maps,C.isCov (strip_open _) hY,C.diff,C.der,fun z hz=>?_⟩
  change P (I*(z+I))=P (I*z)
  rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast; linear_combination I_sq]
  exact A.per (rotate_to_horizontal hz) (-1)

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h}

/-- Same-end curve with its first endpoint normalized to turn zero and
second endpoint in the translated marked side. -/
def SmoothPeripheralSide (H : Sys Y N P h) (e : ι) (l u l' u' : ℝ) (n : ℤ)
    (γ : Curve PathI ℂ) : Prop :=
  ∃ (f : ℝ→ℂ) (fd : DifferentiableOn ℝ f PathI) (fm : MapsTo f PathI (S (h e))),
    γ=smoothCurve (P e ∘ f) ((H.af e).diff.continuousOn.comp fd.continuousOn fm) ∧
    (∃ x∈Ioo l u,Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
    (∃ y∈Ioo (l'+n) (u'+n),Tendsto f (𝓝[<] 1) (𝓝 (y:ℂ)))

/-- At height ≤4 a physical same-end family wider than four cannot have
relative shift outside {-1,0,+1}, provided both side marks belong to one
original turn. -/
theorem wide_peripheral_turn {e : ι} (hY : IsOpen Y) (hh : h e≤4)
    {l u l' u' base : ℝ} {n : ℤ}
    (hl : base≤l) (hu : u≤base+1) (hl' : base≤l') (hu' : u'≤base+1)
    (Γ : Set (Curve PathI ℂ)) (hwide : 4<width volume Γ)
    (hΓ : ∀ γ∈Γ,SmoothPeripheralSide H e l u l' u' n γ) : -1≤n ∧ n≤1 := by
  by_contra! hfar
  have A := (H.af e).vertical_cover hY
  have hpath : ∀ γ∈Γ,∃ (g : ℝ→ℂ) (gd : DifferentiableOn ℝ g PathI) (gm : MapsTo g PathI (verticalStrip (h e))),
      γ=smoothCurve ((fun z=>P e (I*z)) ∘ g) (A.holo.continuousOn.comp gd.continuousOn gm) ∧
      ∃ x y : ℝ,1≤|x-y| ∧ Tendsto g (𝓝[>] 0) (𝓝 ((x:ℂ)*I)) ∧ Tendsto g (𝓝[<] 1) (𝓝 ((y:ℂ)*I)) := by
    intro γ hγ
    obtain ⟨f,fd,fm,hγ',⟨x,hx,h0⟩,⟨y,hy,h1⟩⟩ := hΓ γ hγ
    let g : ℝ→ℂ := fun t=>-I*f t
    have gd : DifferentiableOn ℝ g PathI := fd.const_mul _
    have gm : MapsTo g PathI (verticalStrip (h e)) := rotate_to_vertical.comp fm
    have he : EqOn (P e ∘ f) ((fun z=>P e (I*z)) ∘ g) PathI := fun t _=>by
      change P e (f t)=P e (I*(-I*f t))
      congr 1
      linear_combination (f t)*I_sq
    refine ⟨g,gd,gm,hγ'.trans (smoothCurve_eqOn he),-x,-y,?_,?_,?_⟩
    · rw [show -x- -y=y-x by ring]
      have hf : n< -1 ∨ 1<n := by omega
      rcases hf with h|h
      · have h' : (n:ℝ)≤ -2 := by exact_mod_cast (show n≤ -2 by omega)
        rw [abs_of_nonpos (by linarith [hx.1,hy.2] : y-x≤0)]
        linarith [hx.1,hy.2]
      · have h' : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
        rw [abs_of_nonneg (by linarith [hx.2,hy.1] : 0≤y-x)]
        linarith [hx.2,hy.1]
    · simpa [g,neg_mul, mul_comm] using h0.const_mul (-I)
    · simpa [g,neg_mul, mul_comm] using h1.const_mul (-I)
  have hbound := physical_peripheral_far_width A Γ hpath
  exact (not_le_of_gt hwide) (hbound.trans (by simpa using ENNReal.ofReal_le_ofReal hh))

/-- Normalized physical same-end side data. The first turn has already
been set to zero; the relative turn retains all actual deck information. -/
structure PeripheralDatum (ι : Type*) (b : ℕ) where
  endId : ι
  left : Fin b
  right : Fin b
  turn : ℤ

/-- Uniform finite marking bound for all genuine distinct normalized wide
same-end side classes. All three relative turns are retained. -/
theorem physical_wide_peripheral_classes_bound [Fintype ι] {b n : ℕ}
    (hY : IsOpen Y) (hh : ∀ e,h e≤4) (l u : ι→Fin b→ℝ) (base : ι→ℝ)
    (hl : ∀ e i,base e≤l e i) (hu : ∀ e i,u e i≤base e+1)
    (D : Fin n→PeripheralDatum ι b) (hi : Injective D)
    (Γ : Fin n→Set (Curve PathI ℂ)) (hwide : ∀ j,4<width volume (Γ j))
    (hΓ : ∀ j γ,γ∈Γ j→SmoothPeripheralSide H (D j).endId
      (l (D j).endId (D j).left) (u (D j).endId (D j).left)
      (l (D j).endId (D j).right) (u (D j).endId (D j).right) (D j).turn γ) :
    n≤3*Fintype.card ι*b^2 := by
  have ht : ∀ j,-1≤(D j).turn ∧ (D j).turn≤1 := fun j=>wide_peripheral_turn hY (hh _)
    (hl _ _) (hu _ _) (hl _ _) (hu _ _) (Γ j) (hwide j) (hΓ j)
  let F : Fin n→ι×Fin b×Fin b×Fin 3 := fun j=>
    ⟨(D j).endId,(D j).left,(D j).right,⟨((D j).turn+1).toNat,by have e:=ht j; omega⟩⟩
  have hF : Injective F := by
    intro j k he
    have e0 : (D j).endId=(D k).endId := congrArg (fun z : ι×Fin b×Fin b×Fin 3=>z.1) he
    have e1 : (D j).left=(D k).left := congrArg (fun z : ι×Fin b×Fin b×Fin 3=>z.2.1) he
    have e2 : (D j).right=(D k).right := congrArg (fun z : ι×Fin b×Fin b×Fin 3=>z.2.2.1) he
    have e3 : ((D j).turn+1).toNat=((D k).turn+1).toNat := congrArg (fun z : ι×Fin b×Fin b×Fin 3=>z.2.2.2.val) he
    have e4 := ht j
    have e5 := ht k
    have et : (D j).turn=(D k).turn := by omega
    apply hi
    cases dj : D j
    cases dk : D k
    simp_all
  have hcard := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod,pow_two,mul_comm,mul_left_comm,mul_assoc] using hcard

end GeneralMultibrot.CanonicalIdeal
