/-
Private general-degree Multibrot. The actual DL marked near arc
family (including four ordinary corner labels) is bounded by its
true intrinsic strip rectangle width. Actual point-end capacity
zero removes corner exceptions; genuine conformal inverse limits
and W3 handle all other physical paths.
-/
module
public import GeneralMultibrot.ActualDLOrderedStrip
public import GeneralMultibrot.ActualDLPointWidth
public import GeneralMultibrot.ActualDLCrossing
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalIdeal (smoothCurve_eqOn vol_Bx' ev_lo ev_hi)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLFarDyadic GeneralMultibrot.ActualDLPointWidth
noncomputable section
namespace GeneralMultibrot.ActualDLNearWidth
set_option maxHeartbeats 2100000
abbrev Ipar:=Ioo (0:ℝ) 1

variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

/-- Actual open marked interval pair in the physical analytic
projection. The true degree is not used in this W3 inequality. -/
theorem actual_open_near_width (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃x∈Ioo (v-1) u,∃y∈Ioo v (u+1),HasEnds Pd γ x y):
    width volume Γ≤ENNReal.ofReal K:=by
  let U:=Bx K
  have hU:IsOpen U:=isOpen_Bx K
  letI:PolishSpace U:=hU.polishSpace
  let A:=P ∘ q
  have Ad:DifferentiableOn ℂ A U:=Pd.comp H.rect.qd H.rect.qm
  have qi:InjOn q U:=fun z hz w hw he=>by rw [←H.rect.right z hz,he,H.rect.right w hw]
  have An:∀z∈U,deriv A z≠0:=by
    intro z hz
    rw [show deriv A z=deriv P (q z)*deriv q z from
      ((Pd.differentiableAt ((isOpen_S h).mem_nhds (H.rect.qm hz))).hasDerivAt.comp z
        (H.rect.qd.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (Pn _ (H.rect.qm hz)) (TauCeti.deriv_ne_zero_of_injOn H.rect.qd hU qi hz)
  refine (actual_smooth_overflow_window hU hU.measurableSet Ad An Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨x,hx,y,hy,g,gd,gm,he,h0,h1⟩:=hΓ γ hγ
    let w:=Q ∘ g
    have wd:DifferentiableOn ℝ w Ipar:=(H.rect.Qd.restrictScalars ℝ).comp gd gm
    have wm:MapsTo w Ipar U:=H.rect.Qm.comp gm
    have hEq:EqOn (P ∘ g) (A ∘ w) Ipar:=fun t ht=>by
      change P (g t)=P (q (Q (g t)));rw [H.rect.inv _ (gm ht)]
    have hLo:=(H.low _ hx).comp (tendsto_nhdsWithin_iff.mpr
      ⟨h0,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>gm ht)⟩)
    have hHi:=(H.high _ hy).comp (tendsto_nhdsWithin_iff.mpr
      ⟨h1,(show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>gm ht)⟩)
    refine ⟨w,wd,wm,he.trans (smoothCurve_eqOn hEq),?_⟩
    apply unit_of_coordinate wd hU.measurableSet imCLM abs_im_le_norm (a:=0)
    intro t ht
    obtain ⟨a,ha,ha'⟩:=(ev_lo hLo).1 t ht.1
    obtain ⟨b,hb,hb'⟩:=(ev_hi hHi).2 t (by simpa using ht.2)
    obtain ⟨s,hs,hEq'⟩:=isPreconnected_Ioo.intermediate_value ha hb
      (continuous_im.comp_continuousOn wd.continuousOn) ⟨ha'.le,hb'.le⟩
    exact ⟨s,⟨hs,wm hs⟩,hEq'⟩
  change volume (Bx K)=_
  rw [Bx,vol_Bx'];simp

/-- The four marked ordinary corner classes, in either traversal
orientation. Opposite marked endpoints have a uniform positive
separation, so these entire actual physical families have zero width. -/
def cornerFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))(u v:ℝ):Set (Curve Ipar ℂ):=
  ⋃i:Fin 4,{γ|∃y:ℝ,v-u≤|y-(![v-1,u,v,u+1] : Fin 4→ℝ) i|∧
    (HasEnds Pd γ ((![v-1,u,v,u+1] : Fin 4→ℝ) i) y∨HasEnds Pd γ y ((![v-1,u,v,u+1] : Fin 4→ℝ) i))}

theorem actual_corner_width_zero {h u v:ℝ}{P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(huv:u<v):
    width volume (cornerFamily Pd u v)=0:=by
  let p:Fin 4→ℝ:=![v-1,u,v,u+1]
  let B:Fin 4→Set (Curve Ipar ℂ):=fun i=>{γ|∃y:ℝ,v-u≤|y-p i|∧
    (HasEnds Pd γ (p i) y∨HasEnds Pd γ y (p i))}
  have hB(i:Fin 4):width volume (B i)=0:=by
    refine actual_physical_point_width_zero Pd Pn (p:=p i) (sub_pos.mpr huv) (B i) ?_
    intro γ hγ
    obtain ⟨y,hy,h⟩:=hγ
    rcases h with ⟨g,gd,gm,he,h0,h1⟩|⟨g,gd,gm,he,h0,h1⟩
    · exact ⟨g,gd,gm,he,y,hy,Or.inl ⟨h0,h1⟩⟩
    · exact ⟨g,gd,gm,he,y,hy,Or.inr ⟨h0,h1⟩⟩
  apply le_antisymm ?_ zero_le
  change width volume (⋃i,B i)≤0
  exact (actual_width_finite_iUnion_le volume B).trans_eq (by simp [hB])

theorem actual_closed_corner_member {h u v:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    {γ:Curve Ipar ℂ}{x y:ℝ}(hx:x∈Icc (v-1) u)(hy:y∈Icc v (u+1))
    (hEnds:HasEnds Pd γ x y)(hc:¬(x∈Ioo (v-1) u∧y∈Ioo v (u+1))):
    γ∈cornerFamily Pd u v:=by
  have hDist:v-u≤y-x:=by linarith [hx.2,hy.1]
  by_cases h₀:x=v-1
  · subst x
    exact mem_iUnion.mpr ⟨(0:Fin 4),by refine ⟨y,?_,Or.inl hEnds⟩;change v-u≤|y-(v-1)|;exact hDist.trans (le_abs_self _)⟩
  · by_cases h₁:x=u
    · subst x
      exact mem_iUnion.mpr ⟨(1:Fin 4),by refine ⟨y,?_,Or.inl hEnds⟩;change v-u≤|y-u|;exact hDist.trans (le_abs_self _)⟩
    · by_cases h₂:y=v
      · subst y
        exact mem_iUnion.mpr ⟨(2:Fin 4),by refine ⟨x,?_,Or.inr hEnds⟩;change v-u≤|x-v|;rw [abs_sub_comm];exact hDist.trans (le_abs_self _)⟩
      · by_cases h₃:y=u+1
        · subst y
          exact mem_iUnion.mpr ⟨(3:Fin 4),by refine ⟨x,?_,Or.inr hEnds⟩;change v-u≤|x-(u+1)|;rw [abs_sub_comm];exact hDist.trans (le_abs_self _)⟩
        · exact False.elim (hc ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h₀),lt_of_le_of_ne hx.2 h₁⟩,
            ⟨lt_of_le_of_ne hy.1 (Ne.symm h₂),lt_of_le_of_ne hy.2 h₃⟩⟩)

/-- All near paths, including the actual four corners. Their true
metric width is bounded by the marked intrinsic width K. -/
theorem actual_closed_near_width (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0):
    width volume (nearFamily Pd u v)≤ENNReal.ofReal K:=by
  let A:Set (Curve Ipar ℂ):={γ|∃x∈Ioo (v-1) u,∃y∈Ioo v (u+1),HasEnds Pd γ x y}
  have hA:width volume A≤ENNReal.ofReal K:=actual_open_near_width H Pd Pn A fun _ h=>h
  let F:Bool→Set (Curve Ipar ℂ):=fun i=>if i then A else cornerFamily Pd u v
  have hsub:nearFamily Pd u v⊆⋃i,F i:=by
    intro γ hγ
    obtain ⟨x,hx,y,hy,hEnds⟩:=hγ
    by_cases hc:x∈Ioo (v-1) u∧y∈Ioo v (u+1)
    · exact mem_iUnion.mpr ⟨true,by simp only [F,if_true];exact ⟨x,hc.1,y,hc.2,hEnds⟩⟩
    · exact mem_iUnion.mpr ⟨false,by simp only [F,Bool.false_eq_true,if_false];exact actual_closed_corner_member Pd hx hy hEnds hc⟩
  refine (actual_width_mono hsub).trans ((actual_width_finite_iUnion_le volume F).trans ?_)
  simpa [F,Fintype.sum_bool,actual_corner_width_zero Pd Pn H.order] using hA

/-- Actual full simple-arc DL side estimate, with the exact
logarithmic far-arc penalty at physical covering period D≤2^m.
The near width is the true marked intrinsic strip width. -/
theorem actual_simple_arc_over_width (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    {D:ℝ}(hD:0<D)(deck:∀z∈S h,P (z+(D:ℂ))=P z)(m:ℕ)(hm:D≤2^m)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃x y:ℝ,x≤u∧v≤y∧HasEnds Pd γ x y∧
      ∃α:Path (x:ℂ) (y:ℂ),(∀t∈Ioo (0:unitInterval) 1,α t∈S h)∧
        InjOn (P ∘ α) (Ioo (0:unitInterval) 1)):
    width volume Γ≤ENNReal.ofReal K+6*(m:ℝ≥0∞):=
  (ActualDLCrossing.actual_simple_over_dyadic hD Pd Pn deck H.order m hm Γ hΓ).trans
    (add_le_add (actual_closed_near_width H Pd Pn) le_rfl)

end GeneralMultibrot.ActualDLNearWidth
